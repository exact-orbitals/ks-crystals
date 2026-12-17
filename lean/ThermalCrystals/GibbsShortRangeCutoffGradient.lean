import ThermalCrystals.WardAbsorptionPilot
import ThermalCrystals.GibbsShortRangeSlices

/-! Classical physical gradients on frozen tagged Fourier slices. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary

private theorem continuousMode_smooth_displaced {N : ℕ} (S : Lattice) (s : SectorSpin N)
    (n : SectorFreq N) (q : SectorConfig N) :
    ContDiff ℝ ∞ (fun h : Fin N → Phys => sectorModeContinuous S s n (sectorDisplace S h q)) := by
  classical
  have char (m : Fin 3 → ℤ) (x y : Cell) : UnitAddTorus.mFourier m (x+y) =
      UnitAddTorus.mFourier m x * UnitAddTorus.mFourier m y := by
    simp [UnitAddTorus.mFourier, fourier_apply, AddCircle.toCircle_add, Finset.prod_mul_distrib]
  have smooth (i : Fin N) : ContDiff ℝ ∞ (fun h : Fin N → Phys =>
      S.lift (UnitAddTorus.mFourier (n i)) (h i)) :=
    (Uniqueness.contDiff_lift_mFourier S (n i)).comp (contDiff_apply ℝ _ i)
  change ContDiff ℝ ∞ (fun h : Fin N → Phys => ∏ i,
    (constantOrbitalValue S * UnitAddTorus.mFourier (n i) (toCell (toCoord S (h i)) + (q i).1)) *
      (if (q i).2 = s i then 1 else 0))
  simp only [char]
  apply contDiff_prod
  intro i _
  exact (contDiff_const.mul ((smooth i).mul contDiff_const)).mul contDiff_const

/-- A finite Fourier vector and all its physical-sector gradients admit
simultaneous continuous representatives. Each representative differentiates
pointwise in physical length at every configuration, including cell seams. -/
theorem cutoff_physical_gradient {N : ℕ} (S : Lattice) (k : ℕ) (u : SpaceSpinL2 S N) :
    let v := sectorTruncate S k u
    ∃ (p : C(SectorConfig N, ℂ)) (g : Fin N → Fin 3 → C(SectorConfig N, ℂ)),
      continuousSectorLp S p = v ∧ (∀ i j, continuousSectorLp S (g i j) = sectorGradient S v i j) ∧
      HasSectorPhysicalGradient S p g ∧ ∀ q, ContDiff ℝ ∞ (fun h => p (sectorDisplace S h q)) := by
  classical
  intro v
  let poly (a : SectorFreq N → ℂ) : C(SectorConfig N, ℂ) :=
    ∑ s, ∑ n ∈ sectorCutoff N k, (a n * sectorCoeff S u s n) • sectorModeContinuous S s n
  let ip (i : Fin N) (j : Fin 3) (n : SectorFreq N) := Complex.I * (S.momentum 0 (n i) j : ℂ)
  have lp (a) : continuousSectorLp S (poly a) =
      ∑ s, ∑ n ∈ sectorCutoff N k, (a n * sectorCoeff S u s n) • sectorMode S s n := by
    have mode (s : SectorSpin N) (n : SectorFreq N) :
        continuousSectorLp S (sectorModeContinuous S s n) = sectorMode S s n := by
      apply Lp.ext
      exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S N) _).trans
        (sectorMode_apply_ae S s n).symm
    simp only [poly, continuousSectorLp, map_sum, map_smul]
    simp only [continuousSectorLp] at mode
    simp_rw [mode]
  have hv : sectorMemH2 S v := fun _ => summable_of_ne_finset_zero (s := sectorCutoff N k)
    fun n hn => by simp [v, sectorCoeff_truncate, hn]
  refine ⟨poly (fun _ => 1), fun i j => poly (ip i j), ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul, v, sectorTruncate] using lp (fun _ => 1)
  · intro i j
    rw [lp, ← WardPilot.first_eq_sectorGradient S v hv (sectorTruncate_smooth S k u) i j]
    change _ = ∑ s, ∑' n, (ip i j n * sectorCoeff S v s n) • sectorMode S s n
    apply Finset.sum_congr rfl; intro s _
    rw [tsum_eq_sum (s := sectorCutoff N k) (fun n hn => by simp [v,sectorCoeff_truncate,hn])]
    apply Finset.sum_congr rfl; intro n hn
    simp [v,sectorCoeff_truncate,hn]
  · intro i j q t
    simp only [poly, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, one_mul]
    apply HasDerivAt.fun_sum; intro s _
    apply HasDerivAt.fun_sum; intro n _
    have hd := ((sectorMode_classicalGradient S s n) i j q t).const_mul (sectorCoeff S u s n)
    convert hd using 1; simp [ip, mul_assoc, mul_left_comm, mul_comm]

  · intro q
    simp only [poly, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, one_mul]
    apply ContDiff.sum; intro s _
    apply ContDiff.sum; intro n _
    exact contDiff_const.mul (continuousMode_smooth_displaced S s n q)

/-- For almost every frozen spectator configuration the actual spin-position
slice of the cutoff, and its three sector gradients, agree almost everywhere
with representatives differentiating at every physical displacement. -/
theorem cutoff_frozen_gradient {n : ℕ} (S : Lattice) (k : ℕ) (u : SpaceSpinL2 S (n+1)) (i : Fin (n+1)) :
    let v := sectorTruncate S k u
    ∃ (p : C(SectorConfig (n+1), ℂ)) (g : Fin (n+1) → Fin 3 → C(SectorConfig (n+1), ℂ)),
      HasSectorPhysicalGradient S p g ∧ (∀ q, ContDiff ℝ ∞ (fun h => p (sectorDisplace S h q))) ∧
      ∀ᵐ y ∂fermionConfigMeasure S n, ∀ᵐ t ∂spaceSpinMeasure S,
        v (frozenTag i y t) = p (frozenTag i y t) ∧
        ∀ d, sectorGradient S v i d (frozenTag i y t) = g i d (frozenTag i y t) := by
  intro v
  obtain ⟨p,g,hp,hg,hder,hsmooth⟩ := cutoff_physical_gradient S k u
  refine ⟨p,g,hder,hsmooth,?_⟩
  let μ := fermionConfigMeasure S (n+1)
  change continuousSectorLp S p = v at hp
  have h₀ : ∀ᵐ x ∂μ, v x = p x := by
    rw [← hp]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ p
  have h₁ (d) : ∀ᵐ x ∂μ, sectorGradient S v i d x = g i d x := by
    have eqn : continuousSectorLp S (g i d) = sectorGradient S v i d := hg i d
    rw [← eqn]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (g i d)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cell × Fin 2) i).symm
  have he : MeasurePreserving e ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) μ :=
    (measurePreserving_piFinSuccAbove (fun _ => spaceSpinMeasure S) i).symm
  have hall := he.quasiMeasurePreserving.ae (h₀.and (ae_all_iff.2 h₁))
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hall)

end ThermalCrystals.PhysicalBoundary
