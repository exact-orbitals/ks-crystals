module

public import ThermalCrystals.FlowSmooth

/-! Fourier truncations of an `N`-electron amplitude are smooth, and a uniform bound on their
kinetic energies puts the amplitude in `H¹`. -/

open MeasureTheory Set Function Filter Topology Complex
open scoped ContDiff ENNReal InnerProductSpace BigOperators ComplexConjugate

@[expose] public noncomputable section

namespace ThermalCrystals.Flow

variable {N : ℕ}

private theorem fourier_reduced_smooth (n : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (fun x : CoordVector => UnitAddTorus.mFourier n (toCell x)) := by
  have hf (j : Fin 3) : ContDiff ℝ ∞
      (fun x : CoordVector => Complex.exp (2 * Real.pi * Complex.I * (n j : ℂ) * (x j : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ _ j))).cexp
  change ContDiff ℝ ∞ (fun x : CoordVector => ∏ j, fourier (n j) (x j : UnitAddCircle))
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
  fun_prop

private theorem modeRepresentative_smooth (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) :
    FlowSmoothRepresentative (sectorModeContinuous S s n) := by
  intro r
  change ContDiff ℝ ∞ (fun x : ReducedConfig N => ∏ i,
    (constantOrbitalValue S * UnitAddTorus.mFourier (n i) (toCell (x i))) *
      (if r i = s i then (1 : ℂ) else 0))
  have h (i : Fin N) : ContDiff ℝ ∞ (fun x : ReducedConfig N =>
      UnitAddTorus.mFourier (n i) (toCell (x i))) :=
    (fourier_reduced_smooth (n i)).comp (contDiff_apply ℝ (fun _ => CoordVector) i)
  fun_prop

/-- The truncation of `u` to the frequencies in the cube of size `M`, as a continuous function. -/
def truncateRepresentative (S : Lattice) (M : ℕ) (u : SpaceSpinL2 S N) : C(SectorConfig N, ℂ) :=
  ∑ s : SectorSpin N, ∑ n ∈ sectorCutoff N M,
    sectorCoeff S u s n • sectorModeContinuous S s n

theorem truncateRepresentative_toLp (S : Lattice) (M : ℕ) (u : SpaceSpinL2 S N) :
    continuousSectorLp S (truncateRepresentative S M u) = sectorTruncate S M u := by
  simp only [truncateRepresentative, sectorTruncate, map_sum, map_smul, continuousSectorLp_sectorMode]

theorem truncateRepresentative_smooth (S : Lattice) (M : ℕ) (u : SpaceSpinL2 S N) :
    FlowSmoothRepresentative (truncateRepresentative S M u) := by
  intro r
  simp only [truncateRepresentative, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  apply ContDiff.sum
  intro s _
  apply ContDiff.sum
  intro n _
  exact (modeRepresentative_smooth S s n r).const_smul (sectorCoeff S u s n)

/-- The kinetic energy of `u` is `Σₛ Σₙ |kₙ|²/2 |û(s, n)|²`, written with the kinetic symbol. -/
theorem realSectorKin (S : Lattice) (u : SpaceSpinL2 S N) :
    (sectorKin S u u).re = ∑ s : SectorSpin N, ∑' n : SectorFreq N,
      sectorSymbol S n * ‖sectorCoeff S u s n‖ ^ 2 := by
  have hterm (s : SectorSpin N) (n : SectorFreq N) :
      (sectorSymbol S n : ℂ) * (conj (sectorCoeff S u s n) * sectorCoeff S u s n) =
        ((sectorSymbol S n * ‖sectorCoeff S u s n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; norm_cast
  have he : sectorKin S u u = ((∑ s : SectorSpin N, ∑' n : SectorFreq N,
      sectorSymbol S n * ‖sectorCoeff S u s n‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sectorKin, hterm, Complex.ofReal_tsum, Complex.ofReal_sum]
  rw [he, Complex.ofReal_re]

theorem realSectorKin_truncate (S : Lattice) (M : ℕ) (u : SpaceSpinL2 S N) :
    (sectorKin S (sectorTruncate S M u) (sectorTruncate S M u)).re =
      ∑ s : SectorSpin N, ∑ n ∈ sectorCutoff N M, sectorSymbol S n * ‖sectorCoeff S u s n‖ ^ 2 := by
  rw [realSectorKin]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [sectorCoeff_truncate, apply_ite Norm.norm, norm_zero, ite_pow, zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_ite, mul_zero]
  exact tsum_eq_sum (s := sectorCutoff N M)
    (f := fun n => if n ∈ sectorCutoff N M then sectorSymbol S n * ‖sectorCoeff S u s n‖ ^ 2 else 0)
    (fun n hn => ite_eq_right hn) |>.trans (Finset.sum_congr rfl fun n hn => ite_eq_left hn)

set_option maxHeartbeats 650000 in
private theorem summable_sectorCoeff_sq (S : Lattice) (u : SpaceSpinL2 S N) (s : SectorSpin N) :
    Summable (fun n => ‖sectorCoeff S u s n‖ ^ 2) := by
  have h : Orthonormal ℂ (sectorMode S s) := by
    classical
    rw [orthonormal_iff_ite]
    intro a b
    change sectorCoeff S (sectorMode S s b) s a = _
    rw [sectorCoeff_mode]
    simp
  exact h.inner_products_summable u

theorem cutoff_contains (A : Finset (SectorFreq N)) :
    ∃ M, A ⊆ sectorCutoff N M := by
  classical
  let m (n : SectorFreq N) := ∑ i : Fin N, ∑ j : Fin 3, (n i j).natAbs
  refine ⟨∑ n ∈ A, m n, fun n hn => mem_sectorCutoff.mpr fun i j => ?_⟩
  have h₁ : (n i j).natAbs ≤ ∑ k : Fin 3, (n i k).natAbs :=
    Finset.single_le_sum (f := fun k => (n i k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h₂ : (∑ k : Fin 3, (n i k).natAbs) ≤ m n :=
    Finset.single_le_sum (f := fun l => ∑ k : Fin 3, (n l k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h₃ : m n ≤ ∑ n ∈ A, m n :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn
  simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr (h₁.trans (h₂.trans h₃))

set_option maxHeartbeats 1000000 in
/-- If the kinetic energies of all truncations of `u` are bounded, then `u` is in `H¹`. -/
theorem sectorMemH1_of_truncation_bound (S : Lattice) (u : SpaceSpinL2 S N) {B : ℝ}
    (hB : ∀ M, (sectorKin S (sectorTruncate S M u) (sectorTruncate S M u)).re ≤ B) :
    sectorMemH1 S u := by
  intro s
  have hE : Summable (fun n => sectorSymbol S n * ‖sectorCoeff S u s n‖ ^ 2) := by
    refine summable_of_sum_le (c := B) (fun n => mul_nonneg (sectorSymbol_nonneg S n) (sq_nonneg _)) ?_
    intro A
    obtain ⟨M,hM⟩ := cutoff_contains A
    calc
      _ ≤ ∑ n ∈ sectorCutoff N M, sectorSymbol S n * ‖sectorCoeff S u s n‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hM fun n _ _ => mul_nonneg (sectorSymbol_nonneg S n) (sq_nonneg _)
      _ ≤ ∑ r : SectorSpin N, ∑ n ∈ sectorCutoff N M, sectorSymbol S n * ‖sectorCoeff S u r n‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun r => ∑ n ∈ sectorCutoff N M, sectorSymbol S n * ‖sectorCoeff S u r n‖ ^ 2)
          (fun r _ => Finset.sum_nonneg fun n _ => mul_nonneg (sectorSymbol_nonneg S n) (sq_nonneg _))
          (Finset.mem_univ s)
      _ ≤ B := (realSectorKin_truncate S M u).symm.le.trans (hB M)
  simpa only [add_mul, one_mul, mul_assoc] using
    (summable_sectorCoeff_sq S u s).add (hE.mul_left 2)

end ThermalCrystals.Flow
