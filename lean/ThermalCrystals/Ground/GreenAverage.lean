module

public import ThermalCrystals.Ground.TagPositionAverage
public import ThermalCrystals.Ground.TwoHoleGreenAverage
public import ThermalCrystals.Ground.SelectedTranslation
public import ThermalCrystals.CountCalibratedClassical
public import ThermalCrystals.CountCalibratedGradientCount
public import ThermalCrystals.CellMeasure
public import ThermalCrystals.L2Norm

/-! # Averaging the Coulomb interaction of one particle

Averaged over a radial density, the periodic Coulomb kernel increases by at most the second
moment of the density over the volume of the cell. The same bound holds for the interaction
energy of one particle when the particle is translated by a random vector with that density.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Measure
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport

/-- The second moment of a density. -/
def secondMoment (ρ : Phys → ℝ) : ℝ := ∫ x, ρ x * ‖x‖ ^ 2

variable {r : ℝ} {ρ : Phys → ℝ}

private theorem smear_integrable_mul (hρ : GreenSmear r ρ) {f : Phys → ℝ} (hf : Continuous f) :
    Integrable fun x => ρ x * f x :=
  (hρ.smooth.continuous.mul hf).integrable_of_hasCompactSupport hρ.hasCompactSupport.mul_right

theorem secondMoment_pos (hρ : GreenSmear r ρ) : 0 < secondMoment ρ := by
  have nn (x : Phys) : 0 ≤ ρ x * ‖x‖ ^ 2 := mul_nonneg (hρ.nonneg x) (sq_nonneg _)
  have hi := smear_integrable_mul hρ (f := fun x => ‖x‖ ^ 2) (by fun_prop)
  refine (integral_nonneg nn).lt_of_ne fun h => ?_
  have h₀ := (integral_eq_zero_iff_of_nonneg nn hi).1 h.symm
  have h₁ : ρ =ᵐ[volume] 0 := by
    have hz : ∀ᵐ x : Phys, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h₀, hz] with x hx hx'
    exact (mul_eq_zero.1 hx).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hx'))
  have := hρ.mass_one
  rw [integral_congr_ae h₁] at this
  simp at this

/-- The second moment of a radial density in every direction is a third of the total. -/
theorem integral_inner_sq (hρ : GreenSmear r ρ) (k : Phys) :
    ∫ x, ρ x * inner ℝ k x ^ 2 = ‖k‖ ^ 2 * (secondMoment ρ / 3) := by
  have turn {a b : Phys} (h : ‖a‖ = ‖b‖) :
      ∫ x, ρ x * inner ℝ a x ^ 2 = ∫ x, ρ x * inner ℝ b x ^ 2 := by
    obtain ⟨U, hU⟩ := RealAnalysis.EqualNormIsometry.exists_linearIsometryEquiv_of_norm_eq h
    rw [← RealAnalysis.EqualNormIsometry.integral_comp_linearIsometryEquiv U
      fun x => ρ x * inner ℝ b x ^ 2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change _ = ρ (U x) * inner ℝ b (U x) ^ 2
    rw [← hU, U.inner_map_map, hρ.radial (U x) x (U.norm_map x)]
  have axis (d : Fin 3) : ∫ x, ρ x * inner ℝ k x ^ 2 = ‖k‖ ^ 2 * ∫ x, ρ x * x d ^ 2 := by
    rw [turn (b := EuclideanSpace.single d ‖k‖) (by simp), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [EuclideanSpace.inner_single_left, conj_trivial]
    ring
  have total : secondMoment ρ = ∑ d, ∫ x, ρ x * x d ^ 2 := by
    rw [← integral_finsetSum _ fun d _ => smear_integrable_mul hρ (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  have three : 3 * ∫ x, ρ x * inner ℝ k x ^ 2 = ‖k‖ ^ 2 * secondMoment ρ := by
    rw [total, Finset.mul_sum, ← Finset.sum_congr rfl fun d _ => axis d]
    simp
  linarith

/-- Averaged over a radial density, the periodic Coulomb kernel increases by at most a
multiple of the second moment over the volume. -/
theorem green_average_le {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (hρ : GreenSmear r ρ) {B : ℝ} (hB : ∀ᵐ θ ∂μcell, -B ≤ G θ) :
    ∀ᵐ θ ∂μcell, ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (G (θ - reducePosition S y) + B) ≤
      ENNReal.ofReal (G θ + B) +
        ENNReal.ofReal (2 * Real.pi / 3 * (secondMoment ρ / S.vol)) := by
  obtain ⟨g⟩ := green_local_regular hG
  have split := twoHole_pointSplitRep hG g
  have nz : ∀ᵐ θ ∂μcell, θ ≠ 0 := by
    exact measure_eq_zero_iff_ae_notMem.1 μcell_singleton_zero
  filter_upwards [split.1, nz] with θ hθ hne
  obtain ⟨hi, he⟩ := smearPotential_eq_phys_integral (S := S) hG.1 hρ θ
  have low : ∀ᵐ y : Phys, -B ≤ G (θ - reducePosition S y) := by
    filter_upwards [(quasiMeasurePreserving_greenProjection_sub S 0 θ).ae
      ((Measure.measurePreserving_neg μcell).quasiMeasurePreserving.ae hB)] with y hy
    rw [zero_add, neg_sub] at hy
    exact hy
  have hi' : Integrable fun y => ρ y * (G (θ - reducePosition S y) + B) := by
    refine (hi.add (hρ.integrable.mul_const B)).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply, mul_add]
    rfl
  have value : ∫ y, ρ y * (G (θ - reducePosition S y) + B) = smearPotential S G ρ θ + B := by
    rw [he]
    have : ∫ y, ρ y * (G (θ - reducePosition S y) + B) =
        (∫ y, ρ y * G (θ - S.lift id y)) + ∫ y, ρ y * B := by
      rw [← integral_add hi (hρ.integrable.mul_const B)]
      exact integral_congr_ae (ae_of_all _ fun y => mul_add _ _ _)
    rw [this, integral_mul_const, hρ.mass_one, one_mul]
  have key : smearPotential S G ρ θ ≤ G θ + 2 * Real.pi / 3 * (secondMoment ρ / S.vol) := by
    have h := split.2 r ρ hρ θ hne
    have nn := greenPeriodize_nonneg (Λ := S)
      (fun y hy => (pointShort_bounds hρ hy).1) hne
    rw [twoHole_pointShortMass_moment hρ] at h
    rw [hθ, h]
    unfold secondMoment
    rw [mul_div_assoc] at *
    linarith
  calc _ = ∫⁻ y, ENNReal.ofReal (ρ y * (G (θ - reducePosition S y) + B)) :=
        lintegral_congr fun y => (ENNReal.ofReal_mul (hρ.nonneg y)).symm
    _ = ENNReal.ofReal (smearPotential S G ρ θ + B) := by
        rw [← value, ofReal_integral_eq_lintegral_ofReal hi' ?_]
        filter_upwards [low] with y hy
        exact mul_nonneg (hρ.nonneg y) (by linarith)
    _ ≤ _ := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        linarith

variable {S : Lattice} {n : ℕ}

/-- The interaction energy of particle `i` with a kernel, averaged over random translations of
the particle, is bounded by the averaged kernel. The centre of the kernel does not depend on
the position of the particle. -/
theorem lintegral_average_translate_le (hρ : GreenSmear r ρ) (i : Fin n) (v : SpaceSpinL2 S n)
    {f : Cell → ℝ≥0∞} (hf : Measurable f) {m : ℝ≥0∞}
    (havg : ∀ᵐ θ ∂μcell, ∫⁻ y, ENNReal.ofReal (ρ y) * f (θ - reducePosition S y) ≤ f θ + m)
    {τ : SectorConfig n → Cell} (hτ : Measurable τ)
    (hτi : ∀ h q, τ (sectorDisplace S (Pi.single i h) q) = τ q)
    (hq : QuasiMeasurePreserving (fun q => (q i).1 - τ q) (fermionConfigMeasure S n) μcell) :
    (Measurable fun y => ENNReal.ofReal (ρ y) *
        ∫⁻ q, f ((q i).1 - τ q) * ‖tagTranslate S i y v q‖ₑ ^ 2 ∂fermionConfigMeasure S n) ∧
      ∫⁻ y, ENNReal.ofReal (ρ y) * ∫⁻ q, f ((q i).1 - τ q) * ‖tagTranslate S i y v q‖ₑ ^ 2
          ∂fermionConfigMeasure S n ≤
        ∫⁻ q, f ((q i).1 - τ q) * ‖v q‖ₑ ^ 2 ∂fermionConfigMeasure S n +
          m * ENNReal.ofReal (‖v‖ ^ 2) := by
  classical
  let μ := fermionConfigMeasure S n
  have hv : Measurable fun q => ‖v q‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2
  have hi : Measurable fun q : SectorConfig n => (q i).1 := by fun_prop
  have shift (y : Phys) : ∫⁻ q, f ((q i).1 - τ q) * ‖tagTranslate S i y v q‖ₑ ^ 2 ∂μ =
      ∫⁻ q, f ((q i).1 - τ q - reducePosition S y) * ‖v q‖ₑ ^ 2 ∂μ := by
    have hF : Measurable fun q : SectorConfig n =>
        f ((q i).1 - τ q - reducePosition S y) * ‖v q‖ₑ ^ 2 :=
      (hf.comp ((hi.sub hτ).sub_const _)).mul hv
    rw [← (sectorDisplace_preserving S (Pi.single i y)).lintegral_comp hF]
    refine lintegral_congr_ae ?_
    filter_upwards [sectorTranslate_apply_ae S (Pi.single i y) v] with q hq
    have e : (sectorDisplace S (Pi.single i y) q i).1 = reducePosition S y + (q i).1 := by
      simp only [sectorDisplace, Pi.single_eq_same]
    change _ * ‖sectorTranslate S (Pi.single i y) v q‖ₑ ^ 2 = _
    rw [hq, hτi, e]
    congr 2
    abel
  have joint : Measurable fun p : Phys × SectorConfig n =>
      ENNReal.ofReal (ρ p.1) * (f ((p.2 i).1 - τ p.2 - reducePosition S p.1) * ‖v p.2‖ₑ ^ 2) := by
    refine (hρ.smooth.continuous.measurable.comp measurable_fst).ennreal_ofReal.mul
      ((hf.comp (((hi.sub hτ).comp measurable_snd).sub
        ((continuous_reducePosition S).measurable.comp measurable_fst))).mul
          (hv.comp measurable_snd))
  have each (y : Phys) : ENNReal.ofReal (ρ y) *
      ∫⁻ q, f ((q i).1 - τ q) * ‖tagTranslate S i y v q‖ₑ ^ 2 ∂μ =
        ∫⁻ q, ENNReal.ofReal (ρ y) * (f ((q i).1 - τ q - reducePosition S y) * ‖v q‖ₑ ^ 2) ∂μ := by
    rw [shift, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ⟨by simpa only [μ, each] using joint.lintegral_prod_right', ?_⟩
  calc _ = ∫⁻ y, ∫⁻ q, ENNReal.ofReal (ρ y) *
        (f ((q i).1 - τ q - reducePosition S y) * ‖v q‖ₑ ^ 2) ∂μ := lintegral_congr each
    _ = ∫⁻ q, ∫⁻ y, ENNReal.ofReal (ρ y) *
        (f ((q i).1 - τ q - reducePosition S y) * ‖v q‖ₑ ^ 2) ∂volume ∂μ :=
        lintegral_lintegral_swap joint.aemeasurable
    _ ≤ ∫⁻ q, (f ((q i).1 - τ q) + m) * ‖v q‖ₑ ^ 2 ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hq.ae havg] with q h
        simp only [← mul_assoc]
        rw [lintegral_mul_const' _ _ (by finiteness)]
        exact mul_le_mul' h le_rfl
    _ = _ := by
        simp only [add_mul]
        rw [lintegral_add_right _ (hv.const_mul m), lintegral_const_mul _ hv]
        congr 2
        rw [← integral_norm_sq_Lp, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_Lp v)
          (ae_of_all _ fun q => sq_nonneg _)]
        refine lintegral_congr fun q => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end ThermalCrystals.Ground
