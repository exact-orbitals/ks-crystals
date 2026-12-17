import ThermalCrystals.SharedTaggedHessianShortTagCost

/-! # Frozen poles with a cap on the visible charge

The selected coordinate can move through a transition of the count
gate. Apply Hardy to the ungated vector. The only truncation passed into
Hardy uses the visible source charges, all independent of that coordinate.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

/-- The derivative price on a single selected coordinate, before
permutation symmetry. No derivative of the count gate occurs. -/
def oneHoleNuclear_cut_energy {n : ℕ} (S : Lattice) (i : Fin n) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (u : SpaceSpinL2 S n) (q : SectorConfig n) : ℝ≥0∞ :=
  let z := hardyChartPosition S b (q i).1
  ENNReal.ofReal (2*‖fderiv ℝ χ z‖^2) * ENNReal.ofReal (‖u q‖^2) +
    ENNReal.ofReal (2*χ z^2) *
      ENNReal.ofReal (∑ d, ‖hardySectorGradient S u i d q‖^2)

private theorem capped_point {ι : Type*} [Fintype ι] (c d : ι → ℝ)
    (hc : ∀ k, 0 ≤ c k) {w θ V K L : ℝ} (hk : 0 ≤ K) (hl : 0 ≤ L)
    (pay : w ≠ 0 → θ ≠ 0 → w ≤ K ∧ (∑ k, c k) ≤ L ∧ 0 ≤ V ∧ V ≤ ∑ k, c k * d k) :
    ENNReal.ofReal (w * θ^2 * V^2) ≤ ∑ k, ENNReal.ofReal
      (if (∑ t, c t) ≤ L then K * L * c k else 0) * ENNReal.ofReal (θ^2 * d k^2) := by
  by_cases h : w = 0
  · simp [h]
  by_cases hθ : θ = 0
  · simp [hθ]
  obtain ⟨hwk, hL, hv, hvd⟩ := pay h hθ
  simp only [if_pos hL]
  have hs : 0 ≤ ∑ k, c k * d k^2 := Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (sq_nonneg _)
  have hv2 := (pow_le_pow_left₀ hv hvd 2).trans
    ((sq_wsum_le Finset.univ c d (fun k _ => hc k)).trans (mul_le_mul_of_nonneg_right hL hs))
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul_of_nonneg_right hwk (sq_nonneg θ))
    hv2 (sq_nonneg _) (by positivity))).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun k _ => by have := hc k; positivity)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ENNReal.ofReal_mul (by have := hc k; positivity)]
  congr 1
  ring

/-- A variable family of poles and visibility weights, both frozen in
the selected slot. The active region need not be frozen. -/
theorem oneHoleNuclear_capped_hardy {ι : Type*} [Fintype ι] {n : ℕ}
    (S : Lattice) (i : Fin n) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (u : SpaceSpinL2 S n) (hu : sectorMemH1 S u)
    (c : ι → SectorConfig n → ℝ) (hc : ∀ k q, 0 ≤ c k q)
    (mc : ∀ k, Measurable (c k)) (fc : ∀ k q r, c k (Function.update q i r) = c k q)
    (A : ι → SectorConfig n → Phys) (ma : ∀ k, Measurable (A k))
    (fa : ∀ k q r, A k (Function.update q i r) = A k q)
    (w V : SectorConfig n → ℝ) {K L : ℝ} (hk : 0 ≤ K) (hl : 0 ≤ L)
    (pay : ∀ q, let z := hardyChartPosition S b (q i).1
      w q ≠ 0 → χ z ≠ 0 → w q ≤ K ∧ (∑ k, c k q) ≤ L ∧
        0 ≤ V q ∧ V q ≤ ∑ k, c k q * ‖A k q - z‖⁻¹) :
    (∫⁻ q, ENNReal.ofReal (w q * χ (hardyChartPosition S b (q i).1)^2 * V q^2) *
        ‖u q‖ₑ^2 ∂fermionConfigMeasure S n) ≤
      4 * ENNReal.ofReal (K * L^2) *
        ∫⁻ q, oneHoleNuclear_cut_energy S i b χ u q ∂fermionConfigMeasure S n := by
  classical
  let μ := fermionConfigMeasure S n
  let z (q : SectorConfig n) := hardyChartPosition S b (q i).1
  let T (q : SectorConfig n) := ∑ k, c k q
  let Ω (k : ι) (q : SectorConfig n) := ENNReal.ofReal (if T q ≤ L then K*L*c k q else 0)
  let R := oneHoleNuclear_cut_energy S i b χ u
  let H (k : ι) (q : SectorConfig n) :=
    Ω k q * ENNReal.ofReal (χ (z q)^2 * ‖A k q - z q‖⁻¹^2) * ENNReal.ofReal (‖u q‖^2)
  have mz : Measurable z := (measurePreserving_hardyChartPosition S b).measurable.comp
    (measurable_fst.comp (measurable_pi_apply i))
  have mt : Measurable T := Finset.measurable_sum _ fun k _ => mc k
  have mΩ (k) : Measurable (Ω k) := ENNReal.measurable_ofReal.comp
    (((mc k).const_mul (K*L)).ite (measurableSet_le mt measurable_const) measurable_const)
  have fΩ (k) (q : SectorConfig n) (r : Cell × Fin 2) :
      Ω k (Function.update q i r) = Ω k q := by simp only [Ω, T, fc]
  have mρ := ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  have mχ := (smooth.continuous.measurable.comp mz).pow_const 2
  have mH (k) : Measurable (H k) :=
    ((mΩ k).mul (mχ.mul (((ma k).sub mz).norm.inv.pow_const 2)).ennreal_ofReal).mul mρ
  have mR : Measurable R := by
    have md := (smooth.continuous_fderiv (by simp)).measurable.comp mz
    have mg : Measurable fun q => ENNReal.ofReal (∑ d, ‖hardySectorGradient S u i d q‖^2) :=
      (Finset.measurable_sum _ fun d _ =>
        (Lp.stronglyMeasurable (hardySectorGradient S u i d)).measurable.norm.pow_const 2).ennreal_ofReal
    exact ((((md.norm.pow_const 2).const_mul 2).ennreal_ofReal).mul mρ).add
      (((mχ.const_mul 2).ennreal_ofReal).mul mg)
  have hardy (k) : (∫⁻ q, H k q ∂μ) ≤ 4 * ∫⁻ q, Ω k q * R q ∂μ :=
    frozen_pole_weighted S b i χ smooth compact inside u hu (Ω k) (mΩ k) (fΩ k)
      (A k) (ma k) (fa k)
  have total (q : SectorConfig n) : ∑ k, Ω k q ≤ ENNReal.ofReal (K * L^2) := by
    by_cases h : T q ≤ L
    · simp only [Ω, if_pos h]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := hc k q; positivity), ← Finset.mul_sum]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left h (mul_nonneg hk hl)).trans_eq (by ring)
    · simp [Ω, h]
  calc
    _ ≤ ∫⁻ q, ∑ k, H k q ∂μ := by
      apply lintegral_mono
      intro q
      have huq : ‖u q‖ₑ^2 = ENNReal.ofReal (‖u q‖^2) :=
        (sq_enorm_eq_ofReal (fun x : SectorConfig n => u x) q).symm
      have hp : ENNReal.ofReal (w q * χ (z q)^2 * V q^2) ≤
          ∑ k, Ω k q * ENNReal.ofReal (χ (z q)^2 * ‖A k q - z q‖⁻¹^2) :=
        capped_point (fun k => c k q) (fun k => ‖A k q - z q‖⁻¹)
          (fun k => hc k q) hk hl (pay q)
      exact (mul_le_mul' hp huq.le).trans_eq (Finset.sum_mul Finset.univ
        (fun k => Ω k q * ENNReal.ofReal (χ (z q)^2 * ‖A k q - z q‖⁻¹^2))
        (ENNReal.ofReal (‖u q‖^2)))
    _ = ∑ k, ∫⁻ q, H k q ∂μ := lintegral_finsetSum _ (fun k _ => mH k)
    _ ≤ ∑ k, 4 * ∫⁻ q, Ω k q * R q ∂μ := Finset.sum_le_sum fun k _ => hardy k
    _ = 4 * ∫⁻ q, (∑ k, Ω k q) * R q ∂μ := by
      have hsum : (∫⁻ q, ∑ k, Ω k q * R q ∂μ) = ∑ k, ∫⁻ q, Ω k q * R q ∂μ :=
        lintegral_finsetSum (f := fun k q => Ω k q * R q) Finset.univ
          (fun k _ => (mΩ k).mul mR)
      simp only [Finset.sum_mul, hsum, Finset.mul_sum]
    _ ≤ 4 * ∫⁻ q, ENNReal.ofReal (K * L^2) * R q ∂μ :=
      mul_le_mul' le_rfl (lintegral_mono fun q => mul_le_mul' (total q) le_rfl)
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]

end ThermalCrystals.Ground
