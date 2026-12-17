import ThermalCrystals.Ground.FirstLiftOrdered
import ThermalCrystals.Ground.FirstLiftDerivativeCuts

/-! # Localizing an ordered receiver row before Cartesian differentiation -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff BoundedContinuousFunction
namespace ThermalCrystals.Ground
open LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {n : ℕ} {r s : ℝ}

/-- Localizing the already differentiated receiver row. -/
def firstLiftCutRow (φ : Cutoff n) («ω» : Cutoff 3) (F : Space n × Phys → H)
    (z : Space n × Phys) : H := «ω» z.2 • (φ z.1 • F z)

def firstLiftCutFactor (φ : Cutoff n) («ω» : Cutoff 3) : ℝ :=
  ‖(«ω» : Space 3 →ᵇ ℝ)‖ * ‖(φ : Space n →ᵇ ℝ)‖

theorem firstLift_cut_row_mass (φ : Cutoff n) («ω» : Cutoff 3)
    (hφ : tsupport φ ⊆ ball 0 r) (hω : tsupport «ω» ⊆ ball 0 s)
    {F : Space n × Phys → H} {C : ℝ}
    (hf : MemLp F 2 (volume.restrict (ball 0 r ×ˢ ball 0 s)))
    (cap : (∫ z in ball (0 : Space n) r ×ˢ ball (0 : Phys) s, ‖F z‖^2) ≤ C) :
    MemLp (firstLiftCutRow φ «ω» F) 2 volume ∧
      (∫ z, ‖firstLiftCutRow φ «ω» F z‖^2) ≤ firstLiftCutFactor φ «ω» ^ 2 * C := by
  let U := ball (0 : Space n) r ×ˢ ball (0 : Phys) s
  have hu : MeasurableSet U := measurableSet_ball.prod measurableSet_ball
  let G := U.indicator F
  have hg : MemLp G 2 volume := (memLp_indicator_iff_restrict hu.nullMeasurableSet).mpr hf
  let b (z : Space n × Phys) := «ω» z.2 * φ z.1
  have eq : firstLiftCutRow φ «ω» F = fun z => b z • G z := by
    funext z
    dsimp only [firstLiftCutRow,b,G]
    by_cases hx : z.1 ∈ tsupport φ
    · by_cases hy : z.2 ∈ tsupport «ω»
      · rw [indicator_of_mem (show z ∈ U from ⟨hφ hx,hω hy⟩),smul_smul]
      · rw [image_eq_zero_of_notMem_tsupport hy,zero_smul,zero_mul,zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,smul_zero,mul_zero,zero_smul]
  have hb : Continuous b := («ω».continuous.comp continuous_snd).mul (φ.continuous.comp continuous_fst)
  let B := firstLiftCutFactor φ «ω»
  have bd (z : Space n × Phys) : ‖b z • G z‖ ≤ B * ‖G z‖ := by
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [b,B,firstLiftCutFactor]
    rw [norm_mul]
    exact mul_le_mul ((«ω» : Space 3 →ᵇ ℝ).norm_coe_le_norm _)
      ((φ : Space n →ᵇ ℝ).norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have mem : MemLp (fun z => b z • G z) 2 volume :=
    hg.of_le_mul (hb.aestronglyMeasurable.smul hg.aestronglyMeasurable) (.of_forall bd)
  have mass : (∫ z, ‖G z‖^2) ≤ C := by
    have e : (fun z => ‖G z‖^2) = U.indicator (fun z => ‖F z‖^2) := by
      funext z
      by_cases h : z ∈ U <;> simp [G,h]
    rw [e,integral_indicator hu]
    exact cap
  rw [eq]
  refine ⟨mem,?_⟩
  calc
    _ ≤ ∫ z, B^2 * ‖G z‖^2 := by
      apply integral_mono (mem.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
        ((hg.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul _)
      intro z
      change ‖b z • G z‖ ^ (2 : ℕ) ≤ B ^ 2 * ‖G z‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (bd z) 2
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left mass (sq_nonneg _)

theorem firstLift_cut_partial {F G : Space n → H} (i : Fin n) (φ : Cutoff n)
    (hφ : tsupport φ ⊆ ball 0 r) (hf : MemLp F 2 (volume.restrict (ball 0 r)))
    (hg : MemLp G 2 (volume.restrict (ball 0 r)))
    (weak : ∀ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 r →
      (∫ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) • F x) = -∫ x, ψ x • G x)
    (ψ : Space n → ℝ) (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) • (φ x • F x)) =
      -∫ x, ψ x • (cutDeriv i φ x • F x + φ x • G x) := by
  let e := EuclideanSpace.single i (1:ℝ)
  let D (x : Space n) := fderiv ℝ ψ x e
  let χ : Space n → ℝ := ψ * ⇑φ
  have supp : tsupport χ ⊆ ball 0 r := tsupport_mul_subset_right.trans hφ
  have test := weak χ (hd.mul φ.contDiff) hc.mul_right supp
  have dc : Continuous D := (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hd.continuous_fderiv (by simp))
  let A : Space n → ℝ := D * ⇑φ
  let B : Space n → ℝ := ψ * ⇑(cutDeriv i φ)
  have ia : Integrable (fun x => A x • F x) := DyadicAssembly.integrable_test_smul measurableSet_ball
    hf (dc.mul φ.continuous) (hc.fderiv_apply ℝ e).mul_right (tsupport_mul_subset_right.trans hφ)
  have ib : Integrable (fun x => B x • F x) := DyadicAssembly.integrable_test_smul measurableSet_ball
    hf (hd.continuous.mul (cutDeriv i φ).continuous) hc.mul_right
      (tsupport_mul_subset_right.trans ((firstLift_cut_support φ i).trans hφ))
  have ig : Integrable (fun x => χ x • G x) := DyadicAssembly.integrable_test_smul measurableSet_ball
    hg (hd.continuous.mul φ.continuous) hc.mul_right supp
  have eq (x : Space n) : fderiv ℝ χ x e = A x + B x := by
    rw [fderiv_mul (hd.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x)]
    have de : cutDeriv i φ x = fderiv ℝ φ x e := rfl
    simp only [add_apply,smul_apply,smul_eq_mul,A,B,Pi.mul_apply,de,D]
    ring
  change (∫ x, fderiv ℝ χ x e • F x) = -∫ x, χ x • G x at test
  simp only [eq,add_smul,integral_add ia ib] at test
  have a (x : Space n) : fderiv ℝ ψ x (EuclideanSpace.single i 1) • (φ x • F x) = A x • F x :=
    smul_smul (D x) (φ x) (F x)
  have b (x : Space n) : ψ x • (cutDeriv i φ x • F x + φ x • G x) =
      B x • F x + χ x • G x := by simp only [B,χ,Pi.mul_apply,smul_add,smul_smul]
  simp only [a,b,integral_add ib ig]
  exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc,test,neg_add_cancel])

end ThermalCrystals.Ground