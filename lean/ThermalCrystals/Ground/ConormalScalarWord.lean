module

public import ThermalCrystals.Ground.ConormalFormSource
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Scalar jets of ordered rotation and dilation derivatives on a chart -/

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The list is ordered with the outer derivative at its head. -/
def conormalScalarWord : List ConormalGenerator → (Phys → ℂ) → Phys → ℂ
  | [], f => f
  | V::w, f => fun x => fderiv ℝ (conormalScalarWord w f) x (V.generatorMap x)

private theorem generator_jet_cap (V : ConormalGenerator) (n : ℕ) (R : ℝ) :
    ∃ B : ℝ, 0≤B ∧ ∀ j≤n, ∀ x : Phys, ‖x‖≤R → ‖iteratedFDeriv ℝ j V.generatorMap x‖≤B := by
  have jet (j : ℕ) : ∃ b : ℝ, 0≤b ∧ ∀ x : Phys, ‖x‖≤R → ‖iteratedFDeriv ℝ j V.generatorMap x‖≤b := by
    have cont := (V.generatorMap.contDiff (n:=∞)).continuous_iteratedFDeriv (m:=j) (by simp)
    obtain ⟨b,cap⟩ := (isCompact_closedBall (0:Phys) R).bddAbove_image cont.norm.continuousOn
    exact ⟨max 0 b,le_max_left _ _,fun x hx => (cap (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hx))).trans (le_max_right _ _)⟩
  choose b hb cap using jet
  refine ⟨∑ j ∈ Finset.range (n+1), b j,Finset.sum_nonneg (fun j _ => hb j),?_⟩
  intro j hj x hx
  exact (cap j x hx).trans (Finset.single_le_sum (fun i _ => hb i) (Finset.mem_range.mpr (by omega)))

private theorem scalar_generator_jet (V : ConormalGenerator) (n : ℕ) (R : ℝ) :
    ∃ D : ℝ, 0≤D ∧ ∀ {U : Set Phys}, IsOpen U → (∀ x∈U, ‖x‖≤R) → ∀ (f : Phys → ℂ) {C : ℝ}, 0≤C →
      ContDiffOn ℝ (n+1) f U → (∀ j≤n+1, ∀ x∈U, ‖iteratedFDeriv ℝ j f x‖≤C) →
      let g := fun x => fderiv ℝ f x (V.generatorMap x)
      ContDiffOn ℝ n g U ∧ ∀ j≤n, ∀ x∈U, ‖iteratedFDeriv ℝ j g x‖≤D*C := by
  obtain ⟨B,hB,cap⟩ := generator_jet_cap V n R
  refine ⟨(2:ℝ)^n*B,by positivity,?_⟩
  intro U ho bounded f C hC hs bounds g
  have sf : ContDiffOn ℝ n (fderiv ℝ f) U := ((contDiffOn_succ_iff_fderiv_of_isOpen ho).mp hs).2.2
  have sv : ContDiffOn ℝ n V.generatorMap U := V.generatorMap.contDiff.contDiffOn
  refine ⟨sf.clm_apply sv,?_⟩
  intro j hj x hx
  have b := norm_iteratedFDerivWithin_clm_apply sf sv ho.uniqueDiffOn hx (by exact_mod_cast hj : (j:WithTop ℕ∞)≤n)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx,norm_iteratedFDeriv_fderiv] at b
  have choose_sum : (∑ i ∈ Finset.range (j+1), (j.choose i:ℝ))=(2:ℝ)^j := by exact_mod_cast Nat.sum_range_choose j
  calc ‖iteratedFDeriv ℝ j g x‖ ≤ _ := b
       _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*C*B := by
        apply Finset.sum_le_sum
        intro i hi
        have ise : i≤j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (bounds (i+1) (by omega) x hx) (by positivity))
          (cap (j-i) (by omega) x (bounded x hx)) (norm_nonneg _) (by positivity)
       _ = (2:ℝ)^j*C*B := by rw [←Finset.sum_mul,←Finset.sum_mul,choose_sum]
       _ ≤ (2:ℝ)^n*B*C := by
        rw [mul_right_comm _ B C]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hC) hB

/-- Each conormal letter requires one additional Cartesian derivative. The jet
constant depends only on the word, chart radius and requested order, simultaneously
for all ambient Hilbert fibres and all scalar pairings. -/
theorem conormalScalarWord_jets (word : List ConormalGenerator) (n : ℕ) (R : ℝ) :
    ∃ D : ℝ, 0≤D ∧ ∀ {U : Set Phys}, IsOpen U → (∀ x∈U, ‖x‖≤R) → ∀ (f : Phys → ℂ) {C : ℝ}, 0≤C →
      ContDiffOn ℝ (n+word.length : ℕ) f U → (∀ j≤n+word.length, ∀ x∈U, ‖iteratedFDeriv ℝ j f x‖≤C) →
      ContDiffOn ℝ n (conormalScalarWord word f) U ∧ ∀ j≤n, ∀ x∈U, ‖iteratedFDeriv ℝ j (conormalScalarWord word f) x‖≤D*C := by
  induction word generalizing n with
  | nil =>
    refine ⟨1,zero_le_one,?_⟩
    intro U ho bound f C hC sf cap
    simpa [conormalScalarWord] using And.intro sf cap
  | cons V word ih =>
    obtain ⟨D,hD,prev⟩ := ih (n+1)
    obtain ⟨B,hB,step⟩ := scalar_generator_jet V n R
    refine ⟨B*D,mul_nonneg hB hD,?_⟩
    intro U ho bound f C hC sf cap
    have levels : n+1+word.length=n+(V::word).length := by simp;omega
    rw [←levels] at sf cap
    obtain ⟨ps,pb⟩ := prev ho bound f hC sf cap
    have next := step ho bound (conormalScalarWord word f) (mul_nonneg hD hC) (by exact_mod_cast ps) pb
    simpa only [conormalScalarWord,mul_assoc] using next

end ThermalCrystals.Ground.ColumnRegularity
