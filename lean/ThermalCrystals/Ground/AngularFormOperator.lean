module

public import ThermalCrystals.Ground.AngularScalarJet

/-! # Angular cancellation of a Taylor polynomial supplied solely by scalar form estimates -/

@[expose] public noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- Bounded operator representing the chart sesquilinear form in the form-energy
Hilbert space. The varying low-degree vector goes in the linear second argument. -/
def chartFormOperator (A : Q →L⋆[ℂ] Q →L[ℂ] ℂ) : Q →L[ℂ] Q :=
  (((InnerProductSpace.toDual ℂ Q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp A : Q →L[ℂ] Q)).adjoint

theorem chartFormOperator_pair (A : Q →L⋆[ℂ] Q →L[ℂ] ℂ) (v w : Q) :
    ⟪v,chartFormOperator A w⟫_ℂ = A v w := by
  rw [chartFormOperator,ContinuousLinearMap.adjoint_inner_right]
  exact toDual_symm_apply

/-- The Riesz image of any finite form jet times P_d u is annihilated by the
tail E_k when the whole Taylor polynomial lies below k. The low-degree
column is only required to have bounded chart support. -/
theorem angularTail_form_polynomial [TopologicalSpace.SeparableSpace Q] (n d k : ℕ) (hk : n+d<k)
    (A : (j : Fin (n+1)) → (Fin j.val → Fin 3) → Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (u : Lp Q 2 (volume : Measure Phys)) {R : ℝ}
    (support : ∀ᵐ x ∂(volume : Measure Phys), R < ‖x‖ → angularProj d u x = 0) :
    ∃ W : Lp Q 2 (volume : Measure Phys), angularTail k W = 0 ∧
      ∀ᵐ x ∂(volume : Measure Phys), ∀ v : Q,
        ⟪v,W x⟫_ℂ =
          (∑ j : Fin (n+1), ∑ σ : Fin j.val → Fin 3, peval (angularJetMonomial σ) x •
             ((j.val.factorial:ℝ)⁻¹ • A j σ)) v (angularProj d u x) := by
  let B := fun (j : Fin (n+1)) (σ : Fin j.val → Fin 3) => (j.val.factorial:ℝ)⁻¹ • chartFormOperator (A j σ)
  let f := fun (j : Fin (n+1)) (σ : Fin j.val → Fin 3) (x : Phys) => peval (angularJetMonomial σ) x • B j σ (angularProj d u x)
  have hm (j : Fin (n+1)) (σ : Fin j.val → Fin 3) : MemLp (f j σ) 2 (volume : Measure Phys) :=
    angularJetMonomial_memLp σ (B j σ) (angularProj d u) support
  let w := fun j σ => (hm j σ).toLp _
  let h := fun j => ∑ σ, w j σ
  refine ⟨∑ j, h j,?_,?_⟩
  · have hz (j : Fin (n+1)) (σ : Fin j.val → Fin 3) : angularTail k (w j σ) = 0 :=
      angularTail_polynomial_angularProj (angularJetMonomial σ) (angularJetMonomial_homogeneous σ) (by omega)
        (B j σ) u (hm j σ)
    simp only [h,map_sum,hz,Finset.sum_const_zero]
  · have h₁ := ae_all_iff.mpr fun j => Lp.coeFn_fun_finsetSum Finset.univ (w j)
    have h₂ := ae_all_iff.mpr fun j => ae_all_iff.mpr fun σ => (hm j σ).coeFn_toLp
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ h,h₁,h₂] with x hx ha hb
    intro v
    rw [hx,inner_sum]
    simp only [_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [show h j x = ∑ σ, w j σ x from ha j,inner_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [show w j σ x = f j σ x from hb j σ]
    simp [f,B,←Complex.coe_smul,inner_smul_right,chartFormOperator_pair]

/-- Bounds on scalar derivatives of the form supply, simultaneously, the operator
Taylor bound and the exact high-tail cancellation on every bounded-chart low
column. Its only coefficient constants are the given scalar derivative bounds. -/
theorem angular_form_taylor_selection [TopologicalSpace.SeparableSpace Q]
    (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) {U : Set Phys} (hU : IsOpen U) (h0 : (0:Phys) ∈ U)
    (n : ℕ) (hs : ∀ a b : Q, ContDiffOn ℝ (n+1) (fun y => F y a b) U) (C : ℕ → ℝ)
    (hC : ∀ j, 0 ≤ C j) (hb : ∀ j ≤ n+1, ∀ z ∈ U, ∀ a b : Q,
      ‖iteratedFDeriv ℝ j (fun y => F y a b) z‖ ≤ C j*‖a‖*‖b‖) :
    ∃ P : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ,
      (∀ x : Phys, (∀ t ∈ Icc (0:ℝ) 1, t • x ∈ U) → ‖F x-P x‖ ≤ C (n+1)*‖x‖^(n+1)/(n.factorial:ℝ)) ∧
      ∀ (d k : ℕ), n+d<k → ∀ u : Lp Q 2 (volume : Measure Phys), ∀ {R : ℝ}, 0 ≤ R →
        (∀ᵐ x ∂(volume : Measure Phys), R < ‖x‖ → angularProj d u x = 0) →
        ∃ W : Lp Q 2 (volume : Measure Phys), angularTail k W = 0 ∧
          ∀ᵐ x ∂(volume : Measure Phys), ∀ v : Q, ⟪v,W x⟫_ℂ = P x v (angularProj d u x) := by
  obtain ⟨A,_,bound⟩ := exists_angular_form_taylor_polynomial F hU h0 n hs C hC hb
  exact ⟨_,bound,fun d k hk u _ hR supp => angularTail_form_polynomial n d k hk A u supp⟩

end ThermalCrystals.Ground.ColumnRegularity
