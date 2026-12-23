module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! The solution operator of a bounded coercive complex form (Lax–Milgram), composed with a
compact embedding. -/

open InnerProductSpace
open scoped InnerProductSpace NNReal
@[expose] public noncomputable section

namespace ThermalCrystals.SpectralLimit

/-- A bounded coercive form `B` on `V` and a compact map `J : V → H` give a solution operator `T`
of `B (T f) z = ⟨f, J z⟩` for which `J ∘ T` is compact. -/
theorem exists_compact_variational_solver {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ) {a : ℝ} (ha : 0 < a)
    (hco : ∀ x, a * ‖x‖ ^ 2 ≤ (B x x).re)
    (J : V →L[ℂ] H) (hJ : IsCompactOperator J) :
    ∃ T : H →L[ℂ] V, IsCompactOperator (J.comp T) ∧
      ∀ f z, B (T f) z = inner ℂ f (J z) := by
  let A := continuousLinearMapOfBilin B
  have he (x y : V) : inner ℂ (A x) y = B x y := continuousLinearMapOfBilin_apply B x y
  have hl (x : V) : a * ‖x‖ ≤ ‖A x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp
    calc
      a * ‖x‖ * ‖x‖ = a * ‖x‖ ^ 2 := by ring
      _ ≤ (B x x).re := hco x
      _ ≤ ‖B x x‖ := Complex.re_le_norm _
      _ ≤ ‖A x‖ * ‖x‖ := by rw [← he]; exact norm_inner_le_norm _ _
  have hal : AntilipschitzWith (a⁻¹.toNNReal) A := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro x
    rw [Real.coe_toNNReal _ (inv_pos.mpr ha).le]
    calc
      ‖x‖ = a⁻¹ * (a * ‖x‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl x) (inv_pos.mpr ha).le
  have hclosed := hal.isClosed_range A.uniformContinuous
  have : CompleteSpace A.range := hclosed.completeSpace_coe
  have htop : A.range = ⊤ := by
    rw [← A.range.orthogonal_orthogonal, Submodule.eq_top_iff']
    intro u w hw
    have hz : inner ℂ (A w) w = 0 := hw _ ⟨w, rfl⟩
    rw [he] at hz
    have hw0 := hco w
    rw [hz] at hw0
    change a * ‖w‖ ^ 2 ≤ 0 at hw0
    have : ‖w‖ = 0 := by
      by_contra hh
      exact (not_lt_of_ge hw0) (mul_pos ha (sq_pos_of_ne_zero hh))
    simp [norm_eq_zero.mp this]
  let e : V ≃L[ℂ] V := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hal.injective) htop
  let T := e.symm.toContinuousLinearMap.comp J.adjoint
  refine ⟨T, hJ.comp_clm T, fun f z ↦ ?_⟩
  rw [← he]
  change inner ℂ (e (e.symm (J.adjoint f))) z = _
  rw [e.apply_symm_apply, J.adjoint_inner_left]

end ThermalCrystals.SpectralLimit
