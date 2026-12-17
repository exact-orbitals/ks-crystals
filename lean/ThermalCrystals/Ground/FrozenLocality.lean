import ThermalCrystals.Ground.NormingFormMultiplier
import ThermalCrystals.Ground.LocalGateBarrier

/-! Locality of the actual frozen form on the retained detector support. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private GroundCell.mult_ims from ThermalCrystals.Ground.NormingFormMultiplier

private theorem pair_eq_of_ims {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (θ u v : Q) (h : ∀ c : ℂ, (inner ℂ (θ + c • (u-v)) θ).re ≤ ‖θ‖^2) :
    inner ℂ θ u = inner ℂ θ v := by
  have p := h (inner ℂ (u-v) θ)
  have diag : (inner ℂ θ θ).re = ‖θ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) θ
  rw [inner_add_left,inner_smul_left,Complex.add_re,diag,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re] at p
  have zero : inner ℂ (u-v) θ = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [p,sq_nonneg ‖inner ℂ (u-v) θ‖]
  rw [inner_sub_left,sub_eq_zero] at zero
  rw [← inner_conj_symm θ u,← inner_conj_symm θ v,zero]

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- The replacement v can be any localized representative agreeing with u
on the three-quarter plateau. In particular take v = tighten χ times u. -/
theorem frozen_pair_local {hn : M.q*l^3 = n+2}
    {gr : GreenLocalRepresentative S E.cell.green} {X Y : Cell} {δ C : ℝ}
    (Q : E.NormingExteriorForm hn gr X Y δ C)
    {χ : Rep n} (D : FirstDerivatives S (LocalGate.terminal χ))
    (sym : ∀ (π : Equiv.Perm (Fin n)) q, LocalGate.terminal χ (q ∘ π) = LocalGate.terminal χ q)
    (θ u v : Q.Carrier)
    (test : ∀ᵐ p ∂columnMeasure' S n, Q.evaluation θ p ≠ 0 → LocalGate.terminal χ p.2.2.2 = 1)
    (agree : ∀ᵐ p ∂columnMeasure' S n, 3/4 ≤ χ p.2.2.2 → Q.evaluation u p = Q.evaluation v p) :
    inner ℂ θ u = inner ℂ θ v := by
  let B := twoHoleColumnMult S (LocalGate.terminal χ)
  have fixed : B (Q.evaluation θ) = Q.evaluation θ := by
    unfold B
    apply Lp.ext
    filter_upwards [test,twoHoleColumnMult_ae (LocalGate.terminal χ) (Q.evaluation θ)]
      with p ht hp
    rw [hp]
    by_cases h : Q.evaluation θ p = 0
    · rw [h,mul_zero]
    rw [ht h,Complex.ofReal_one,one_mul]
  have same : B (Q.evaluation u) = B (Q.evaluation v) := by
    unfold B
    apply Lp.ext
    filter_upwards [agree,twoHoleColumnMult_ae (LocalGate.terminal χ) (Q.evaluation u),
      twoHoleColumnMult_ae (LocalGate.terminal χ) (Q.evaluation v)] with p ha hu hv
    rw [hu,hv]
    by_cases h : LocalGate.terminal χ p.2.2.2 = 0
    · rw [h,Complex.ofReal_zero,zero_mul,zero_mul]
    rw [ha (LocalGate.terminal_source h)]
  apply pair_eq_of_ims
  intro c
  let z := θ + c • (u-v)
  have image : Q.evaluation θ = B (Q.evaluation z) := by
    dsimp only [z]
    rw [map_add,map_smul,map_sub,map_add,map_smul,map_sub,fixed,same,sub_self,smul_zero,add_zero]
  have h := GroundCell.mult_ims E Q D sym z θ θ image fixed.symm
  refine le_trans ?_ h.ge
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _))

end GroundCell
end ThermalCrystals.Ground
