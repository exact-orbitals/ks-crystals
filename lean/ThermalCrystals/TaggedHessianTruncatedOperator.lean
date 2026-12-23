module

public import ThermalCrystals.TaggedHessianSpin
public import ThermalCrystals.TaggedHessianFourier

/-! # A move restricted to one shell of the count -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting
/-- The operator that multiplies by a function of the smoothed count, removes an electron from `f`
and puts it into `g`. -/
def truncatedReplacement (S : Lattice) (n : ℕ) (f g : SpinOrbital S) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ)) :
    SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n :=
  let W := FermionSpace S n
  W.subtypeL.comp ((taggedReplacement S f g n).comp ((countMultiplier S n χ F).comp W.orthogonalProjectionOnto))

theorem truncatedReplacement_val (S : Lattice) {n : ℕ} (f g : SpinOrbital S) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ)) (u : FermionSpace S n) :
    truncatedReplacement S n f g χ F u.val = (taggedReplacement S f g n (countMultiplier S n χ F u)).val := by
  simp [truncatedReplacement]

/-- The move preserves the sector of the spin counts if both orbitals have the same spin. -/
theorem truncatedReplacement_trace (S : Lattice) {n : ℕ} (τ : SpinTrace n) (s : Fin 2) (f g : SpinOrbital S)
    (unit : ‖g‖=1) (hs : modeSpin s f) (gs : modeSpin s g) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ))
    (u : FermionSpace S n) (hu : u.val∈τ.space S) : truncatedReplacement S n f g χ F u.val∈τ.space S := by
  rw [truncatedReplacement_val]
  exact taggedReplacement_trace S τ s f g unit hs gs _ (countMultiplier_trace S τ χ F u hu)

/-- The adjoint of the move has norm at most `‖f‖` times the norm of the function restricted to
the shell. -/
theorem truncatedReplacement_reverse (S : Lattice) {n : ℕ} (f g : SpinOrbital S) (unit : ‖g‖=1) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ))
    (sf : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → f t = 0)
    (sg : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → g t = 0) (u : FermionSpace S n) :
    ‖(truncatedReplacement S n f g χ F).adjoint u.val‖ ≤ ‖f‖ * ‖countMultiplier S n χ F u‖ := by
  let G := countMultiplier S n χ F
  have adj : G.adjoint = G := by
    ext1 x
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (G v).val x.val = inner ℂ v.val (G x).val
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [countMultiplier_ae S χ F v,countMultiplier_ae S χ F x] with q h₁ h₂
    change inner ℂ ((G v).val q) (x.val q) = inner ℂ (v.val q) ((G x).val q)
    change (G v).val q = _ at h₁
    change (G x).val q = _ at h₂
    simp only [h₁,h₂,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    ring
  simp only [truncatedReplacement,ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,show (countMultiplier S n χ F).adjoint = G from adj]
  cases n with
  | zero => simp [taggedReplacement]; positivity
  | succ n =>
    let v := countMultiplier S (n+1) χ F u
    change ‖(countMultiplier S (n+1) χ F ((taggedReplacement S f g (n+1)).adjoint u)).val‖ ≤ _
    simp only [taggedReplacement,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_apply]
    rw [←count_replacement_commutes S χ F g f sg sf]
    change ‖createMode f ((createMode g).adjoint v)‖ ≤ ‖f‖*‖v‖
    have cu : ‖(createMode (n:=n) g).adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact (createMode_norm_le g).trans_eq unit
    have h := (createMode f).le_opNorm ((createMode g).adjoint v)
    exact h.trans (mul_le_mul (createMode_norm_le f) (((createMode g).adjoint.le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right cu (norm_nonneg _)).trans_eq (one_mul _))) (norm_nonneg _) (norm_nonneg f))

end ThermalCrystals.Spectator
