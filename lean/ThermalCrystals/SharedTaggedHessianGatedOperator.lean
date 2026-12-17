import ThermalCrystals.SharedTaggedHessianSpin
import ThermalCrystals.SharedTaggedHessianFourier

/-! The real, count-localized replacement in the canonical Hilbert space:
same spin, a local reverse thermal cost with one inverse physical volume,
and no insertion normalization depending on the total particle number. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

def gatedReplacement (S : Lattice) (n : ℕ) (f g : Mode S) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ)) :
    SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n :=
  let W := FermionSpace S n
  W.subtypeL.comp ((taggedReplacement S f g n).comp ((countMultiplier S n χ F).comp W.orthogonalProjectionOnto))

theorem gatedReplacement_val (S : Lattice) {n : ℕ} (f g : Mode S) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ)) (u : FermionSpace S n) :
    gatedReplacement S n f g χ F u.val = (taggedReplacement S f g n (countMultiplier S n χ F u)).val := by
  simp [gatedReplacement]

theorem gatedReplacement_trace (S : Lattice) {n : ℕ} (τ : SpinTrace n) (s : Fin 2) (f g : Mode S)
    (unit : ‖g‖=1) (hs : modeSpin s f) (gs : modeSpin s g) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ))
    (u : FermionSpace S n) (hu : u.val∈τ.space S) : gatedReplacement S n f g χ F u.val∈τ.space S := by
  rw [gatedReplacement_val]
  exact taggedReplacement_trace S τ s f g unit hs gs _ (countMultiplier_trace S τ χ F u hu)

theorem gatedReplacement_reverse (S : Lattice) {n : ℕ} (f g : Mode S) (unit : ‖g‖=1) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ))
    (sf : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → f t = 0)
    (sg : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → g t = 0) (u : FermionSpace S n) :
    ‖(gatedReplacement S n f g χ F).adjoint u.val‖ ≤ ‖f‖ * ‖countMultiplier S n χ F u‖ := by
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
  simp only [gatedReplacement,ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL,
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

end ThermalCrystals.PhysicalSpectator
