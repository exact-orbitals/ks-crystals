import ThermalCrystals.Ground.PhysicalConormalGroundColumn
import ThermalCrystals.Ground.GenericConormalInteriorStep

/-! # Compact first-tag support of the original conormal graph -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "μ" => (volume : Measure Phys)
local notation "Y" => Lp H 2 μ

omit [CompleteSpace F] in
set_option maxHeartbeats 750000 in
/-- Reconstruct the full graph from its physical value and first weak
derivatives, keeping the original root and its compact support. -/
theorem graph_with_tag_support (E : F →L[ℂ] Y) (w : Lp F 2 μ) (D : Fin 3 → Lp Y 2 μ)
    (weak : HasHilbertWeakGradient (E.compLp w) (fun i => D i)) {c : Phys} {χ : Phys → ℝ}
    (cut : HasCompactSupport χ) {f : Phys × Phys → H}
    (rep : ∀ᵐ x ∂μ, ⇑(E (w x)) =ᵐ[μ] fun y => f (x,y))
    (vanish : ∀ x y, χ (x+c)=0 → f (x,y)=0) :
    ∃ v : graph (E.compLpL 2 μ), v.val.fst=w ∧ ∃ R : ℝ, ∀ᵐ x ∂μ,
      x∉closedBall (0:Phys) R → observed E v x=0 := by
  let p : Jet (Lp F 2 μ) Y := WithLp.toLp 2 (w,WithLp.toLp 2 D)
  have h : p∈graph (E.compLpL 2 μ) := (mem_graph_iff _ _).mpr weak
  let v : graph (E.compLpL 2 μ) := ⟨p,h⟩
  obtain ⟨R,hR⟩ := cut.isBounded.subset_closedBall c
  refine ⟨v,rfl,R,?_⟩
  filter_upwards [E.coeFn_compLp w,rep] with x ev ef out
  change E.compLp w x=0
  rw [ev]
  apply Lp.ext
  filter_upwards [ef,Lp.coeFn_zero H 2 μ] with y ey ez
  rw [ey,ez]
  apply vanish
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  apply out
  simpa only [mem_closedBall,dist_eq_norm,sub_zero,add_sub_cancel_right] using hR hs

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
