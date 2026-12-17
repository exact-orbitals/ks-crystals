import ThermalCrystals.Ground.PhysicalFrozenOperator

/-! # The operator remainder represents the differentiated physical form difference -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
local notation "P" => Phys × Phys

include F in
/-- All mixed derivative directions are retained in the first term. The
frozen term sees only the y components. In particular a pure x derivative
annihilates that term. -/
theorem FullSpectatorFields.remainder_pair (d : ℕ) (t : Fin d → P) (z : P) (hz : ‖z‖<b) (small : b≤a) (u v : Q.Carrier) :
    inner ℝ (G.remainder d t z u) v = (iteratedFDeriv ℝ d (frozenXForm Q u v) z t).re := by
  let L : P →L[ℝ] P := (ContinuousLinearMap.inr ℝ Phys Phys).comp (ContinuousLinearMap.snd ℝ Phys Phys)
  let f := referenceChartPair Q u v
  let U := ball (0:P) a
  have zl : ‖L z‖≤‖z‖ := by change ‖((0:Phys),z.2)‖≤‖z‖; simp [Prod.norm_def]
  have inside : L z∈U := mem_ball_zero_iff.mpr (zl.trans_lt (hz.trans_le small))
  have opened : IsOpen (L ⁻¹' U) := isOpen_ball.preimage L.continuous
  have smooth : ContDiffOn ℝ d f U := fun w hw => ((F.chart.regular u v w (mem_ball_zero_iff.mp hw).le).of_le (by simp)).contDiffWithinAt
  have comp := L.iteratedFDerivWithin_comp_right smooth isOpen_ball.uniqueDiffOn opened.uniqueDiffOn inside (i:=d) (by simp)
  rw [iteratedFDerivWithin_of_isOpen d opened inside,iteratedFDerivWithin_of_isOpen d isOpen_ball inside] at comp
  have fd : ContDiffAt ℝ d f z := (F.chart.regular u v z (hz.trans_le small).le).of_le (by simp)
  have gd : ContDiffAt ℝ d (f ∘ L) z := ((F.chart.regular u v (L z) (mem_ball_zero_iff.mp inside).le).of_le (by simp)).comp z L.contDiff.contDiffAt
  change inner ℝ ((G.op d t z) u-(G.op d (fun i => L (t i)) (L z)) u) v=
    (iteratedFDeriv ℝ d (f-f ∘ L) z t).re
  rw [inner_sub_left,G.patch d t z hz.le,G.patch d _ (L z) (zl.trans hz.le),iteratedFDeriv_sub_apply fd gd,comp]
  rfl

/-- The non-frozen regular spectator term splits into the actual frozen
operator, the original multiplication remainder, and the negative scalar shift. -/
theorem FullSpectatorFields.regular_graph_split (z : P) (hz : ‖z‖<b) (small : b≤a) (u v : Q.Carrier) :
    (Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
      z.1 z.2 (Q.evaluation u) (Q.evaluation v)).re =
    inner ℝ (F.op 0 Fin.elim0 z.2 u) v+inner ℝ (G.remainder 0 Fin.elim0 z u) v-
      C*(inner ℂ (Q.evaluation u) (Q.evaluation v)).re := by
  rw [G.remainder_pair F 0 Fin.elim0 z hz small u v]
  exact F.rest_split u v z (mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans (hz.le.trans small)))

end ThermalCrystals.Ground.GroundCell
