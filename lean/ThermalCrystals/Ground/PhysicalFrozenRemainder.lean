import ThermalCrystals.Ground.PhysicalSecondTagSignedSource
import ThermalCrystals.Ground.PhysicalSecondTagFirstFlux

/-! # The x-dependent remainder of the actual two-tag spectator form -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K)

/-- Subtract the actual spectator form at the same y and x=0. The difference
of shifted forms cancels the constant mass shift. -/
def frozenXForm (Q : Γ.NormingExteriorForm hN gr X Y δ C) (u v : Q.Carrier) (z : Phys × Phys) : ℂ :=
  referenceChartPair Q u v z-referenceChartPair Q u v (0,z.2)

theorem PhysicalSecondTagFields.rest_split (u v : Q.Carrier) (z : Phys × Phys) (hy : z.2 ∈ closedBall (0:Phys) a) :
    (Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
      z.1 z.2 (Q.evaluation u) (Q.evaluation v)).re =
    inner ℝ (F.op 0 Fin.elim0 z.2 u) v + (frozenXForm Q u v z).re -
      C*(inner ℂ (Q.evaluation u) (Q.evaluation v)).re := by
  rw [F.patch_pair 0 Fin.elim0 z.2 hy]
  change _=(referenceChartPair Q u v (0,z.2)).re + _ - _
  simp only [frozenXForm,Complex.sub_re,referenceChartPair,twoHoleShiftedFormPair,Complex.add_re,Complex.re_ofReal_mul]
  ring

include F in
/-- All y derivatives are differences of true joint jets at points with the
same y. The full operator norm of the difference gains one power of |x|. -/
theorem PhysicalSecondTagFields.frozen_jet_difference (d : ℕ) (u v : Q.Carrier) (z : Phys × Phys) (hz : ‖z‖≤a) :
    ‖iteratedFDeriv ℝ d (referenceChartPair Q u v) z-iteratedFDeriv ℝ d (referenceChartPair Q u v) (0,z.2)‖ ≤
      K (d+1)*(‖u‖*‖v‖)*‖z.1‖ := by
  let f := iteratedFDeriv ℝ d (referenceChartPair Q u v)
  have bounds (p : Phys × Phys) (hp : p∈closedBall 0 a) :
      ‖fderiv ℝ f p‖≤K (d+1)*(‖u‖*‖v‖) := by
    rw [show f=iteratedFDeriv ℝ d (referenceChartPair Q u v) from rfl,norm_fderiv_iteratedFDeriv]
    exact F.chart.jets _ u v p (mem_closedBall_zero_iff.mp hp)
  have diff (p : Phys × Phys) (hp : p∈closedBall 0 a) : DifferentiableAt ℝ f p :=
    ((F.chart.regular u v p (mem_closedBall_zero_iff.mp hp)).iteratedFDeriv_right (m:=1) (by simp)).differentiableAt (by simp)
  have hz' : (0,z.2)∈closedBall (0:Phys × Phys) a := mem_closedBall_zero_iff.mpr
    ((show ‖((0:Phys),z.2)‖≤‖z‖ by simp [Prod.norm_def]).trans hz)
  have est := (convex_closedBall (0:Phys × Phys) a).norm_image_sub_le_of_norm_fderiv_le diff bounds hz' (mem_closedBall_zero_iff.mpr hz)
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,max_eq_left (norm_nonneg _)] using est

include F in
theorem PhysicalSecondTagFields.frozenXForm_bound (u v : Q.Carrier) (z : Phys × Phys) (hz : ‖z‖≤a) :
    ‖frozenXForm Q u v z‖ ≤ K 1*(‖u‖*‖v‖)*‖z.1‖ := by
  have e := F.frozen_jet_difference 0 u v z hz
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,←map_sub,LinearIsometryEquiv.norm_map] at e
  exact e

end ThermalCrystals.Ground.GroundCell
