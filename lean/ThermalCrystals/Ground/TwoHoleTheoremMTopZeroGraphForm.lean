import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
import ThermalCrystals.Ground.TwoHoleJointRepresentative

/-! # Read the local joint form column of a recovered X graph -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local instance formGraphInner (I : F →L[ℝ] H) : InnerProductSpace ℝ (energyGraph 3 I) :=
  Submodule.innerProductSpace (energyGraph 3 I)

private theorem form_uncurry (q : Column n (Column 3 F)) :
    ∃ W : Space n × Phys → F, StronglyMeasurable W ∧ MemLp W 2 volume ∧
      (eLpNorm W 2 volume).toReal = ‖q‖ ∧
      ∀ᵐ x ∂(volume : Measure (Space n)), ⇑(q x) =ᵐ[volume] fun y => W (x,y) := by
  let μ : Measure (Space n) := volume
  let ν : Measure Phys := volume
  obtain ⟨W, sm, mem, rep⟩ := JointRepresentative.uncurry_exists (μ := μ) (ν := ν) q
  refine ⟨W, sm, mem, ?_, rep⟩
  change (eLpNorm W 2 (μ.prod ν)).toReal = _
  have h := JointRepresentative.Wit.eLpNorm_eq (q := q) (v := W) ⟨sm, rep⟩
  rw [h, toReal_eNorm]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- In the graph produced by the last X difference, the transverse
space is itself the y graph. Read only its form component. The
kinetic identification is local and only in iterated a.e. coordinates. -/
theorem topZero_form_of_x_graph (I : F →L[ℝ] H)
    (u : energyGraph n (energyValue (n := 3) I))
    {O : Set (Space n × Phys)} (hO : MeasurableSet O)
    {f : Space n × Phys → H} (hf : MemLp f 2 volume)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      (x,y) ∈ O → energyValue (n := n) (energyValue (n := 3) I) u x y = f (x,y)) :
    ∃ W : Space n × Phys → F, MemLp W 2 volume ∧
      (eLpNorm W 2 volume).toReal ≤ ‖u‖ ∧
      (fun z => I (W z)) =ᵐ[volume.restrict O] f := by
  let μ : Measure (Space n) := volume
  let ν : Measure Phys := volume
  let J := energyValue (n := 3) I
  letI : NormedSpace ℝ (energyGraph n J) := Submodule.normedSpace (energyGraph n J)
  let T := energyTransverse (n := n) J
  let t := T u
  let R := energyTransverse (n := 3) I
  let q := R.compLpL 2 μ t
  have norm (x : energyGraph 3 I) : ‖R x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using R.le_of_opNorm_le (energyTransverse_norm_le I) x
  have bound : ‖q‖ ≤ ‖u‖ := by
    refine le_trans (b := ‖t‖) ?_ ?_
    · apply Lp.norm_le_norm_of_ae_le
      filter_upwards [R.coeFn_compLpL t] with x hx
      change q x = R (t x) at hx
      rw [hx]
      exact norm _
    · have hT : ‖T‖ ≤ 1 := energyTransverse_norm_le (n := n) J
      exact (T.le_of_opNorm_le hT u).trans_eq (one_mul ‖u‖)
  refine Exists.elim (form_uncurry (n := n) (F := F) q) (fun W data => ?_)
  have sm := data.1
  have rep := data.2.2.2
  refine ⟨W, data.2.1, data.2.2.1.trans_le bound, ?_⟩
  have hfm : AEStronglyMeasurable f (μ.prod ν) := hf.aestronglyMeasurable
  let v := hfm.mk f
  have eq : f =ᵐ[μ.prod ν] v := hfm.ae_eq_mk
  have smv : StronglyMeasurable v := hfm.stronglyMeasurable_mk
  have ms : MeasurableSet {z : Space n × Phys | I (W z) = v z} := by
    have h := ((I.continuous.comp_stronglyMeasurable sm).sub smv).norm
    convert measurableSet_eq_fun h.measurable (measurable_const (a := (0 : ℝ))) using 1
    ext z
    simp only [mem_ofPred_eq, norm_eq_zero, Pi.sub_apply, sub_eq_zero]
  have ms' : MeasurableSet {z : Space n × Phys | z ∈ O → I (W z) = v z} := by
    convert hO.compl.union ms using 1
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
  refine EventuallyEq.trans ?_ (ae_restrict_of_ae eq.symm)
  apply (ae_restrict_iff' hO).mpr
  refine (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := ν) ms').mpr ?_
  filter_upwards [read, rep, Measure.ae_ae_of_ae_prod eq, R.coeFn_compLpL t,
    J.coeFn_compLpL t] with x rx wx vx tx jx
  change q x = R (t x) at tx
  change energyValue (n := n) J u x = J (t x) at jx
  rw [tx] at wx
  filter_upwards [wx, vx, I.coeFn_compLpL (R (t x)), rx] with y wy vy iy ry
  intro inside
  change R (t x) y = W (x,y) at wy
  change J (t x) y = I (R (t x) y) at iy
  exact (congrArg I wy.symm).trans (iy.symm.trans
    ((congrArg (fun a : Column 3 H => a y) jx.symm).trans ((ry inside).trans vy)))

end ThermalCrystals.Ground.LiftRegularity
