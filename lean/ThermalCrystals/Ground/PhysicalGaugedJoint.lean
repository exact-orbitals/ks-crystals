import ThermalCrystals.Ground.GenericAngularGaugedProduct
import ThermalCrystals.Ground.PhysicalFrozenDerivative

/-! # A joint form-norm representative of the second-site-gauged ground column -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain GroundCell PhysicalBoundary
open private tagCoords_symm_preserving from ThermalCrystals.Ground.GenericAngularGroundColumn
open private add_centres_preserving from ThermalCrystals.Ground.GenericAngularGaugedProduct
open private gauge_joint_mem from ThermalCrystals.Ground.GenericAngularGaugedFibre
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "n" => M.q*l^3-2
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)

/-- The same exterior-masked and second-site-gauged physical representative
lies in the original joint L² form norm, before currying into the varying graph. -/
theorem twoColumn_joint_gauged_form (Γ : GroundCell M l hl) (hn : 2≤M.q*l^3) (c R : Phys) {δ : ℝ} (hδ : 0<δ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (I : E →L[ℂ] ColumnSpace' S n) (inj : Function.Injective I)
    (range : ∀ v, TwoHoleFormDomain (greenProjection S c) (greenProjection S R) δ v ↔ ∃ q, I q=v)
    (cut : FieldTagCutoffs S) (ζ : ℝ) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let T := twoHoleSmoothMask S n X Y δ
    let f := fun p : P => Γ.twoColumn hn (X+greenProjection S p.1,Y+greenProjection S p.2)
    let m := fun p : P => cut.χ (p.1+c)*cut.η (p.2+R)
    ∃ u : Lp E 2 μ, (fun p => I (u p)) =ᵐ[μ] fun p => (m p*cuspGauge ζ p.2) • T (f p) := by
  intro X Y T f m
  obtain ⟨q,_,eqn,_,_⟩ := Γ.twoColumn_localized_form_graph hn X Y hδ I inj range cut.b cut.d
    cut.sx cut.sy cut.cx cut.cy cut.ix cut.iy (Y:=univ) (subset_univ _)
  let U := fun p : P => q (jointTagCoords.symm (p.1+c,p.2+R))
  have tr := tagCoords_symm_preserving.comp (add_centres_preserving c R)
  have mU : MemLp U 2 μ := (Lp.memLp q).comp_measurePreserving tr
  have uv : (fun p => I (U p)) =ᵐ[μ] fun p => m p • T (f p) := by
    filter_upwards [tr.quasiMeasurePreserving.ae eqn] with p ep
    change I (U p) = T (twoTagChartLift S cut.χ cut.η (Γ.twoColumn hn)
      (jointTagCoords (jointTagCoords.symm (p.1+c,p.2+R)))) at ep
    rw [jointTagCoords.apply_symm_apply] at ep
    change I (U p)=T ((cut.χ (p.1+c)*cut.η (p.2+R)) • Γ.twoColumn hn
      (greenProjection S (p.1+c),greenProjection S (p.2+R))) at ep
    rw [T.map_smul_of_tower,greenProjection_add,greenProjection_add,add_comm (greenProjection S p.1),
      add_comm (greenProjection S p.2)] at ep
    exact ep
  obtain ⟨r,hr⟩ := cut.cy.isBounded.subset_closedBall R
  have out (p : P) (h : r<‖p.2‖) : p.2+R∉tsupport cut.η := by
    intro mem
    have inBall := mem_closedBall.mp (hr mem)
    simp only [dist_eq_norm,add_sub_cancel_right,not_le.mpr h] at inBall
  have mg := gauge_joint_mem ζ r mU (uv.mono fun p h big => inj (by
    change I (U p)=m p • T (f p) at h
    exact h.trans (by simp only [m,image_eq_zero_of_notMem_tsupport (out p big),mul_zero,zero_smul,map_zero])))
  refine ⟨mg.toLp _,?_⟩
  filter_upwards [mg.coeFn_toLp,uv] with p val rep
  change I (U p)=m p • T (f p) at rep
  rw [val,I.map_smul_of_tower,rep,smul_smul]
  exact congrArg (fun r : ℝ => r • T (f p)) (mul_comm ..)

end GroundCell
end ThermalCrystals.Ground
