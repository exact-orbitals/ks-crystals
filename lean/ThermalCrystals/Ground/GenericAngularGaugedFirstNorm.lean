import ThermalCrystals.Ground.GenericAngularGaugedProduct
import ThermalCrystals.Ground.GenericAngularPrimaryKinetic

/-! # Joint kinetic norms of all six physical gauged derivatives -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary
open private gauge_joint_mem from ThermalCrystals.Ground.GenericAngularGaugedFibre
open private add_centres_preserving dir_prod_top from ThermalCrystals.Ground.GenericAngularGaugedProduct
open private twoTagChartLift_memLp twoTag_cutoff_gradient from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private cd sectorY from ThermalCrystals.Ground.GenericAngularGroundGaugeSlice
open private sectorX from ThermalCrystals.Ground.GenericAngularPrimaryKinetic
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "P" => Phys × Phys
local notation "ν" => (volume : Measure P)
local notation "Fam" => ℕ → SpaceSpinL2 S N

/-- Joint L² of the y-gauged column and all six derivatives, including the
derivatives of both physical spatial cutoffs, for any bounded spectator map. -/
theorem twoColumn_yGauge_joint_H1_norms (Γ : GroundCell M l hl) (hn : 2≤N)
    (T : K →L[ℂ] K) (c R : Phys) (ζ : ℝ) (cut : FieldTagCutoffs S) :
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dx := Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    MemLp (fun z : P => cuspGauge ζ z.2 • f (z.1+c) z.2) 2 ν ∧
    (∀ i, MemLp (fun z : P => cuspGauge ζ z.2 • dx z.2 i z.1) 2 ν) ∧
    ∀ i, MemLp (fun z : P => cuspGaugeD ζ (f (z.1+c)) (dy (z.1+c)) i z.2) 2 ν := by
  intro f dx dy
  obtain ⟨b,hb⟩ := cut.cy.isBounded.subset_closedBall R
  have lift (χ η : Phys → ℝ) (sx : Continuous χ) (sy : Continuous η) (cx : HasCompactSupport χ) (cy : HasCompactSupport η)
      (ix : tsupport χ⊆tsupport cut.χ) (iy : tsupport η⊆tsupport cut.η) (u : Fam) :
      MemLp (fun z : P => cuspGauge ζ z.2 • Γ.chartXSlice hn T c R χ η u z.2 z.1) 2 ν := by
    have mf := twoTagChartLift_memLp S cut.b cut.d sx sy cx cy (ix.trans cut.ix) (iy.trans cut.iy) (Γ.twoLevelColumn_memLp hn u)
    apply gauge_joint_mem ζ b ((T.comp_memLp' mf).comp_measurePreserving (add_centres_preserving c R))
    apply Filter.Eventually.of_forall
    intro z h
    have off : z.2+R∉tsupport η := by
      intro k
      have a := mem_closedBall.mp (hb (iy k))
      simp only [dist_eq_norm,add_sub_cancel_right,not_le.mpr h] at a
    simp only [Function.comp_def,twoTagChartLift,image_eq_zero_of_notMem_tsupport off,mul_zero,zero_smul,map_zero]
  have normFam (u : Fam) := lift _ _ cut.sx.continuous cut.sy.continuous cut.cx cut.cy (fun _ h => h) (fun _ h => h) u
  have mf := normFam Γ.cell.ψ
  refine ⟨mf,fun i => ?_,fun i => ?_⟩
  · let b := twoTag_cutoff_gradient cut.sx cut.cx i
    have m := (lift _ _ b.1 cut.sy.continuous b.2.1 cut.cy b.2.2 (fun _ h => h) Γ.cell.ψ).add
      (normFam (sectorX hn Γ.cell.ψ i))
    exact m.ae_eq (.of_forall fun p => (smul_add ..).symm)
  · let b := twoTag_cutoff_gradient cut.sy cut.cy i
    have m := (lift _ _ cut.sx.continuous b.1 cut.cx b.2.1 (fun _ h => h) b.2.2 Γ.cell.ψ).add
      (normFam (sectorY hn Γ.cell.ψ i))
    have g : MemLp (fun z : P => cuspGauge ζ z.2 • dy (z.1+c) i z.2) 2 ν :=
      m.ae_eq (.of_forall fun p => (smul_add ..).symm)
    exact (((dir_prod_top i).const_mul ζ).smul (r:=2) mf).add g

end GroundCell
end ThermalCrystals.Ground
