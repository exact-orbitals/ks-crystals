import ThermalCrystals.Ground.LiftPhysicalDriftSource
import ThermalCrystals.Ground.LiftChartEnergy
import ThermalCrystals.Ground.GenericAngularCuspEquation

/-! # Multiplication by the singular radial cusp gauge on the lifted energy graph -/

noncomputable section
open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private mul_memLp from ThermalCrystals.Ground.HilbertSobolevCutoff
open private rowsOf gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy
variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem expCut_mem (κ : ℝ) (χ : Cutoff n) (u : Column n H) :
    MemLp (fun x => cuspGauge κ x • cutColumn χ u x) 2 volume := by
  have c : Continuous (cuspGauge (n:=n) κ) := Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  have m := mul_memLp (c.mul χ.continuous) χ.hasCompactSupport.mul_left (Lp.memLp u)
  apply m.ae_eq
  filter_upwards [cutColumn_ae χ u] with x eq
  simp only [Pi.mul_apply,eq,smul_smul]

/-- The localized gauged mode lies in the actual mixed graph and its kinetic
rows are the Cartesian weak product derivatives through the nucleus. -/
theorem exists_lifted_cusp_energy (hn : 2≤n) (I : F →L[ℝ] H) (κ : ℝ) (χ : Cutoff n) (w : energyGraph n I) :
    let b := cutEnergy I χ w
    ∃ v : energyGraph n I, (⇑(energyTransverse I v)=ᵐ[volume] fun x => cuspGauge κ x • energyTransverse I b x) ∧
      (⇑(energyValue I v)=ᵐ[volume] fun x => cuspGauge κ x • energyValue I b x) ∧
      ∀ j, ⇑(energyGradient I j v)=ᵐ[volume] fun x =>
        (κ*cuspDirection j x) • (cuspGauge κ x • energyValue I b x) + cuspGauge κ x • energyGradient I j b x := by
  intro b
  let t := energyTransverse I b
  let f := energyValue I b
  let g := fun j => energyGradient I j b
  have mt : MemLp (fun x => cuspGauge κ x • t x) 2 volume := expCut_mem κ χ (energyTransverse I w)
  have mv : MemLp (fun x => cuspGauge κ x • f x) 2 volume := by
    dsimp only [f,b]
    rw [cutEnergy_value]
    exact expCut_mem κ χ (energyValue I w)
  have md (j : Fin n) : MemLp (fun x => cuspGauge κ x • g j x) 2 volume := by
    have m := (expCut_mem κ (cutDeriv j χ) (energyValue I w)).add (expCut_mem κ χ (energyGradient I j w))
    apply m.ae_eq
    dsimp only [g,b]
    rw [cutEnergy_gradient]
    filter_upwards [Lp.coeFn_add (cutColumn (cutDeriv j χ) (energyValue I w)) (cutColumn χ (energyGradient I j w))] with x h
    simp only [Pi.add_apply,h,smul_add]
  let der := fun (j : Fin n) x => (κ*cuspDirection j x) • (cuspGauge κ x • f x) + cuspGauge κ x • g j x
  obtain ⟨dg,wg⟩ := cuspGauge_weakGradient hn κ (Lp.memLp f) (fun i => Lp.memLp (g i)) (energyValue_gradient I b) mv md
  let T := mt.toLp _
  let d := fun i => (dg i).toLp (der i)
  have ht : ⇑T=ᵐ[volume] fun x => cuspGauge κ x • t x := mt.coeFn_toLp
  have raw : ⇑f=ᵐ[volume] fun x => I (t x) := I.coeFn_compLpL t
  have hf : ⇑(I.compLpL 2 volume T)=ᵐ[volume] fun x => cuspGauge κ x • f x := by
    filter_upwards [I.coeFn_compLpL T,ht,raw] with x e r q
    simp only [e,r,map_smul,q]
  have dd (i : Fin n) : ⇑(d i)=ᵐ[volume] der i := (dg i).coeFn_toLp
  have weak := weakGradient_congr_ae wg hf.symm (fun i => (dd i).symm)
  refine ⟨energyOf I T d weak,ht,hf,fun j => ?_⟩
  change ⇑(gradientRow j (rowsOf T d)) =ᵐ[volume] der j
  rw [gradient_rowsOf]
  exact dd j

end ThermalCrystals.Ground.LiftRegularity
