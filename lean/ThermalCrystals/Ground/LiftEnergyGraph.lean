import ThermalCrystals.Ground.LiftEnergyTests
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The native mixed energy graph of the lifted variable and the transverse form -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The first factor carries the full transverse form. The remaining factors record
the lifted Cartesian gradients divided by √2, with the physical kinetic normalization. -/
abbrev EnergyRows (n : ℕ) (F H : Type*) [NormedAddCommGroup F] [NormedAddCommGroup H] :=
  WithLp 2 (Column n F × PiLp 2 (fun _ : Fin n => Column n H))

def transverseRow : EnergyRows n F H →L[ℝ] Column n F := WithLp.fstL 2 ℝ _ _

def valueRow (I : F →L[ℝ] H) : EnergyRows n F H →L[ℝ] Column n H :=
  (I.compLpL 2 volume).comp transverseRow

def gradientRow (j : Fin n) : EnergyRows n F H →L[ℝ] Column n H :=
  Real.sqrt 2 • ((PiLp.proj 2 _ j).comp (WithLp.sndL 2 ℝ _ _))

private def testEquation (I : F →L[ℝ] H) (φ : Space n → ℝ)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Space n) : EnergyRows n F H →L[ℝ] H :=
  (derivativeTest φ hd hc v).comp (valueRow I) +
    ∑ j, v j • (scalarTest φ hd hc).comp (gradientRow j)

/-- The mixed form domain consists of actual transverse form columns whose ambient
weak Cartesian gradients equal the rows of the Hilbert energy graph. -/
def energyGraph (n : ℕ) (I : F →L[ℝ] H) : Submodule ℝ (EnergyRows n F H) :=
  ⨅ (φ : Space n → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Space n),
    (testEquation I φ hd hc v).ker

instance energyGraph_complete (n : ℕ) (I : F →L[ℝ] H) : CompleteSpace (energyGraph n I) := by
  have closed : IsClosed (energyGraph n I : Set (EnergyRows n F H)) := by
    simp only [energyGraph,Submodule.coe_iInf]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _
  exact closed.completeSpace_coe

theorem mem_energyGraph_iff (I : F →L[ℝ] H) (z : EnergyRows n F H) :
    z ∈ energyGraph n I ↔ HasHilbertWeakGradientN (valueRow I z) (fun j => gradientRow j z) := by
  rw [weakGradient_iff_tests]
  simp only [energyGraph,Submodule.mem_iInf,LinearMap.mem_ker,testEquation,ContinuousLinearMap.coe_coe,
    add_apply,comp_apply,sum_apply,smul_apply]

def energyValue (I : F →L[ℝ] H) : energyGraph n I →L[ℝ] Column n H :=
  (valueRow I).comp (energyGraph n I).subtypeL

def energyTransverse (I : F →L[ℝ] H) : energyGraph n I →L[ℝ] Column n F :=
  transverseRow.comp (energyGraph n I).subtypeL

def energyGradient (I : F →L[ℝ] H) (j : Fin n) : energyGraph n I →L[ℝ] Column n H :=
  (gradientRow j).comp (energyGraph n I).subtypeL

theorem energyValue_gradient (I : F →L[ℝ] H) (z : energyGraph n I) :
    HasHilbertWeakGradientN (energyValue I z) (fun j => energyGradient I j z) :=
  (mem_energyGraph_iff I z.val).mp z.property

theorem energyGradient_norm_le (I : F →L[ℝ] H) (j : Fin n) : ‖energyGradient I j‖ ≤ Real.sqrt 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  change ‖Real.sqrt 2 • z.val.snd j‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (PiLp.norm_apply_le z.val.snd j).trans (WithLp.norm_snd_le _ z.val)

theorem energyTransverse_norm_le (I : F →L[ℝ] H) : ‖energyTransverse (n := n) I‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  change ‖z.val.ofLp.1‖ ≤ ‖z.val‖
  exact WithLp.norm_fst_le _ z.val

/-- The form inner product is the actual transverse energy plus one half of the sum of
Cartesian kinetic pairings. -/
theorem energy_inner (I : F →L[ℝ] H) (u v : energyGraph n I) :
    inner ℝ u v = inner ℝ (energyTransverse I u) (energyTransverse I v) +
      (1/2:ℝ) * ∑ j, inner ℝ (energyGradient I j u) (energyGradient I j v) := by
  change inner ℝ u.val v.val = inner ℝ u.val.fst v.val.fst +
    (1/2:ℝ) * ∑ j, inner ℝ (Real.sqrt 2 • u.val.snd j) (Real.sqrt 2 • v.val.snd j)
  rw [WithLp.prod_inner_apply,PiLp.inner_apply]
  simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),← Finset.mul_sum]
  ring_nf
  rfl

end ThermalCrystals.Ground.LiftRegularity
