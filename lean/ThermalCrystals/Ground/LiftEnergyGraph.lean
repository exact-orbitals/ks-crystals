module

public import ThermalCrystals.Ground.LiftEnergyTests
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The mixed energy graph of the lifted variable and the transverse form -/

@[expose] public noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The first factor carries the full transverse form. The remaining factors record
the lifted Cartesian gradients divided by √2, with the kinetic normalization. -/
abbrev EnergyRows (n : ℕ) (F H : Type*) [NormedAddCommGroup F] [NormedAddCommGroup H] :=
  WithLp 2 (Column n F × PiLp 2 (fun _ : Fin n => Column n H))

/-- Projection onto the transverse form row. -/
def transverseRow : EnergyRows n F H →L[ℝ] Column n F := WithLp.fstL 2 ℝ _ _

/-- The kinetic image of the transverse form row. -/
def valueRow (I : F →L[ℝ] H) : EnergyRows n F H →L[ℝ] Column n H :=
  (I.compLpL 2 volume).comp transverseRow

/-- The Cartesian gradient row with its kinetic normalization removed. -/
def gradientRow (j : Fin n) : EnergyRows n F H →L[ℝ] Column n H :=
  Real.sqrt 2 • ((PiLp.proj 2 _ j).comp (WithLp.sndL 2 ℝ _ _))

/-- The weak integration-by-parts equation tested against a smooth scalar function and a direction.
-/
def testEquation (I : F →L[ℝ] H) (φ : Euclid n → ℝ)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Euclid n) : EnergyRows n F H →L[ℝ] H :=
  (derivativeTest φ hd hc v).comp (valueRow I) +
    ∑ j, v j • (scalarTest φ hd hc).comp (gradientRow j)

/-- The mixed form domain consists of transverse form columns whose ambient
weak Cartesian gradients equal the rows of the Hilbert energy graph. -/
def energyGraph (n : ℕ) (I : F →L[ℝ] H) : Submodule ℝ (EnergyRows n F H) :=
  ⨅ (φ : Euclid n → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Euclid n),
    (testEquation I φ hd hc v).ker

instance energyGraph_complete (n : ℕ) (I : F →L[ℝ] H) : CompleteSpace (energyGraph n I) := by
  have closed : IsClosed (energyGraph n I : Set (EnergyRows n F H)) := by
    simp only [energyGraph,Submodule.coe_iInf]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _
  exact closed.completeSpace_coe

omit [CompleteSpace F] in
theorem mem_energyGraph_iff (I : F →L[ℝ] H) (z : EnergyRows n F H) :
    z ∈ energyGraph n I ↔ HasHilbertWeakGradientN (valueRow I z) (fun j => gradientRow j z) := by
  rw [weakGradient_iff_tests]
  simp only [energyGraph,Submodule.mem_iInf,LinearMap.mem_ker,testEquation,ContinuousLinearMap.coe_coe,
    add_apply,comp_apply,sum_apply,smul_apply]

/-- The kinetic value of a vector in the mixed energy graph. -/
def energyValue (I : F →L[ℝ] H) : energyGraph n I →L[ℝ] Column n H :=
  (valueRow I).comp (energyGraph n I).subtypeL

/-- The transverse form row of a mixed energy graph vector. -/
def energyTransverse (I : F →L[ℝ] H) : energyGraph n I →L[ℝ] Column n F :=
  transverseRow.comp (energyGraph n I).subtypeL

/-- A Cartesian gradient of a vector in the mixed energy graph. -/
def energyGradient (I : F →L[ℝ] H) (j : Fin n) : energyGraph n I →L[ℝ] Column n H :=
  (gradientRow j).comp (energyGraph n I).subtypeL

omit [CompleteSpace F] in
theorem energyValue_gradient (I : F →L[ℝ] H) (z : energyGraph n I) :
    HasHilbertWeakGradientN (energyValue I z) (fun j => energyGradient I j z) :=
  (mem_energyGraph_iff I z.val).mp z.property

omit [CompleteSpace F] in
theorem energyGradient_norm_le (I : F →L[ℝ] H) (j : Fin n) : ‖energyGradient I j‖ ≤ Real.sqrt 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  change ‖Real.sqrt 2 • z.val.snd j‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (PiLp.norm_apply_le z.val.snd j).trans (WithLp.norm_snd_le _ z.val)

omit [CompleteSpace F] in
/-- The form inner product is the transverse energy plus one half of the sum of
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
