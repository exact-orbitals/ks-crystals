module

public import ThermalCrystals.Ground.LiftChartCutoff

/-! # Compact cutoff of a mixed-domain vector, including its transverse form -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The mixed energy rows with the Cartesian derivatives divided by the square root of two. -/
def energyRows (t : Column n F) (g : Fin n → Column n H) : EnergyRows n F H :=
  WithLp.toLp 2 (t,WithLp.toLp 2 (fun i => (Real.sqrt 2)⁻¹ • g i))

omit [CompleteSpace F] [CompleteSpace H] in
theorem gradientRow_energyRows (t : Column n F) (g : Fin n → Column n H) (i : Fin n) :
    gradientRow i (energyRows t g) = g i := by
  change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • g i) = _
  rw [smul_smul,mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0),one_smul]

/-- Form a mixed-domain vector from the transverse vector and the weak
derivatives of its image, with the original one-half kinetic normalization. -/
def energyOf (I : F →L[ℝ] H) (t : Column n F) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume t) (fun j => g j)) : energyGraph n I :=
  ⟨energyRows t g,(mem_energyGraph_iff I _).mpr (by
    change HasHilbertWeakGradientN (I.compLpL 2 volume t) (fun j => gradientRow j (energyRows t g))
    simpa only [gradientRow_energyRows] using weak)⟩

/-- A compact tag cutoff also multiplies the transverse form column in its own norm. -/
def cutEnergy (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) : energyGraph n I :=
  energyOf I (cutColumn χ (energyTransverse I w))
    (fun j => cutColumn (cutDeriv j χ) (energyValue I w) + cutColumn χ (energyGradient I j w)) (by
      rw [cutColumn_compLp]
      exact cutColumn_gradient χ _ _ (energyValue_gradient I w))

omit [CompleteSpace F] in
theorem cutEnergy_transverse (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) :
    energyTransverse I (cutEnergy I χ w) = cutColumn χ (energyTransverse I w) := rfl

omit [CompleteSpace F] in
theorem cutEnergy_value (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) :
    energyValue I (cutEnergy I χ w) = cutColumn χ (energyValue I w) :=
  cutColumn_compLp I χ (energyTransverse I w)

omit [CompleteSpace F] in
/-- The Cartesian gradient of a cutoff energy vector obeys the product rule. -/
theorem cutEnergy_gradient (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) (i : Fin n) :
    energyGradient I i (cutEnergy I χ w) =
      cutColumn (cutDeriv i χ) (energyValue I w) + cutColumn χ (energyGradient I i w) :=
  gradientRow_energyRows _ _ i

end ThermalCrystals.Ground.LiftRegularity
