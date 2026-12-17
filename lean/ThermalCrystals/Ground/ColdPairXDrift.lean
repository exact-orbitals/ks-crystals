import ThermalCrystals.Ground.LiftChartEnergy
import ThermalCrystals.Ground.LiftCutoffPlateau
import ThermalCrystals.Ground.ColdAxisPoint
import ThermalCrystals.Ground.LiftReceiverProbe

/-! # The X drift and scalar shift on the observed pair

Use the two equalities of pairScalarRead. The observation B is the
composed spectator mask and count weight. D tests the measured Y column.
The X gauge already contributes κ²/2 in physicalDriftSource.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n : ℕ} {Q H Y : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B

/-- The equality of observed gradients suffices for the full drift column. -/
theorem pairXDriftColumn (I : Q →L[ℝ] H) (B : H →L[ℝ] H) (D : Y →L[ℝ] H)
    (a : energyGraph n I) (κ c : ℝ) (hn : 2 < n)
    (R : energyGraph n I →L[ℝ] Column n H)
    (law : ∀ v : energyGraph n I, ⇑(R v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    {T : List (Fin n) → Space n → Y}
    (jet : IsHilbertSobolevJet 1 T)
    (rows : (obs B) (energyValue I a) = (obs D) (jetColumn (T [])) ∧
      ∀ i, (obs B) (energyGradient I i a) = (obs D) (jetColumn (T [i]))) :
    (obs B) (R a + c • energyValue I a) =
      (obs D) (physicalDriftSource κ (fun _ _ => 0) T [] + c • jetColumn (T [])) := by
  have eq : R a = originalDriftForcing I κ (fun _ => 0) a :=
    Lp.ext ((law a).trans (originalXForce_read I κ a).symm)
  rw [eq, map_add, map_smul, rows.1, measuredDrift hn I B D a κ jet rows,
    map_add, map_smul]

private theorem pairPlateauGradient (I : Q →L[ℝ] H) (ξ : Cutoff n) (z : energyGraph n I)
    {Ω : Set (Space n)} (ho : IsOpen Ω) (flat : ∀ x ∈ Ω, ξ x = 1) (i : Fin n) :
    ∀ᵐ x ∂volume, x ∈ Ω → energyGradient I i (cutEnergy I ξ z) x = energyGradient I i z x := by
  rw [cutEnergy_gradient]
  filter_upwards [Lp.coeFn_add (cutColumn (cutDeriv i ξ) (energyValue I z))
    (cutColumn ξ (energyGradient I i z)), cutColumn_ae (cutDeriv i ξ) (energyValue I z),
    cutColumn_ae ξ (energyGradient I i z)] with x add dx g hx
  have d := cutDeriv_eq_zero_of_plateau ξ ho flat hx i
  rw [add, Pi.add_apply, dx, g, d, zero_smul, zero_add, flat x hx, one_smul]

-- Only the drift sees the derivative of the cutoff.
private theorem pairPlateauDrift (I : Q →L[ℝ] H) (ξ : Cutoff n) (z : energyGraph n I) (κ : ℝ)
    (R : energyGraph n I →L[ℝ] Column n H)
    (law : ∀ v : energyGraph n I, ⇑(R v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    {Ω : Set (Space n)} (ho : IsOpen Ω) (flat : ∀ x ∈ Ω, ξ x = 1)
    {φ : Space n → ℝ} (b : MemLp φ 2 volume) (sub : tsupport φ ⊆ Ω) :
    probe b (cutColumn ξ (R z)) =
      probe b (R (cutEnergy I ξ z)) := by
  refine (ColumnTransport.probe_local b (cutColumn ξ (R z))
    (R (cutEnergy I ξ z)) ?_).trans (probe_apply b _).symm
  have val : ⇑(energyValue I (cutEnergy I ξ z)) =ᵐ[volume] fun x => ξ x • energyValue I z x := by
    rw [cutEnergy_value]
    exact cutColumn_ae _ _
  filter_upwards [cutColumn_ae ξ (R z), law z,
    law (cutEnergy I ξ z), val, ae_all_iff.mpr (pairPlateauGradient I ξ z ho flat)]
    with x cut pz pa v g hx
  simp only [cut, pz, pa, v, flat x (sub hx), one_smul, fun i => g i (sub hx)]

private theorem pairShiftProbe (ξ : Cutoff n) (c : ℝ) {φ : Space n → ℝ} (b : MemLp φ 2 volume)
    (u v w : Column n H) (h : probe b (cutColumn ξ u) = probe b v) :
    probe b (cutColumn ξ (u + c • w)) = probe b (v + c • cutColumn ξ w) := by
  simp only [← tagCutMap_apply, map_add, map_smul] at h ⊢
  rw [h]

/-- The derivative of the X cutoff vanishes on the open plateau.
This is precisely the drift and shift part of m1ModeKinetic with
c = C + ζ²/2. The remaining kinetic integral is separate. -/
theorem pairXDriftProbe (I : Q →L[ℝ] H) (B : H →L[ℝ] H) (D : Y →L[ℝ] H)
    (ξ : Cutoff n) (z : energyGraph n I) (κ c : ℝ) (hn : 2 < n)
    (R : energyGraph n I →L[ℝ] Column n H)
    (law : ∀ v : energyGraph n I, ⇑(R v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    {T : List (Fin n) → Space n → Y} (jet : IsHilbertSobolevJet 1 T)
    (rows : let a := cutEnergy I ξ z
            (obs B) (energyValue I a) = (obs D) (jetColumn (T [])) ∧
            ∀ i, (obs B) (energyGradient I i a) = (obs D) (jetColumn (T [i])))
    {Ω : Set (Space n)} (ho : IsOpen Ω) (flat : ∀ x ∈ Ω, ξ x = 1)
    {φ : Space n → ℝ} (b : MemLp φ 2 volume) (sub : tsupport φ ⊆ Ω) :
    probe b ((obs B) (cutColumn ξ (R z + c • energyValue I z))) =
      D ((∫ x, φ x • physicalDriftSource κ (fun _ _ => 0) T [] x) +
        c • (∫ x, φ x • T [] x)) := by
  let a := cutEnergy I ξ z
  have eq : probe b (cutColumn ξ (R z + c • energyValue I z)) =
      probe b (R a + c • energyValue I a) := by
    rw [show energyValue I a = _ from cutEnergy_value I ξ z]
    exact pairShiftProbe ξ c b _ _ _ (pairPlateauDrift I ξ z κ R law ho flat b sub)
  have value : probe b (jetColumn (T [])) = ∫ x, φ x • T [] x := by
    refine ColumnTransport.probe_local b _ (T []) ?_
    exact (jetColumn_ae (jet.memLp [] (by simp))).mono fun _ h _ => h
  rw [ColumnTransport.probe_map B, eq, ← ColumnTransport.probe_map B,
    pairXDriftColumn I B D a κ c hn R law jet rows, ColumnTransport.probe_map D]
  apply congrArg D
  rw [map_add, map_smul, value, probe_apply]

end ThermalCrystals.Ground.ColdGain
