import ThermalCrystals.Ground.LiftCutoffPlateau
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedChart

/-! # Read the physical derivative inside the padded cutoff -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- An inner receiver chart supported in an open plateau of the outer cutoff
does not see a derivative of the outer cutoff. The spectator gate is unchanged. -/
theorem receiver_seed_plateau_read (I : F →L[ℝ] H) (K : H →L[ℝ] H)
    (ξ χ : Cutoff n) (Ω : Set (Space n)) (hΩ : IsOpen Ω)
    (inside : tsupport (⇑χ) ⊆ Ω) (plateau : ∀ y ∈ Ω, ξ y = 1)
    (i : Fin n) (w : energyGraph n I) :
    cutColumn χ (K.compLpL 2 volume (energyGradient I i (cutEnergy I ξ w))) =
      cutColumn χ (K.compLpL 2 volume (energyGradient I i w)) := by
  let u := energyValue I w
  let v := energyGradient I i w
  let q := cutColumn (cutDeriv i ξ) u + cutColumn ξ v
  suffices eq : cutColumn χ q = cutColumn χ v by
    rw [cutEnergy_gradient, ← cutColumn_compLp, ← cutColumn_compLp, eq]
  apply Lp.ext
  filter_upwards [cutColumn_ae χ q, cutColumn_ae χ v,
    Lp.coeFn_add (cutColumn (cutDeriv i ξ) u) (cutColumn ξ v),
    cutColumn_ae (cutDeriv i ξ) u, cutColumn_ae ξ v] with y hq hv hadd hdu hdv
  change cutColumn χ q y = cutColumn χ v y
  rw [hq, hv]
  by_cases hy : y ∈ Ω
  · have zero := cutDeriv_eq_zero_of_plateau ξ hΩ plateau hy i
    change q y = (cutColumn (cutDeriv i ξ) u) y + (cutColumn ξ v) y at hadd
    rw [hadd, hdu, hdv, zero, zero_smul, zero_add, plateau y hy, one_smul]
  · have vanish : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hy (inside hs))
    simp only [vanish, zero_smul]

/-- Export a one-gated carrier for the derivative of the original predecessor
on the inner chart, from one for the derivative of the padded predecessor. -/
theorem receiver_seed_plateau_carrier (I : F →L[ℝ] H) (K : H →L[ℝ] H)
    (ξ χ : Cutoff n) (Ω : Set (Space n)) (hΩ : IsOpen Ω)
    (inside : tsupport (⇑χ) ⊆ Ω) (plateau : ∀ y ∈ Ω, ξ y = 1)
    (i : Fin n) (w z : energyGraph n I)
    (read : energyValue I z = K.compLpL 2 volume (energyGradient I i (cutEnergy I ξ w))) :
    energyValue I (cutEnergy I χ z) = cutColumn χ (K.compLpL 2 volume (energyGradient I i w)) := by
  rw [cutEnergy_value, read, receiver_seed_plateau_read I K ξ χ Ω hΩ inside plateau i w]

end ThermalCrystals.Ground.LiftRegularity
