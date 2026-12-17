import ThermalCrystals.Ground.GenericConormalAdjointGradient
import ThermalCrystals.Ground.LiftRadialDriftColumnGradient
import ThermalCrystals.Ground.LiftPhysicalEnergyStep
import ThermalCrystals.Ground.PhysicalVaryingTagCutIMS

/-! # The localized derivative of both terms in the original Coulomb drift -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open private gradient_add gradient_smul gradient_sum from ThermalCrystals.Ground.LiftPhysicalDriftSource

private def driftSlot (κ : ℝ) (j : Fin n) (v : Column n H) : Column n H :=
  jetColumn (fun x => liftDriftComponent κ j x • v x)

private theorem mask_slot (hn : 2<n) (θ : Cutoff n) (K : H →L[ℝ] H) (κ : ℝ) (j : Fin n) (v : Column n H) :
    tagMaskedColumn θ K (driftSlot κ j v) = driftSlot κ j (tagMaskedColumn θ K v) := by
  have bnd := liftDriftComponent_memLp_top hn κ j
  apply Lp.ext
  filter_upwards [tagMaskedColumn_ae θ K (driftSlot κ j v), jetColumn_ae (bnd.smul (Lp.memLp v)),
    tagMaskedColumn_ae θ K v, jetColumn_ae (bnd.smul (Lp.memLp (tagMaskedColumn θ K v)))] with x a b c e
  change driftSlot κ j v x = _ at b
  change driftSlot κ j (tagMaskedColumn θ K v) x = _ at e
  rw [a,b,e]
  change θ x • K (liftDriftComponent κ j x • v x) = liftDriftComponent κ j x • tagMaskedColumn θ K v x
  rw [c,map_smul,smul_comm]

/-- The ordered derivative of the full localized force, written using the
realized mixed rows, the signed radial coefficient derivative and the mass row. -/
def maskedForcingDerivative (I : F →L[ℝ] H) (κ : ℝ) (θ : Cutoff n) (K : H →L[ℝ] H)
    (w : energyGraph n I) (z : Fin n → energyGraph n I) (dp : Fin n → Column n H) (i : Fin n) : Column n H :=
  dp i + (-1:ℝ) • ∑ j : Fin n, jetColumn (fun x =>
    hardyCartesianDerivative (liftDriftComponent κ j) [i] x • energyValue I (z j) x +
      liftDriftComponent κ j x • energyGradient I i (z j) x) +
    (κ^2/2) • (cutColumn (cutDeriv i θ) (K.compLpL 2 volume (energyValue I w)) +
      cutColumn θ (K.compLpL 2 volume (energyGradient I i w)))

/-- The true first mixed-energy rows and a weak gradient of the masked
principal source supply an H¹ right-hand side, including the singular first-tag
direction derivative. No radiality is needed for this step in dimension three. -/
theorem original_forcing_mask_derivative (hn : 2<n) (I : F →L[ℝ] H) (κ : ℝ) (θ : Cutoff n)
    (K : H →L[ℝ] H) (p : Column n H) (w : energyGraph n I) (z : Fin n → energyGraph n I)
    (read : ∀ j, energyValue I (z j) = tagMaskedColumn θ K (energyGradient I j w))
    (dp : Fin n → Column n H) (wp : HasHilbertWeakGradientN (tagMaskedColumn θ K p) (fun j => dp j)) :
    HasHilbertWeakGradientN (tagMaskedColumn θ K (originalDriftForcing I κ (⇑p) w))
      (fun j => maskedForcingDerivative I κ θ K w z dp j) := by
  let M := tagMaskedColumn θ K
  let dz := fun j i => jetColumn (fun x =>
    hardyCartesianDerivative (liftDriftComponent κ j) [i] x • energyValue I (z j) x +
      liftDriftComponent κ j x • energyGradient I i (z j) x)
  have slot (j : Fin n) : HasHilbertWeakGradientN (M (driftSlot κ j (energyGradient I j w)))
      (fun i => dz j i) := by
    rw [show M (driftSlot κ j (energyGradient I j w)) = driftSlot κ j (energyValue I (z j)) from
      (mask_slot hn θ K κ j _).trans (congrArg (driftSlot κ j) (read j).symm)]
    exact (radial_drift_column_gradient hn κ j (energyValue I (z j))
      (fun i => energyGradient I i (z j)) (energyValue_gradient I (z j))).2.2
  let u := K.compLpL 2 volume (energyValue I w)
  let du := fun j => K.compLpL 2 volume (energyGradient I j w)
  have ku : HasHilbertWeakGradientN u (fun j => du j) :=
    weakGradient_congr_ae (HasHilbertWeakGradientN.map_real K (energyValue_gradient I w)
      (Lp.memLp _) (fun j => Lp.memLp _)) (K.coeFn_compLpL _).symm (fun j => (K.coeFn_compLpL _).symm)
  have mass := cutColumn_gradient θ u du ku
  have sum := gradient_sum Finset.univ (fun j => M (driftSlot κ j (energyGradient I j w))) dz (fun j _ => slot j)
  have result := gradient_add (gradient_add wp (gradient_smul (-1:ℝ) sum)) (gradient_smul (κ^2/2) mass)
  have eq : M (originalDriftForcing I κ (⇑p) w) =
      (M p + (-1:ℝ) • ∑ j, M (driftSlot κ j (energyGradient I j w))) +
        (κ^2/2) • cutColumn θ u := by
    have coe : jetColumn (⇑p) = p := by simp [jetColumn,Lp.memLp]
    simp only [originalDriftForcing,driftSlot,map_add,map_smul,map_sum,coe]
    rfl
  change HasHilbertWeakGradientN (M (originalDriftForcing I κ (⇑p) w)) _
  rw [eq]
  exact result

end ThermalCrystals.Ground.LiftRegularity
