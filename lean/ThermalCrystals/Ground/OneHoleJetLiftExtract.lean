import ThermalCrystals.Ground.OneHoleJetLiftBudget
import ThermalCrystals.Ground.LiftPhysicalEnergyStep
import ThermalCrystals.Ground.OneHoleFormTrace

/-! # Sobolev extraction from the weighted one-hole energy rows

A graph family through order s supplies the top ambient derivatives at
order s+1. The norm bound includes the number of ordered words. Applying
the final spectator mask is contractive at every order.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private hilbertJetNormSq_le_level_bound from ThermalCrystals.Ground.OneHoleFormTrace
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
variable {n : ℕ} {F : Type*} {H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform squared jet cost from a common mixed graph norm bound. -/
def oneHoleEnergyJetBudget (n s : ℕ) (B : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (s + 1 + 1), (n : ℝ) ^ i) * (B + Real.sqrt 2 * B)^2

private theorem masked_integral_le (T : H →L[ℝ] H) (hT : ∀ v, ‖T v‖ ≤ ‖v‖)
    (u : Column n H) {A : ℝ} (hu : ‖u‖ ≤ A) :
    (∫ x, ‖T (u x)‖ ^ 2) ≤ A^2 := by
  have mass : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  rw [mass]
  have h₁ : Integrable (fun x => ‖T (u x)‖^2) volume :=
    (T.comp_memLp' (Lp.memLp u)).integrable_norm_pow (by norm_num)
  have h₂ : Integrable (fun x => ‖u x‖^2) volume := (Lp.memLp u).integrable_norm_pow (by norm_num)
  apply integral_mono h₁ h₂
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) (hT _) 2

/-- In dimension 2d+3, taking s=d+1 gives exactly the required order d+2.
Only words of length strictly less than s need a row identification. -/
theorem oneHole_energy_jet_extract (I : F →L[ℝ] H) (hI : ∀ v, ‖I v‖ ≤ ‖v‖)
    (T : H →L[ℝ] H) (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (s : ℕ)
    (w : List (Fin n) → energyGraph n I)
    (phys : ∀ a, a.length < s → ∀ i, energyValue I (w (i::a)) = energyGradient I i (w a))
    {B : ℝ} (hB : 0 ≤ B) (paid : ∀ a, a.length ≤ s → ‖w a‖ ≤ B) :
    let J := fun a x => T (physicalEnergyJet I w a x)
    IsHilbertSobolevJet (s+1) J ∧ hilbertJetNormSq J (s+1) ≤ oneHoleEnergyJetBudget n s B := by
  intro J
  refine ⟨(physicalEnergyJet_sobolev I s w phys).map_clm T,
    hilbertJetNormSq_le_level_bound J ((B + Real.sqrt 2 * B)^2) ?_⟩
  intro a ha
  cases a with
  | nil =>
    apply masked_integral_le T hT (energyValue I (w []))
    have contract : ‖energyValue I (w [])‖ ≤ ‖energyTransverse I (w [])‖ := by
      change ‖I.compLpL 2 volume (energyTransverse I (w []))‖ ≤ _
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [I.coeFn_compLpL (energyTransverse I (w []))] with x hx
      rw [hx]
      exact hI _
    refine contract.trans (((energyTransverse I).le_opNorm _).trans ?_)
    refine (mul_le_mul (energyTransverse_norm_le I) (paid [] (Nat.zero_le _))
      (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | cons i a =>
    apply masked_integral_le T hT (energyGradient I i (w a))
    refine ((energyGradient I i).le_opNorm _).trans ?_
    exact (mul_le_mul (energyGradient_norm_le I i) (paid a (by simpa using ha))
      (norm_nonneg _) (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_left hB)

/-- Assemble the differentiated cutoff term and the first mixed graphs.
The order-zero form vector and each first derivative use the same gate. -/
theorem oneHole_energy_jet_two (I : F →L[ℝ] H) (hI : ∀ v, ‖I v‖ ≤ ‖v‖)
    (T : H →L[ℝ] H) (hT : ∀ v, ‖T v‖ ≤ ‖v‖)
    (u : energyGraph n I) (φ : Cutoff n) {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (base : ‖cutEnergy I φ u‖ ≤ B)
    (deriv : ∀ i, ‖cutEnergy I (cutDeriv i φ) u‖ ≤ B)
    (mixed : ∀ i, ∃ z : energyGraph n I,
      energyValue I z = cutColumn φ (energyGradient I i u) ∧ ‖z‖ ≤ V) :
    ∃ J : List (Fin n) → Space n → H, IsHilbertSobolevJet 2 J ∧
      hilbertJetNormSq J 2 ≤ oneHoleEnergyJetBudget n 1 (B + V) ∧
      J [] = fun x => T (cutColumn φ (energyValue I u) x) := by
  choose z read bound using mixed
  let w : List (Fin n) → energyGraph n I
    | [] => cutEnergy I φ u
    | i::_ => cutEnergy I (cutDeriv i φ) u + z i
  have phys : ∀ a, a.length < 1 → ∀ i, energyValue I (w (i::a)) = energyGradient I i (w a) := by
    intro a ha i
    cases a with
    | nil =>
      change energyValue I (cutEnergy I (cutDeriv i φ) u + z i) = energyGradient I i (cutEnergy I φ u)
      rw [map_add,cutEnergy_value,read,cutEnergy_gradient]
    | cons j a => simp at ha
  have paid : ∀ a, a.length ≤ 1 → ‖w a‖ ≤ B + V := by
    intro a _
    cases a with
    | nil => exact base.trans (le_add_of_nonneg_right hV)
    | cons i a => exact (norm_add_le _ _).trans (add_le_add (deriv i) (bound i))
  obtain ⟨jet,cost⟩ := oneHole_energy_jet_extract I hI T hT 1 w phys (add_nonneg hB hV) paid
  refine ⟨_,jet,cost,?_⟩
  change (fun x => T (energyValue I (cutEnergy I φ u) x)) = _
  rw [cutEnergy_value]

end LiftRegularity

end ThermalCrystals.Ground
