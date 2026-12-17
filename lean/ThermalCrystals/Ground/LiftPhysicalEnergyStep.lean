import ThermalCrystals.Ground.LiftPhysicalDriftBudget

/-! # One weighted mixed regularity step from the original drift equation -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The value at order zero and the actual tag-gradient components at every later
order. At the last level these use the preceding vector's graph norm only. -/
def physicalEnergyJet (I : F →L[ℝ] H) (w : List (Fin n) → energyGraph n I) :
    List (Fin n) → Space n → H
  | [] => energyValue I (w [])
  | j::a => energyGradient I j (w a)

theorem physicalEnergyJet_sobolev (I : F →L[ℝ] H) (p : ℕ) (w : List (Fin n) → energyGraph n I)
    (physical : ∀ a, a.length < p → ∀ i, energyValue I (w (i::a))=energyGradient I i (w a)) :
    IsHilbertSobolevJet (p+1) (physicalEnergyJet I w) where
  memLp a _ := by cases a <;> exact Lp.memLp _
  weak a len := by
    have ident (b : List (Fin n)) (h : b.length ≤ p) : physicalEnergyJet I w b = energyValue I (w b) := by
      cases b with
      | nil => rfl
      | cons i a => exact congrArg (fun v : Column n H => (v : Space n → H)) (physical a (by simpa using h) i).symm
    rw [ident a (by omega)]
    exact energyValue_gradient I (w a)

open private jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource

/-- The equation actually tested at the starting order. The singular coefficient
multiplies the true physical gradient in each coordinate. -/
def originalDriftForcing (I : F →L[ℝ] H) (κ : ℝ) (g : Space n → H) (w : energyGraph n I) : Column n H :=
  jetColumn g + (-1:ℝ) • (∑ j, jetColumn (fun x => liftDriftComponent κ j x • energyGradient I j w x)) +
    (κ^2/2) • energyValue I w

private theorem source_nil (I : F →L[ℝ] H) (κ : ℝ) (G : List (Fin n) → Space n → H)
    (w : List (Fin n) → energyGraph n I) :
    physicalDriftSource κ G (physicalEnergyJet I w) [] = originalDriftForcing I κ (G []) (w []) := by
  have coe (v : Column n H) : jetColumn (⇑v) = v := by simp [jetColumn,Lp.memLp]
  have slot (j : Fin n) : chartCutoffJet (liftDriftComponent κ j) (fun v => physicalEnergyJet I w (v++[j])) [] =
      (fun x => liftDriftComponent κ j x • energyGradient I j (w []) x) := by
    funext x
    rw [chartCutoffJet_nil]
    rfl
  unfold physicalDriftSource originalDriftForcing
  simp_rw [slot]
  rw [show physicalEnergyJet I w [] = (energyValue I (w []) : Space n → H) from rfl,coe]

end ThermalCrystals.Ground.LiftRegularity
