import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1UniformInputs
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPhysicalCuts
import ThermalCrystals.Ground.TwoHoleTheoremMFinalChart
import ThermalCrystals.Ground.MovingSmearFieldBasic
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0LetterCost
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0PairCost
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0RootCost
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Observe

/-! # Pre-cell prices for the three stages of the unweighted receiver -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open LiftRegularity M1Tight

/-- The cost of one predecessor at the inner mask. G₂ enters once,
and the IMS estimate uses the 4δ collar. -/
def m2ReceiverBill (Λ : Lattice) (d : ℕ) (δ D A G : ℝ) (χ : Cutoff (2*d+3)) (ω : Cutoff 3)
    (g s : List (Fin (2*d+3)) → ℝ) : ℝ :=
  let u := topZeroBoxCost χ ω |A|
  m1TowerPrice (d+2) D (fun _ a => topZeroBoxCost χ ω |G| a + g a) (fun _ => s)
    u (fun w => topZeroIMSCost Λ (4*δ) * u w)

/-- To price a successor use only the already completed terminal
bounds. The second letter retains both ordered first derivatives. -/
def m2ReceiverCosts (Λ : Lattice) (d : ℕ) (δ Z ζ C D : ℝ) (B : ℕ → ℝ) (A G : ℝ)
    (χ ξ : Cutoff (2*d+3)) (ω η : Cutoff 3) (e : List (Fin 3)) :
    (List (Fin (2*d+3)) → ℝ) × (List (Fin (2*d+3)) → ℝ) :=
  let κ := twoHoleKappa Z d
  let bill := m2ReceiverBill Λ d δ D A G χ ω
  let g₀ := m2ReceiverRootCost χ ω κ ζ C |A|
  let p₀ := bill g₀ (fun _ => 0)
  let g₁ := fun k => m2ReceiverLetterCost κ ζ C χ ξ ω η k A
  let s₁ := fun _ : List (Fin (2*d+3)) => Real.sqrt D * B 1 * p₀
  let p₁ := fun k => bill (g₁ k) s₁
  match e with
  | [] => (g₀,fun _ => 0)
  | [k] => (g₁ k,s₁)
  | j::k::_ =>
    let g₂ := m2ReceiverPairCost χ ξ ω j k κ ζ (C+ζ^2/2) A
    let s₂ := m1TowerDualCost (d+2) χ ξ ω j k ζ D A
      (fun _ => Real.sqrt D * B 2 * p₀ + Real.sqrt D * B 1 * p₁ j + Real.sqrt D * B 1 * p₁ k)
    (g₂,s₂)

def m2ReceiverBudget (Λ : Lattice) {d : ℕ} {r L : ℝ} (W : M1PhysicalCuts d r L)
    (δ Z ζ C D : ℝ) (B : ℕ → ℝ) (A G : ℝ) : ℝ :=
  let costs := m2ReceiverCosts Λ d δ Z ζ C D B A G W.χ W.ξ W.ω W.η
  let ordinary := fun e w => topZeroBoxCost W.χ W.ω |G| w + (costs e).1 w
  let u := topZeroBoxCost W.χ W.ω |A|
  let loss := fun w => topZeroIMSCost Λ (4*δ) * u w
  radiusBudget (2*d+3) (d+3) W.ht
    (m1TowerPrice (d+2) D ordinary (fun e => (costs e).2) u loss)

theorem m2_receiver_cap (Λ : Lattice) (m : ℕ) {r L : ℝ} (W : ∀ d, M1PhysicalCuts d r L)
    (δ Z ζ C D : ℝ) (B : ℕ → ℝ) (A G : ℝ) :
    ∃ cap ≥ (0:ℝ), ∀ d ≤ m, m2ReceiverBudget Λ (W d) δ Z ζ C D B A G ≤ cap := by
  let f := fun d => m2ReceiverBudget Λ (W d) δ Z ζ C D B A G
  obtain ⟨K,hK⟩ := ((Set.finite_Iic m).image f).bddAbove
  exact ⟨max 0 K,le_max_left _ _,fun d hd =>
    (show f d ≤ K from hK ⟨d,hd,rfl⟩).trans (le_max_right _ _)⟩

end ThermalCrystals.Ground
