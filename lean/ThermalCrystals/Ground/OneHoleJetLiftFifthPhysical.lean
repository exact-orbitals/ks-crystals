import ThermalCrystals.Ground.OneHoleJetLiftFifthRow
import ThermalCrystals.Ground.OneHoleJetLiftFourthPaid

/-! # A single remaining test on the physical fourth graph

Choose all costs and the cell threshold before the cell and angular
mode. The signed estimate uses the same fourth graph as the regular
term. The error graph has one fewer mask and one more count weight.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private shift_out from ThermalCrystals.Ground.OneHoleJetLiftRegularPaid
variable {d : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Retain the third columns before the one-sided regular estimate. -/
private theorem regular_columns (hn : 4 < 2*d+3)
    (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖) (K : H →L[ℝ] H)
    (w : energyGraph (2*d+3) I) (ψ φ : Cutoff (2*d+3))
    (flat : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (κ t : ℝ) (f : Column (2*d+3) H) {B T D : ℝ}
    (rows : OneHoleEnergyRows 3 I K w ψ B) (ht : |t| ≤ T) (hφ : OneHoleRegularCut φ D)
    (radial : d = 1 → ∃ b : ℝ → H,
      ⇑(cutColumn ψ (K.compLpL 2 volume (energyValue I w))) =ᵐ[volume] fun x => b ‖x‖) :
    let P := tagMaskedColumn φ K (f - t • energyValue I w)
    let G := originalDriftForcing I κ (⇑f) w
    let U := K.compLpL 2 volume (cutColumn φ G - chartError I φ w)
    OneHoleThirdSource (U-P) (oneHoleRegularCost (2*d+3) κ T D B) := by
  intro P G U
  obtain ⟨v,ev,read,bd⟩ := rows
  have rad : d = 1 → ∃ b : ℝ → H, ⇑(energyValue I (v [])) =ᵐ[volume] fun x => b ‖x‖ := by
    rw [ev]
    exact radial
  let A := t • cutColumn φ (energyValue I (v []))
  let D₀ := cutColumn φ (originalDriftForcing I κ (fun _ => 0) (v []))
  have eq : U-P = (A+D₀) - chartError I φ (v []) := by
    unfold U G
    rw [oneHole_lift_localized_split (n := 2*d+3) (by omega) I K w (v []) ψ φ flat ev κ t f,
      shift_out I (v []) κ t φ]
    unfold P A D₀
    abel
  have shift := oneHole_regular_shift I hI v read bd ht φ hφ.cap hφ.first
  have drift := oneHole_regular_drift hn κ I hI v read bd rad φ hφ.cap hφ.first
  have cut := oneHole_regular_chart I hI v read bd φ hφ
  rw [eq]
  exact oneHole_third_source_sub (oneHole_third_source_add shift drift) cut

end LiftRegularity

/-- An unconditioned construction of the rows and the estimate conditional
only on the specified test, independently for each ordered word. -/
theorem oneHole_lift_fifth_ready {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (shift D : ℝ) (d p q m : ℕ), 4 < 2*d+3 →
    ∃ (B C Y A T : ℝ) (L : ℕ), 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ Y ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+6)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ ξ ψ φ : Cutoff (2*d+3),
            tsupport (⇑ξ) ⊆ ball 0 R → tsupport (⇑ψ) ⊆ ball 0 R → tsupport (⇑φ) ⊆ ball 0 R →
            (∀ x ∈ tsupport (⇑ψ), ⇑ξ =ᶠ[𝓝 x] fun _ => 1) →
            (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) →
            (∃ b : ℝ → ℝ, ∀ x, ψ x = b ‖x‖) →
            OneHoleRegularCut ξ D → OneHoleRegularCut ψ D → OneHoleRegularCut φ D →
            let t := shift + oneHoleNuclearPart M l hl g z 0
            let P := tagMaskedColumn φ K (F - t • energyValue I w)
            let G := originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w
            let U := K.compLpL 2 volume (cutColumn φ G - chartError I φ w)
            OneHoleFifthReady I (tagMaskedColumn φ K (energyValue I w)) P (U-P) B C Y A T := by
  by_contra hne1
  obtain ⟨r₀,h₀,c₀,o₀,fourth⟩ := oneHole_lift_fourth_paid M c hc hδ η hη hr hfit hclear
  obtain ⟨r₁,h₁,_,_,third⟩ := oneHole_lift_third_paid M c hc hδ η hη hr hfit hclear
  obtain ⟨r₂,h₂,_,_,signed⟩ := oneHole_signed_hessian_step M c hc hδ η hη hr hfit hclear
  obtain ⟨r₃,h₃,_,_,hess⟩ := oneHole_increment_hessian_paid M c hc hδ η hη hr hfit hclear
  apply hne1
  refine ⟨min r₀ (min r₁ (min r₂ r₃)),lt_min h₀ (lt_min h₁ (lt_min h₂ h₃)),
    (min_le_left _ _).trans c₀,(min_le_left _ _).trans o₀,?_⟩
  intro R hR le shift D d p q m hn
  by_contra hne2
  obtain ⟨le₀,le₁,le₂,le₃⟩ := (show R ≤ r₀ ∧ R ≤ r₁ ∧ R ≤ r₂ ∧ R ≤ r₃ by
    simpa only [le_min_iff] using le)
  obtain ⟨N,_,L₀,nuc⟩ := exists_oneHoleNuclearPart_zero_bound M c hc
  obtain ⟨C,L₁,hC,gate⟩ := oneHole_lift_power_gate M c hδ η hη r_obs p q (m+5)
  obtain ⟨B,L₂,hB,target⟩ := fourth R hR le₀ shift D d p q (m+1) hn
  obtain ⟨Y,L₃,hY,err⟩ := fourth R hR le₀ shift D d p (q+1) m hn
  obtain ⟨B₀,L₄,_,pad⟩ := third R hR le₁ shift D d p q (m+2) hn
  obtain ⟨A,L₅,step⟩ := signed R hR le₂ D d p q (m+1)
  obtain ⟨A₀,L₆,_,force⟩ := hess R hR le₃ D d p q (m+2)
  apply hne2
  let T := oneHoleRegularCost (2*d+3) (oneHoleCuspRate Z d) (|shift|+N) D B₀
  refine ⟨B,C,Y,A,T,max L₀ (max L₁ (max L₂ (max L₃ (max L₄ (max L₅ L₆))))),hB,hC,hY,?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode ξ ψ φ far outer inside high flat rad hξ hψ hφ t P G U
  by_contra hne3
  obtain ⟨l₀,l₁,l₂,l₃,l₄,l₅,l₆⟩ :=
    (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l ∧ L₃ ≤ l ∧ L₄ ≤ l ∧ L₅ ≤ l ∧ L₆ ≤ l by
      simpa only [max_le_iff] using hL)
  apply hne3
  have ht : |t| ≤ |shift|+N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl l₀ E.cell.green_eq g))
  have hI : ∀ v, ‖I v‖ ≤ ‖v‖ :=
    fun v => (Q.evaluation.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  let s := δ / 2 / (l : ℝ)
  let V := E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ)
  let J := (oneHoleLiftGateMap S z s V (m+5)).restrictScalars ℝ
  let H := fun f : Q.Carrier => OneHoleLiftTest z s (δ / 4 / (l : ℝ)) (Q.evaluation f)
  by_contra hne4
  obtain ⟨L,compat,sym,range,ims⟩ := gate l hl l₁ E g shift Q
  apply hne4
  have rows : OneHoleEnergyRows 3 I K w ψ B₀ :=
    pad l hl l₄ E g Q a χ w F mode ξ ψ far outer high hξ.cap hξ.first hψ.cap hψ.first
      (fun i => hψ.second i i)
  have reg : OneHoleThirdSource (U-P) T :=
    LiftRegularity.regular_columns hn I hI K w ψ φ flat (oneHoleCuspRate Z d) t F rows ht hφ
      (fun _ => oneHole_regular_mode_radial mode K ψ outer rad)
  have inc : OneHoleHessian P A₀ := force l hl l₆ E g shift Q a χ w F mode φ inside hφ.cap
  have split : U = P + (U-P) := by abel
  exact oneHole_fifth_ready I Q.evaluation_injective' H w G (ball 0 R) mode.law L K J hC
    compat sym ims range φ inside
    (target l hl l₂ E g Q a χ w F mode ξ ψ φ far outer inside high flat rad hξ hψ hφ)
    (err l hl l₃ E g Q a χ w F mode ξ ψ φ far outer inside high flat rad hξ hψ hφ)
    P (U-P) split inc reg
    (step l hl l₅ E g shift Q a χ w F mode ψ φ outer inside flat hψ.cap hφ.cap hφ.first)

end ThermalCrystals.Ground
