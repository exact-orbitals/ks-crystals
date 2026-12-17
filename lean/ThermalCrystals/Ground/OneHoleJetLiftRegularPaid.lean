import ThermalCrystals.Ground.OneHoleJetLiftRegularCut
import ThermalCrystals.Ground.OneHoleJetLiftRegularRadial

/-! # Payment of the regular test on the original quotient

Use the padded third graph for each term of the localized split.
Only its empty physical column needs radiality at the critical order.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open private scaled_jet from ThermalCrystals.Ground.OneHoleJetLiftHessianDrift

variable {n d : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem shift_out (I : F →L[ℝ] H) (b : energyGraph n I)
    (κ t : ℝ) (φ : Cutoff n) :
    cutColumn φ (originalDriftForcing I κ (fun x => t • energyValue I b x) b) =
      t • cutColumn φ (energyValue I b) +
        cutColumn φ (originalDriftForcing I κ (fun _ => 0) b) := by
  have sc := scaled_jet t (Lp.memLp (energyValue I b))
  rw [show jetColumn (⇑(energyValue I b)) = energyValue I b by simp [jetColumn,Lp.memLp]] at sc
  have zero : jetColumn (fun _ : Space n => (0:H)) = 0 := by
    simpa only [zero_smul] using scaled_jet 0 (Lp.memLp (energyValue I b))
  have split : originalDriftForcing I κ (fun x => t • energyValue I b x) b =
      t • energyValue I b + originalDriftForcing I κ (fun _ => 0) b := by
    unfold originalDriftForcing
    rw [sc,zero,zero_add,add_assoc]
  rw [split,← tagCutMap_apply,map_add,map_smul,tagCutMap_apply,tagCutMap_apply]

def oneHoleRegularCost (n : ℕ) (κ T D B : ℝ) : ℝ :=
  (T*(8*D*oneHoleRegularMass B) + oneHoleDriftThreeCost n κ D B) +
    oneHoleChartThreeCost n D B

/-- For every actual tested third graph, the regular summand costs a
quarter of the quotient energy plus twice the squared source cost. -/
theorem oneHole_regular_test_paid (hn : 4 < 2*d+3)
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
    OneHoleRegularTest I (tagMaskedColumn φ K (energyValue I w)) (U-P)
      ((Real.sqrt 2 * oneHoleRegularCost (2*d+3) κ T D B)^2) := by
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
  exact oneHole_regular_test_of_third I _
    (oneHole_third_source_sub (oneHole_third_source_add shift drift) cut)

end ThermalCrystals.Ground.LiftRegularity
