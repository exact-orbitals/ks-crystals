import ThermalCrystals.Ground.OneHoleJetLiftDirectionBudget
import ThermalCrystals.Ground.OneHoleJetLiftFourthCut
import ThermalCrystals.Ground.OneHoleJetLiftRegularPaid

/-! # Shift, drift and localization at the first fifth graph

In dimension seven the fourth derivative of the direction times the
gradient needs the radial Hardy endpoint. In higher lifted dimensions
the same fourth-order estimate is subcritical. Only the original
padded value enters the radial hypothesis.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget
open private source_nil from ThermalCrystals.Ground.LiftPhysicalEnergyStep
open private scaled_jet from ThermalCrystals.Ground.OneHoleJetLiftHessianDrift

variable {n d : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem graph_five (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖)
    (v : List (Fin n) → energyGraph n I)
    (read : ∀ a, a.length < 4 → ∀ i, energyValue I (v (i::a)) = energyGradient I i (v a))
    {B : ℝ} (bd : ∀ a, a.length ≤ 4 → ‖v a‖ ≤ B) :
    let J := physicalEnergyJet I v
    let P := fun a => jetColumn (J a)
    IsHilbertSobolevJet 5 J ∧ P [] = energyValue I (v []) ∧
      (∀ i, P [i] = energyGradient I i (v [])) ∧
      (∀ a, a.length < 5 → HasHilbertWeakGradientN (P a) (fun i => P (i::a))) ∧
      ∀ a, a.length ≤ 5 → ‖P a‖ ≤ oneHoleRegularMass B := by
  intro J P
  obtain ⟨_,val,gr,_,low⟩ := oneHole_third_graph_columns I hI v
    (fun a h => read a (by omega)) (fun a h => bd a (by omega))
  have jet : IsHilbertSobolevJet 5 J := physicalEnergyJet_sobolev I 4 v read
  refine ⟨jet,val,gr,jetColumn_gradient jet,?_⟩
  intro a ha
  cases a with
  | nil => exact low [] (by simp)
  | cons i a =>
    have pay := bd a (by simp only [List.length_cons] at ha; omega)
    change ‖jetColumn (⇑(energyGradient I i (v a)))‖ ≤ _
    rw [show jetColumn (⇑(energyGradient I i (v a))) = energyGradient I i (v a) by
      simp [jetColumn,Lp.memLp]]
    exact ((energyGradient I i).le_opNorm _).trans
      ((mul_le_mul (energyGradient_norm_le I i) pay (norm_nonneg _) (Real.sqrt_nonneg _)).trans
        (le_add_of_nonneg_left ((norm_nonneg _).trans pay)))

private theorem drift_four (hd : 2 ≤ d) (κ B : ℝ) (hB : 0 ≤ B)
    (G J : List (Fin (2*d+3)) → Space (2*d+3) → H)
    (src : IsHilbertSobolevJet 4 G) (jet : IsHilbertSobolevJet 5 J)
    (budget : ∀ a, a.length ≤ 5 → (∫ x, ‖J a x‖^2) ≤ B^2)
    (radial : d = 2 → ∃ f : ℝ → H, J [] =ᵐ[volume] fun x => f ‖x‖) :
    (∀ a, a.length < 4 → HasHilbertWeakGradientN (physicalDriftSource κ G J a)
      (fun i => physicalDriftSource κ G J (i::a))) ∧
    ∀ a, a.length ≤ 4 → ‖physicalDriftSource κ G J a‖ ≤
      ‖jetColumn (G a)‖ + physicalDriftFactor κ a*B + |κ^2/2| * ‖jetColumn (J a)‖ := by
  by_cases hs : 8 < 2*d+3
  · exact ⟨physicalDriftSource_subcritical (κ := κ) src jet (by omega) hs,
      physicalDriftSource_subcritical_bound (p := 4) κ B hB G J jet budget hs⟩
  have e : d = 2 := by omega
  subst d
  obtain ⟨f,hf⟩ := radial rfl
  exact ⟨physicalDriftSource_critical 2 (κ := κ) src jet hf,
    physicalDriftSource_critical_bound 2 κ B hB G J jet budget hf⟩

def oneHoleFifthRegularCost (n : ℕ) (κ T D B : ℝ) : ℝ :=
  let U := (oneHole_drift_factor_bound n 4 κ).choose
  let R := oneHoleRegularMass B
  16*D*(T*R + U*R + |κ^2/2| * R) + oneHoleChartFourCost n D R

/-- The regular part of the exact signed sum is paid on the fourth
graph with the same mask and weights. The support plateau is used
before making any differences. -/
theorem oneHole_fifth_regular (hd : 2 ≤ d)
    (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖) (K : H →L[ℝ] H)
    (w : energyGraph (2*d+3) I) (ψ φ : Cutoff (2*d+3))
    (flat : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (κ t : ℝ) (f : Column (2*d+3) H) {B T D : ℝ}
    (rows : OneHoleEnergyRows 4 I K w ψ B) (ht : |t| ≤ T) (hφ : OneHoleRegularCut φ D)
    (h₆ : ∀ i, OneHoleRegularCut (cutDeriv i φ) D)
    (radial : d = 2 → ∃ b : ℝ → H,
      ⇑(cutColumn ψ (K.compLpL 2 volume (energyValue I w))) =ᵐ[volume] fun x => b ‖x‖) :
    let P := tagMaskedColumn φ K (f - t • energyValue I w)
    let G := originalDriftForcing I κ (⇑f) w
    let U := K.compLpL 2 volume (cutColumn φ G - chartError I φ w)
    OneHoleFourthSource (U-P) (oneHoleFifthRegularCost (2*d+3) κ T D B) := by
  intro P G U
  obtain ⟨v,ev,read,bd⟩ := rows
  obtain ⟨jet,val,gr,diff,cost⟩ := graph_five I hI v read bd
  let J := physicalEnergyJet I v
  let A := fun a x => t • J a x
  let R := oneHoleRegularMass B
  let M := (oneHole_drift_factor_bound (2*d+3) 4 κ).choose
  have hR : 0 ≤ R := (norm_nonneg _).trans (cost [] (by simp))
  have rad : d = 2 → ∃ b : ℝ → H, J [] =ᵐ[volume] fun x => b ‖x‖ := by
    change d = 2 → ∃ b : ℝ → H, ⇑(energyValue I (v [])) =ᵐ[volume] fun x => b ‖x‖
    rw [ev]
    exact radial
  have sub : IsHilbertSobolevJet 4 J :=
    ⟨fun a h => jet.memLp a (by omega),fun a h => jet.weak a (by omega)⟩
  have mass (a : List (Fin (2*d+3))) (h : a.length ≤ 5) :
      (∫ x, ‖J a x‖^2) ≤ R^2 := by
    have m : MemLp (J a) 2 volume := jet.memLp a h
    rw [← column_norm_sq m]
    exact pow_le_pow_left₀ (norm_nonneg _) (cost a h) 2
  obtain ⟨weak,budget⟩ := drift_four hd κ R hR A J (sub.smul t) jet mass rad
  have cap (a : List (Fin (2*d+3))) (ha : a.length ≤ 4) :
      ‖physicalDriftSource κ A J a‖ ≤ T*R + M*R + |κ^2/2| * R := by
    have ca : ‖jetColumn (J a)‖ ≤ R := cost a (by omega)
    have sc : ‖jetColumn (A a)‖ ≤ T*R := by
      unfold A
      rw [scaled_jet t (sub.memLp a ha),norm_smul,Real.norm_eq_abs]
      exact mul_le_mul ht ca (norm_nonneg _) ((abs_nonneg _).trans ht)
    exact (budget a ha).trans (add_le_add (add_le_add sc
      (mul_le_mul_of_nonneg_right ((oneHole_drift_factor_bound (2*d+3) 4 κ).choose_spec.2 a ha) hR))
      (mul_le_mul_of_nonneg_left ca (abs_nonneg _)))
  have source := oneHole_fourth_cut φ hφ.cap hφ.first hφ.second
    (physicalDriftSource κ A J) weak cap
  have cut := oneHole_fourth_chart I (v []) (fun a => jetColumn (J a)) val gr diff cost φ h₆
  have eq : U-P = cutColumn φ (physicalDriftSource κ A J []) - chartError I φ (v []) := by
    unfold U G
    rw [oneHole_lift_localized_split (n := 2*d+3) (by omega) I K w (v []) ψ φ flat ev κ t f]
    have root : physicalDriftSource κ A J [] =
        originalDriftForcing I κ (fun x => t • energyValue I (v []) x) (v []) :=
      source_nil I κ A v
    rw [root]
    unfold P
    abel
  rw [eq]
  exact oneHole_fourth_source_sub source cut

end ThermalCrystals.Ground.LiftRegularity
