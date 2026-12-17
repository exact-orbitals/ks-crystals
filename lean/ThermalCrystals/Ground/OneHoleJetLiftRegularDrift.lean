import ThermalCrystals.Ground.OneHoleJetLiftRegularShift

/-! # Third derivatives of the radial drift

At length three the ordinary estimate applies in dimensions above
six. In dimension five only the top coefficient needs the radial
gradient Hardy estimate. The physical energy jet stops at length four.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget
open private source_nil from ThermalCrystals.Ground.LiftPhysicalEnergyStep
open private short_factor scaled_jet from ThermalCrystals.Ground.OneHoleJetLiftHessianDrift

variable {d : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem drift_factor_three (n : ℕ) (κ : ℝ) :
    ∃ C : ℝ, ∀ w : List (Fin n), w.length ≤ 3 → physicalDriftFactor κ w ≤ C := by
  obtain ⟨A,_,small⟩ := short_factor n κ
  obtain ⟨U,hu⟩ := (Set.finite_range (fun p : Fin n × Fin n × Fin n =>
    physicalDriftFactor κ [p.1,p.2.1,p.2.2])).bddAbove
  refine ⟨max A U,?_⟩
  intro w hw
  by_cases h : w.length ≤ 2
  · exact (small w h).trans (le_max_left _ _)
  have len : w.length = 3 := by omega
  cases w with
  | nil => simp at len
  | cons i w =>
    cases w with
    | nil => simp at len
    | cons j w =>
      cases w with
      | nil => simp at len
      | cons k w =>
        cases w with
        | nil => exact (hu ⟨(i,j,k),rfl⟩).trans (le_max_right _ _)
        | cons m w => simp only [List.length_cons] at len; omega

private theorem drift_three (hn : 4 < 2*d+3) (κ B : ℝ) (hB : 0 ≤ B)
    (G J : List (Fin (2*d+3)) → Space (2*d+3) → H)
    (src : IsHilbertSobolevJet 3 G) (jet : IsHilbertSobolevJet 4 J)
    (budget : ∀ a, a.length ≤ 4 → (∫ x, ‖J a x‖^2) ≤ B^2)
    (radial : d = 1 → ∃ f : ℝ → H, J [] =ᵐ[volume] fun x => f ‖x‖) :
    (∀ a, a.length < 3 → HasHilbertWeakGradientN (physicalDriftSource κ G J a)
      (fun i => physicalDriftSource κ G J (i::a))) ∧
    ∀ a, a.length ≤ 3 → ‖physicalDriftSource κ G J a‖ ≤
      ‖jetColumn (G a)‖ + physicalDriftFactor κ a*B + |κ^2/2| * ‖jetColumn (J a)‖ := by
  by_cases hs : 6 < 2*d+3
  · exact ⟨physicalDriftSource_subcritical (κ := κ) src jet (by omega) hs,
      physicalDriftSource_subcritical_bound (p := 3) κ B hB G J jet budget hs⟩
  have hd : d = 1 := by omega
  subst d
  obtain ⟨f,hf⟩ := radial rfl
  exact ⟨physicalDriftSource_critical 1 (κ := κ) src jet hf,
    physicalDriftSource_critical_bound 1 κ B hB G J jet budget hf⟩

def oneHoleDriftThreeCost (n : ℕ) (κ D B : ℝ) : ℝ :=
  let U := (drift_factor_three n κ).choose
  let R := oneHoleRegularMass B
  8*D*(U*R + |κ^2/2| * R)

/-- Only the zero word needs radiality, and only in dimension five.
The scalar shift is handled independently of this drift estimate. -/
theorem oneHole_regular_drift (hn : 4 < 2*d+3) (κ : ℝ)
    (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖)
    (v : List (Fin (2*d+3)) → energyGraph (2*d+3) I)
    (read : ∀ a, a.length < 3 → ∀ i, energyValue I (v (i::a)) = energyGradient I i (v a))
    {B D : ℝ} (bd : ∀ a, a.length ≤ 3 → ‖v a‖ ≤ B)
    (radial : d = 1 → ∃ f : ℝ → H, ⇑(energyValue I (v [])) =ᵐ[volume] fun x => f ‖x‖)
    (φ : Cutoff (2*d+3)) (cap : OneHoleCutBudget φ D)
    (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D) :
    OneHoleThirdSource (cutColumn φ (originalDriftForcing I κ (fun _ => 0) (v [])))
      (oneHoleDriftThreeCost (2*d+3) κ D B) := by
  obtain ⟨jet,_,_,_,spent⟩ := oneHole_third_graph_columns I hI v read bd
  let J := physicalEnergyJet I v
  let G := fun a x => (0:ℝ) • J a x
  let R := oneHoleRegularMass B
  have pos := (norm_nonneg _).trans (bd [] (by simp))
  have hR : 0 ≤ R := by unfold R oneHoleRegularMass; positivity
  have sub : IsHilbertSobolevJet 3 J :=
    ⟨fun a ha => jet.memLp a (by omega),fun a ha => jet.weak a (by omega)⟩
  have src : IsHilbertSobolevJet 3 G := sub.smul 0
  have budget (a : List (Fin (2*d+3))) (ha : a.length ≤ 4) :
      (∫ x, ‖J a x‖^2) ≤ R^2 := by
    have m : MemLp (J a) 2 volume := jet.memLp a ha
    rw [← column_norm_sq m]
    exact pow_le_pow_left₀ (norm_nonneg _) (spent a ha) 2
  obtain ⟨weak,cost⟩ := drift_three hn κ R hR G J src jet budget radial
  let U := (drift_factor_three (2*d+3) κ).choose
  have bound (a : List (Fin (2*d+3))) (ha : a.length ≤ 3) :
      ‖physicalDriftSource κ G J a‖ ≤ U*R + |κ^2/2| * R := by
    have zero : jetColumn (G a) = 0 := by
      dsimp only [G]
      rw [scaled_jet 0 (sub.memLp a ha),zero_smul]
    refine (cost a ha).trans ?_
    rw [zero,norm_zero,zero_add]
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((drift_factor_three (2*d+3) κ).choose_spec a ha) hR)
      (mul_le_mul_of_nonneg_left (spent a (by omega)) (abs_nonneg _))
  have eq : physicalDriftSource κ G J [] = originalDriftForcing I κ (fun _ => 0) (v []) := by
    change physicalDriftSource κ G (physicalEnergyJet I v) [] = _
    rw [source_nil]
    simp only [G,zero_smul]
  rw [← eq]
  exact oneHole_third_cut φ cap dcap (physicalDriftSource κ G J) weak bound

end ThermalCrystals.Ground.LiftRegularity
