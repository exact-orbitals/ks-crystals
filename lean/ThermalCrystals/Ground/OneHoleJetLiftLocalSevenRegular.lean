import ThermalCrystals.Ground.OneHoleJetLiftLocalSevenCut
import ThermalCrystals.Ground.OneHoleJetLiftFifthRegular

/-! # A localized source through the radial Hardy endpoint

Use the ordinary drift estimate for s < d+2 and the critical estimate
for s = d+2. Radiality is read on the original padded graph before any
differences. The same localization identity covers both gains.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget
open private source_nil from ThermalCrystals.Ground.LiftPhysicalEnergyStep
open private scaled_jet from ThermalCrystals.Ground.OneHoleJetLiftHessianDrift

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem graph_value_bound (s : ℕ) (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖)
    (v : List (Fin n) → energyGraph n I) {B : ℝ} (bd : ∀ a, a.length ≤ s → ‖v a‖ ≤ B) :
    ∀ a, a.length ≤ s+1 → ‖jetColumn (physicalEnergyJet I v a)‖ ≤ oneHoleRegularMass B := by
  have e (u : Column n H) : jetColumn (⇑u) = u := by simp [jetColumn,Lp.memLp]
  intro a ha
  have pos := (norm_nonneg _).trans (bd [] (by simp))
  unfold oneHoleRegularMass
  cases a with
  | nil =>
    change ‖jetColumn (⇑(energyValue I (v [])))‖ ≤ _
    rw [e]
    have val : ‖energyValue I (v [])‖ ≤ ‖energyTransverse I (v [])‖ := by
      change ‖I.compLpL 2 volume (energyTransverse I (v []))‖ ≤ _
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [I.coeFn_compLpL (energyTransverse I (v []))] with x h
      rw [h]
      exact hI _
    exact val.trans (((energyTransverse I).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (energyTransverse_norm_le I)).trans
        ((bd [] (by simp)).trans (le_add_of_nonneg_right (by positivity)))))
  | cons i a =>
    change ‖jetColumn (⇑(energyGradient I i (v a)))‖ ≤ _
    rw [e]
    have pay := bd a (by simp only [List.length_cons] at ha; omega)
    exact ((energyGradient I i).le_opNorm _).trans
      ((mul_le_mul (energyGradient_norm_le I i) pay (norm_nonneg _) (Real.sqrt_nonneg _)).trans
        (le_add_of_nonneg_left pos))

private theorem word_order {k : ℕ} (U : List (Fin n) → Column n H) {C : ℝ}
    (weak : ∀ a, a.length < k → HasHilbertWeakGradientN (U a) (fun i => U (i::a)))
    (cap : ∀ a, a.length ≤ k → ‖U a‖ ≤ C)
    (s : ℕ) (w : List (Fin n)) (le : s + w.length ≤ k) :
    OneHoleModeOrder s (U w) C := by
  induction s generalizing w with
  | zero => exact cap w (by omega)
  | succ s ih =>
    rw [OneHoleModeOrder]
    refine ⟨cap w (by omega),fun i => U (i::w),weak w (by omega),fun i => ih _ ?_⟩
    rw [List.length_cons]
    omega

private theorem drift_order (d s : ℕ) (hs : s ≤ d+2) (κ t : ℝ)
    (J : List (Fin (2*d+3)) → Space (2*d+3) → H)
    (jet : IsHilbertSobolevJet (s+1) J)
    (rad : ∃ b : ℝ → H, J [] =ᵐ[volume] fun x => b ‖x‖)
    {T R : ℝ} (ht : |t| ≤ T) (cost : ∀ a, a.length ≤ s+1 → ‖jetColumn (J a)‖ ≤ R) :
    let A := fun a x => t • J a x
    let M := (oneHole_drift_factor_bound (2*d+3) s κ).choose
    OneHoleModeOrder s (physicalDriftSource κ A J []) (T*R + M*R + |κ^2/2| * R) := by
  intro A M
  have hR : 0 ≤ R := (norm_nonneg _).trans (cost [] (by simp))
  have sub : IsHilbertSobolevJet s J :=
    ⟨fun a h => jet.memLp a (by omega),fun a h => jet.weak a (by omega)⟩
  have mass (a : List (Fin (2*d+3))) (h : a.length ≤ s+1) :
      (∫ x, ‖J a x‖^2) ≤ R^2 := by
    rw [← column_norm_sq (jet.memLp a h)]
    exact pow_le_pow_left₀ (norm_nonneg _) (cost a h) 2
  obtain ⟨b,hb⟩ := rad
  have weak (a : List (Fin (2*d+3))) (ha : a.length < s) :
      HasHilbertWeakGradientN (physicalDriftSource κ A J a)
        (fun i => physicalDriftSource κ A J (i::a)) := by
    by_cases short : 2*s < 2*d+3
    · exact physicalDriftSource_subcritical (κ := κ) (sub.smul t) jet (by omega) short a ha
    · have h : s = d+2 := by omega
      subst s
      exact physicalDriftSource_critical d (κ := κ) (sub.smul t) jet hb a ha
  have cap (a : List (Fin (2*d+3))) (ha : a.length ≤ s) :
      ‖physicalDriftSource κ A J a‖ ≤ T*R + M*R + |κ^2/2| * R := by
    have ca : ‖jetColumn (J a)‖ ≤ R := cost a (by omega)
    have sc : ‖jetColumn (A a)‖ ≤ T*R := by
      unfold A
      rw [scaled_jet t (sub.memLp a ha),norm_smul,Real.norm_eq_abs]
      exact mul_le_mul ht ca (norm_nonneg _) ((abs_nonneg _).trans ht)
    have bound : ‖physicalDriftSource κ A J a‖ ≤ ‖jetColumn (A a)‖ +
        physicalDriftFactor κ a*R + |κ^2/2| * ‖jetColumn (J a)‖ := by
      by_cases short : 2*s < 2*d+3
      · exact physicalDriftSource_subcritical_bound κ R hR A J jet mass short a ha
      · have h : s = d+2 := by omega
        subst s
        exact physicalDriftSource_critical_bound d κ R hR A J jet mass hb a ha
    exact bound.trans (add_le_add (add_le_add sc
      (mul_le_mul_of_nonneg_right ((oneHole_drift_factor_bound (2*d+3) s κ).choose_spec.2 a ha) hR))
      (mul_le_mul_of_nonneg_left ca (abs_nonneg _)))
  exact word_order (physicalDriftSource κ A J) weak cap s [] (by simp)

def oneHoleLiftSourceCost (n s : ℕ) (κ T D B C : ℝ) : ℝ :=
  let R := oneHoleRegularMass B
  let M := (oneHole_drift_factor_bound n s κ).choose
  (2^s*(D*C) + 2^s*(D*(T*R + M*R + |κ^2/2| * R))) + oneHoleChartOrderCost n s D R

/-- The signed increment uses the same gate as the tested equation.
Every other source term is paid by the graph at that gate on a pad. -/
theorem oneHole_lift_order_source (d s : ℕ) (hs : s ≤ d+2)
    (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖) (K : H →L[ℝ] H)
    (w : energyGraph (2*d+3) I) (ψ φ : Cutoff (2*d+3))
    (flat : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (κ t : ℝ) (f : Column (2*d+3) H) {B T D C : ℝ}
    (rows : OneHoleEnergyRows s I K w ψ B) (ht : |t| ≤ T) (hφ : OneHoleLiftCap s φ D)
    (radial : ∃ b : ℝ → H,
      ⇑(cutColumn ψ (K.compLpL 2 volume (energyValue I w))) =ᵐ[volume] fun x => b ‖x‖)
    (inc : OneHoleModeOrder s (tagMaskedColumn φ K (f - t • energyValue I w)) (2^s*(D*C))) :
    OneHoleModeOrder s
      (K.compLpL 2 volume (cutColumn φ (originalDriftForcing I κ (⇑f) w) - chartError I φ w))
      (oneHoleLiftSourceCost (2*d+3) s κ T D B C) := by
  obtain ⟨v,ev,read,bd⟩ := rows
  let J := physicalEnergyJet I v
  let A := fun a x => t • J a x
  have jet : IsHilbertSobolevJet (s+1) J := physicalEnergyJet_sobolev I s v read
  have cost := graph_value_bound s I hI v bd
  have rad : ∃ b : ℝ → H, J [] =ᵐ[volume] fun x => b ‖x‖ := by
    change ∃ b : ℝ → H, ⇑(energyValue I (v [])) =ᵐ[volume] fun x => b ‖x‖
    rw [ev]
    exact radial
  have source := oneHole_lift_order_cut hφ (drift_order d s hs κ t J jet rad ht cost)
  have coe (u : Column (2*d+3) H) : jetColumn (⇑u) = u := by simp [jetColumn,Lp.memLp]
  have cut := oneHole_lift_order_chart I (v []) jet cost (coe _) (fun i => coe _) hφ
  have neg : OneHoleModeOrder s (-chartError I φ (v []))
      (oneHoleChartOrderCost (2*d+3) s D (oneHoleRegularMass B)) := by
    simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using oneHole_order_scale cut (-1)
  have root : physicalDriftSource κ A J [] =
      originalDriftForcing I κ (fun x => t • energyValue I (v []) x) (v []) :=
    source_nil I κ A v
  rw [oneHole_lift_localized_split (n := 2*d+3) (by omega) I K w (v []) ψ φ flat ev κ t f,
    ← root,sub_eq_add_neg]
  exact oneHole_order_plus (oneHole_order_plus inc source) neg

end ThermalCrystals.Ground.LiftRegularity
