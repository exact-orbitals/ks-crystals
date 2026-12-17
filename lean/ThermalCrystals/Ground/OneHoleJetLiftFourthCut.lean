import ThermalCrystals.Ground.OneHoleJetLiftRegularCut

/-! # Fourth derivatives of the localized source for the fifth graph

Differentiate the cut once and use the third-order estimate on both
summands. In the Laplacian commutator this uses six derivatives of the
fixed smooth cutoff. Their common bound is independent of the cell.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_add gradient_smul gradient_sum from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private source_sub from ThermalCrystals.Ground.OneHoleJetLiftWeakColumns

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def OneHoleFourthSource (f : Column n H) (B : ℝ) : Prop :=
  ∃ g : Fin n → Column n H, HasHilbertWeakGradientN f (fun i => g i) ∧
    ∀ i, OneHoleThirdSource (g i) B

variable {f u : Column n H} {A B : ℝ}

theorem oneHole_fourth_source_add (a : OneHoleFourthSource f A) (b : OneHoleFourthSource u B) :
    OneHoleFourthSource (f+u) (A+B) := by
  obtain ⟨g,w,h⟩ := a
  obtain ⟨v,d,k⟩ := b
  exact ⟨fun i => g i + v i,gradient_add w d,fun i => oneHole_third_source_add (h i) (k i)⟩

theorem oneHole_fourth_source_sub (a : OneHoleFourthSource f A) (b : OneHoleFourthSource u B) :
    OneHoleFourthSource (f-u) (A+B) := by
  obtain ⟨g,w,h⟩ := a
  obtain ⟨v,d,k⟩ := b
  exact ⟨fun i => g i - v i,source_sub f u g v w d,fun i => oneHole_third_source_sub (h i) (k i)⟩

theorem oneHole_fourth_source_smul (a : OneHoleFourthSource f A) {t : ℝ} (ht : |t| ≤ B) :
    OneHoleFourthSource (t • f) (B*A) := by
  obtain ⟨g,w,h⟩ := a
  exact ⟨fun i => t • g i,gradient_smul t w,fun i => oneHole_third_source_smul (h i) ht⟩

theorem oneHole_fourth_source_sum (v : Fin n → Column n H) (h : ∀ i, OneHoleFourthSource (v i) B) :
    OneHoleFourthSource (∑ i, v i) ((n:ℝ)*B) := by
  unfold OneHoleFourthSource at h
  choose g w p using h
  exact ⟨fun i => ∑ j, g j i,gradient_sum Finset.univ v g (fun j _ => w j),
    fun i => oneHole_third_source_sum (fun j => g j i) (fun j => p j i)⟩

theorem oneHole_fourth_cut (φ : Cutoff n) {D : ℝ}
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (ddcap : ∀ i j, OneHoleCutBudget (cutDeriv j (cutDeriv i φ)) D)
    (v : List (Fin n) → Column n H)
    (weak : ∀ a, a.length < 4 → HasHilbertWeakGradientN (v a) (fun i => v (i::a)))
    (bd : ∀ a, a.length ≤ 4 → ‖v a‖ ≤ B) :
    OneHoleFourthSource (cutColumn φ (v [])) (16*D*B) := by
  refine ⟨_,cutColumn_gradient φ (v []) (fun i => v [i]) (weak [] (by simp)),?_⟩
  intro i
  rw [show 16*D*B = 8*D*B + 8*D*B by ring]
  exact oneHole_third_source_add
    (oneHole_third_cut _ (dcap i) (ddcap i) v (fun a ha => weak a (by omega))
      (fun a ha => bd a (by omega)))
    (oneHole_third_cut φ cap dcap (fun a => v (a++[i]))
      (fun a ha => weak (a++[i]) (by simp only [List.length_append,List.length_singleton]; omega))
      (fun a ha => bd (a++[i]) (by simp only [List.length_append,List.length_singleton]; omega)))

/-- A uniform choice through order six for a single prescribed cutoff. -/
theorem oneHole_six_cut_exists (φ : Cutoff n) :
    ∃ D : ℝ, OneHoleRegularCut φ D ∧ ∀ i, OneHoleRegularCut (cutDeriv i φ) D := by
  obtain ⟨A,h⟩ := oneHole_regular_cut_exists φ
  choose b cap using fun i => oneHole_regular_cut_exists (cutDeriv i φ)
  obtain ⟨U,hu⟩ := (Set.finite_range b).bddAbove
  exact ⟨max A U,oneHole_regular_cut_mono h (le_max_left _ _),
    fun i => oneHole_regular_cut_mono (cap i) ((hu ⟨i,rfl⟩).trans (le_max_right _ _))⟩

def oneHoleChartFourCost (n : ℕ) (D B : ℝ) : ℝ :=
  let Y := 16*D*B
  (n:ℝ)*(Y + (1/2)*Y)

/-- The input bounds stop at order five for the value, order six
for the cutoff. This works for any padded row. -/
theorem oneHole_fourth_chart {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (I : F →L[ℝ] H) (w : energyGraph n I)
    (P : List (Fin n) → Column n H) (val : P [] = energyValue I w)
    (gr : ∀ i, P [i] = energyGradient I i w)
    (weak : ∀ a, a.length < 5 → HasHilbertWeakGradientN (P a) (fun i => P (i::a)))
    (cost : ∀ a, a.length ≤ 5 → ‖P a‖ ≤ B)
    (φ : Cutoff n) {D : ℝ} (cap : ∀ i, OneHoleRegularCut (cutDeriv i φ) D) :
    OneHoleFourthSource (chartError I φ w) (oneHoleChartFourCost n D B) := by
  let Y := 16*D*B
  have lower (i : Fin n) :
      OneHoleFourthSource (cutColumn (cutDeriv i (cutDeriv i φ)) (energyValue I w)) Y := by
    rw [← val]
    exact oneHole_fourth_cut _ ((cap i).first i) ((cap i).second i) ((cap i).third i) P
      (fun a ha => weak a (by omega)) (fun a ha => cost a (by omega))
  have top (i : Fin n) :
      OneHoleFourthSource (cutColumn (cutDeriv i φ) (energyGradient I i w)) Y := by
    rw [← gr i]
    exact oneHole_fourth_cut _ (cap i).cap (cap i).first (cap i).second (fun a => P (a++[i]))
      (fun a ha => weak (a++[i]) (by simp only [List.length_append,List.length_singleton]; omega))
      (fun a ha => cost (a++[i]) (by simp only [List.length_append,List.length_singleton]; omega))
  unfold chartError oneHoleChartFourCost
  exact oneHole_fourth_source_sum _ fun i =>
    oneHole_fourth_source_add (top i) (oneHole_fourth_source_smul (lower i)
      (by norm_num : |(1/2:ℝ)| ≤ 1/2))

end ThermalCrystals.Ground.LiftRegularity
