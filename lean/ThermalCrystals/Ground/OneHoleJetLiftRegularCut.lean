import ThermalCrystals.Ground.OneHoleJetLiftRegularShift

/-! # Cutoff commutator at the fourth test

The Laplacian of a fixed cutoff needs three further derivatives.
All cutoff constants are chosen before the physical cell. The
column itself needs only the available third graph.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open private cut_budget_three from ThermalCrystals.Ground.OneHoleJetLiftThree
namespace LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure OneHoleRegularCut (φ : Cutoff n) (D : ℝ) : Prop where
  cap : OneHoleCutBudget φ D
  first : ∀ i, OneHoleCutBudget (cutDeriv i φ) D
  second : ∀ i j, OneHoleCutBudget (cutDeriv j (cutDeriv i φ)) D
  third : ∀ i j k, OneHoleCutBudget (cutDeriv k (cutDeriv j (cutDeriv i φ))) D

private theorem raise_cut {φ : Cutoff n} {A D : ℝ} (h : OneHoleCutBudget φ A) (le : A ≤ D) :
    OneHoleCutBudget φ D :=
  ⟨fun x => (h.1 x).trans le,fun i x => (h.2.1 i x).trans le,
    fun i j x => (h.2.2 i j x).trans le⟩

theorem oneHole_regular_cut_mono {φ : Cutoff n} {A D : ℝ} (h : OneHoleRegularCut φ A)
    (le : A ≤ D) : OneHoleRegularCut φ D :=
  ⟨raise_cut h.cap le,fun i => raise_cut (h.first i) le,
    fun i j => raise_cut (h.second i j) le,fun i j k => raise_cut (h.third i j k) le⟩

private theorem short_cut (φ : Cutoff n) :
    ∃ D : ℝ, OneHoleCutBudget φ D ∧ ∀ i, OneHoleCutBudget (cutDeriv i φ) D := by
  obtain ⟨D,a,b,c,d⟩ := cut_budget_three φ
  exact ⟨D,⟨a,b,c⟩,fun i => ⟨b i,c i,d i⟩⟩

theorem oneHole_regular_cut_exists (φ : Cutoff n) : ∃ D : ℝ, OneHoleRegularCut φ D := by
  obtain ⟨A,h,h₁⟩ := short_cut φ
  choose b q r using (fun p : Fin n × Fin n => short_cut (cutDeriv p.2 (cutDeriv p.1 φ)))
  obtain ⟨U,hu⟩ := (Set.finite_range b).bddAbove
  have bd (i j : Fin n) : b (i,j) ≤ max A U := (hu ⟨(i,j),rfl⟩).trans (le_max_right _ _)
  exact ⟨max A U,raise_cut h (le_max_left _ _),fun i => raise_cut (h₁ i) (le_max_left _ _),
    fun i j => raise_cut (q (i,j)) (bd i j),fun i j k => raise_cut (r (i,j) k) (bd i j)⟩

def oneHoleChartThreeCost (n : ℕ) (D B : ℝ) : ℝ :=
  let Y := 8*D*oneHoleRegularMass B
  (n:ℝ)*(Y + (1/2)*Y)

/-- The mixed cutoff-gradient products and the scalar Laplacian
products are charged on exactly the same padded column. -/
theorem oneHole_regular_chart (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖)
    (v : List (Fin n) → energyGraph n I)
    (read : ∀ a, a.length < 3 → ∀ i, energyValue I (v (i::a)) = energyGradient I i (v a))
    {B D : ℝ} (bd : ∀ a, a.length ≤ 3 → ‖v a‖ ≤ B)
    (φ : Cutoff n) (hφ : OneHoleRegularCut φ D) :
    OneHoleThirdSource (chartError I φ (v [])) (oneHoleChartThreeCost n D B) := by
  obtain ⟨_,val,gr,weak,cost⟩ := oneHole_third_graph_columns I hI v read bd
  let P := fun a => jetColumn (physicalEnergyJet I v a)
  let Y := 8*D*oneHoleRegularMass B
  have lower (i : Fin n) :
      OneHoleThirdSource (cutColumn (cutDeriv i (cutDeriv i φ)) (energyValue I (v []))) Y := by
    rw [← val]
    exact oneHole_third_cut _ (hφ.second i i) (hφ.third i i) P
      (fun a ha => weak a (by omega)) (fun a ha => cost a (by omega))
  have top (i : Fin n) :
      OneHoleThirdSource (cutColumn (cutDeriv i φ) (energyGradient I i (v []))) Y := by
    rw [← gr i]
    exact oneHole_third_cut _ (hφ.first i) (hφ.second i) (fun a => P (a ++ [i]))
      (fun a ha => weak (a ++ [i]) (by simp only [List.length_append,List.length_singleton]; omega))
      (fun a ha => cost (a ++ [i]) (by simp only [List.length_append,List.length_singleton]; omega))
  unfold chartError oneHoleChartThreeCost
  exact oneHole_third_source_sum _ fun i =>
    oneHole_third_source_add (top i) (oneHole_third_source_smul (lower i)
      (by norm_num : |(1/2:ℝ)| ≤ 1/2))

end LiftRegularity
end ThermalCrystals.Ground
