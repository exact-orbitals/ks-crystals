import ThermalCrystals.Ground.OneHoleJetLiftRegularTest

/-! # Third weak derivatives for the regular fourth test

Only the Hessians of the first rows need a common bound. Uniqueness
of weak derivatives transfers that bound to the supplied Hessian
representatives in the tested quotient.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_add gradient_smul gradient_sum from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private source_sub from ThermalCrystals.Ground.OneHoleJetLiftWeakColumns

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def OneHoleThirdSource (f : Column n H) (B : ℝ) : Prop :=
  ∃ g : Fin n → Column n H, HasHilbertWeakGradientN f (fun i => g i) ∧
    ∀ i, OneHoleHessian (g i) B

variable {f u : Column n H} {A B : ℝ}

theorem oneHole_third_source_add (a : OneHoleThirdSource f A) (b : OneHoleThirdSource u B) :
    OneHoleThirdSource (f+u) (A+B) := by
  obtain ⟨g,w,h⟩ := a
  obtain ⟨v,d,k⟩ := b
  exact ⟨fun i => g i + v i,gradient_add w d,fun i => oneHole_hessian_add (h i) (k i)⟩

theorem oneHole_third_source_sub (a : OneHoleThirdSource f A) (b : OneHoleThirdSource u B) :
    OneHoleThirdSource (f-u) (A+B) := by
  obtain ⟨g,w,h⟩ := a
  obtain ⟨v,d,k⟩ := b
  exact ⟨fun i => g i - v i,source_sub f u g v w d,fun i => oneHole_hessian_sub (h i) (k i)⟩

theorem oneHole_third_source_smul (a : OneHoleThirdSource f A) {t : ℝ} (ht : |t| ≤ B) :
    OneHoleThirdSource (t • f) (B*A) := by
  obtain ⟨g,w,h⟩ := a
  exact ⟨fun i => t • g i,gradient_smul t w,fun i => oneHole_hessian_smul (h i) ht⟩

theorem oneHole_third_source_sum (v : Fin n → Column n H) (h : ∀ i, OneHoleThirdSource (v i) B) :
    OneHoleThirdSource (∑ i, v i) ((n:ℝ)*B) := by
  unfold OneHoleThirdSource at h
  choose g w p using h
  exact ⟨fun i => ∑ j, g j i,gradient_sum Finset.univ v g (fun j _ => w j),
    fun i => oneHole_hessian_sum (fun j => g j i) (fun j => p j i)⟩

/-- A cutoff of an ordinary three-jet. Each third row has eight
Leibniz summands. -/
theorem oneHole_third_cut (φ : Cutoff n) {D : ℝ}
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (v : List (Fin n) → Column n H)
    (weak : ∀ a, a.length < 3 → HasHilbertWeakGradientN (v a) (fun i => v (i::a)))
    (bd : ∀ a, a.length ≤ 3 → ‖v a‖ ≤ B) :
    OneHoleThirdSource (cutColumn φ (v [])) (8*D*B) := by
  refine ⟨_,cutColumn_gradient φ (v []) (fun i => v [i]) (weak [] (by simp)),?_⟩
  intro i
  rw [show 8*D*B = 4*D*B + 4*D*B by ring]
  exact oneHole_hessian_add
    (oneHole_hessian_cut _ (dcap i) (v []) (fun j => v [j]) (fun j k => v [k,j])
      (weak [] (by simp)) (fun j => weak [j] (by simp)) (bd [] (by simp))
      (fun j => bd [j] (by simp)) (fun j k => bd [k,j] (by simp)))
    (oneHole_hessian_cut φ cap (v [i]) (fun j => v [j,i]) (fun j k => v [k,j,i])
      (weak [i] (by simp)) (fun j => weak [j,i] (by simp)) (bd [i] (by simp))
      (fun j => bd [j,i] (by simp)) (fun j k => bd [k,j,i] (by simp)))

/-- An ordinary third-derivative bound implies the required one-sided
estimate on every actual third graph. -/
theorem oneHole_regular_test_of_third (I : F →L[ℝ] H) (V : Column n H)
    (reg : OneHoleThirdSource f B) :
    OneHoleRegularTest I V f ((Real.sqrt 2 * B)^2) := by
  intro v _ _ p hp a b i k
  obtain ⟨g,w,h⟩ := reg
  obtain ⟨d,s,t⟩ := hp
  obtain ⟨q,r,x,y,cap⟩ := h a
  have da : d a = g a := tendsto_nhds_unique (difference_tendsto _ _ s a)
    (difference_tendsto _ _ w a)
  have dt := t a
  rw [da] at dt
  have qb : p a b = q b := tendsto_nhds_unique (difference_tendsto _ _ dt b)
    (difference_tendsto _ _ x b)
  rw [qb]
  exact oneHole_pair_cap_of_norm I (v [i,b,a]) (q b) i k
    (.of_forall fun h => (difference_norm_le (q b) (r b) (y b) k h).trans (cap b k))

end ThermalCrystals.Ground.LiftRegularity
