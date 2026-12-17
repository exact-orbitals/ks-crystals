import ThermalCrystals.Ground.OneHoleJetLiftPairBound
import ThermalCrystals.Ground.LiftSecondTagForm

/-! # The fourth graph from a single signed contraction per ordered word -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Hessian is specified by weak rows, so no pointwise choice of
a derivative is required at the origin. -/
def OneHoleHessianRows (s : Column n H) (p : Fin n → Fin n → Column n H) : Prop :=
  ∃ g : Fin n → Column n H, HasHilbertWeakGradientN s (fun i => g i) ∧
    ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)

/-- S is the cut signed increment, R the remaining shift, drift and
cutoff commutator. This tests only the third graphs of the given mode.
The test may also be supplied by oneHole_pair_cap_split. -/
def OneHoleFourthTest (I : F →L[ℝ] H) (V S R : Column n H) (M : ℝ) : Prop :=
  ∀ v : List (Fin n) → energyGraph n I, energyValue I (v []) = V →
    (∀ a, a.length < 3 → ∀ i, energyValue I (v (i::a)) = energyGradient I i (v a)) →
    ∀ p r : Fin n → Fin n → Column n H,
      OneHoleHessianRows S p → OneHoleHessianRows R r →
        ∀ a b i k, OneHolePairCap I (v [i,b,a]) (p a b + r a b) i k (1/2) M

/-- Recover all fourth rows for a localized, supported weak law. -/
theorem oneHole_fourth_from_test (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) {C : ℝ} (hC : 0 ≤ C) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, D (A (A f))) (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ U)
    {B Y T P M : ℝ} (target : OneHoleEnergyRows 3 I K w φ B)
    (err : OneHoleEnergyRows 3 I J w φ Y)
    (S R : Column n H)
    (split : K.compLpL 2 volume (cutColumn φ G - chartError I φ w) = S + R)
    (inc : OneHoleHessian S P) (reg : OneHoleHessian R T)
    (src : OneHoleFourthTest I (tagMaskedColumn φ K (energyValue I w)) S R M) :
    OneHoleEnergyRows 4 I K w φ (max B (oneHoleFourthCost C Y M)) := by
  obtain ⟨v,ev,read,cap⟩ := target
  obtain ⟨u,eu,loss,hy⟩ := err
  obtain ⟨gs,p,ws,ds,_⟩ := inc
  obtain ⟨gr,r,wr,dr,_⟩ := reg
  have test := src v ev read p r ⟨gs,ws,ds⟩ ⟨gr,wr,dr⟩
  have same : v [] = transverseMask I A K compat (cutEnergy I φ w) := by
    apply energyValue_injective I inj
    rw [transverseMask_value,cutEnergy_value,cutColumn_compLp,ev]
  have val : energyValue I (u []) = J.compLpL 2 volume (energyValue I (cutEnergy I φ w)) := by
    rw [cutEnergy_value,cutColumn_compLp,eu]
  have start : OneHoleIMSPair I C 4 (v []) (S+R) (energyValue I (u [])) := by
    rw [same,val,← split]
    intro i h e
    have step := oneHole_ims_pair_of_law I A K J compat hC sym ims 3
      (energyDifference I e h (cutEnergy I φ w))
      (difference e h (cutColumn φ G - chartError I φ w))
      (oneHole_lift_difference_law I A K compat D range w G U base φ inside e h)
    rw [transverseMask_difference,energyDifference_value,difference_fiber,difference_fiber] at step
    exact step
  have weak (a : List (Fin n)) (ha : a.length < 3) :
      HasHilbertWeakGradientN (energyValue I (u a)) (fun i => energyValue I (u (i::a))) := by
    simp only [loss a ha]
    exact energyValue_gradient I _
  have first (a : Fin n) : OneHoleIMSPair I C 3 (v [a]) (gs a + gr a) (energyValue I (u [a])) :=
    oneHole_ims_pair_derivative I inj (m := 3) _ _ _ (fun j => v [j])
      (fun j => gs j + gr j) (fun j => energyValue I (u [j]))
      (read [] (by simp)) (gradient_add ws wr) (weak [] (by simp)) start a
  have second (a b : Fin n) :
      OneHoleIMSPair I C 2 (v [b,a]) (p a b + r a b) (energyValue I (u [b,a])) :=
    oneHole_ims_pair_derivative I inj (m := 2) _ _ _ (fun j => v [j,a])
      (fun j => p a j + r a j) (fun j => energyValue I (u [j,a]))
      (read [a] (by simp)) (gradient_add (ds a) (dr a)) (weak [a] (by simp)) (first a) b
  have last (a b i k : Fin n) := oneHole_fourth_of_pair I inj hC (v [b,a]) (u [b,a])
    (p a b + r a b) (fun j => v [j,b,a]) (fun j => u [j,b,a])
    (read [b,a] (by simp)) (loss [b,a] (by simp)) (second a b)
    i k (hy [i,b,a] (by simp)) (test a b i k)
  choose z dz hz using last
  let family : List (Fin n) → energyGraph n I
    | k::i::b::a::_ => z a b i k
    | l => v l
  have small (l : List (Fin n)) (hl : l.length ≤ 3) : family l = v l := by
    cases l with
    | nil => rfl
    | cons t l =>
      cases l with
      | nil => rfl
      | cons t₁ l =>
        cases l with
        | nil => rfl
        | cons t₂ l =>
          cases l with
          | nil => rfl
          | cons t₃ l =>
            simp only [List.length_cons] at hl
            omega
  refine ⟨family,ev,?_,?_⟩
  · intro l hl k
    rw [small l (by omega)]
    by_cases short : l.length < 3
    · rw [small (k::l) (by simp only [List.length_cons]; omega)]
      exact read l short k
    cases l with
    | nil => simp at short
    | cons i l =>
      cases l with
      | nil => simp at short
      | cons b l =>
        cases l with
        | nil => simp at short
        | cons a l =>
          have nil : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
          subst l
          exact dz a b i k
  · intro l hl
    by_cases short : l.length ≤ 3
    · rw [small l short]
      exact (cap l short).trans (le_max_left _ _)
    cases l with
    | nil => simp at short
    | cons k l =>
      cases l with
      | nil => simp at short
      | cons i l =>
        cases l with
        | nil => simp at short
        | cons b l =>
          cases l with
          | nil => simp at short
          | cons a l => exact (hz a b i k).trans (le_max_right _ _)

end ThermalCrystals.Ground.LiftRegularity
