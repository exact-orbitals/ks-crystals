import ThermalCrystals.Ground.OneHoleJetLiftFifthPair
import ThermalCrystals.Ground.OneHoleJetLiftRegularSource

/-! # The signed fourth increment test on the original row

The signed product and regular source have separately bounded third
differences. The fourth estimate only tests their sum. This permits
cancellation with the gauged drift in the same mode.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private diff_add from ThermalCrystals.Ground.OneHoleJetLiftPairBound

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Only a single ordered word is tested. The regular Hessian is put
on the right with its actual sign. -/
def OneHoleFifthSignedTest (I : F →L[ℝ] H) (v : energyGraph n I) (p r : Column n H)
    (c i k : Fin n) (X : ℝ) : Prop :=
  ∃ᶠ h : ℝ in 𝓝[≠] 0,
    let e := EuclideanSpace.single k (1:ℝ)
    let θ := energyDifference I e h v
    let probe := difference e (-h) (energyGradient I i θ)
    ∃ᶠ t : ℝ in 𝓝[≠] 0,
      inner ℝ (difference (EuclideanSpace.single c 1) t p) probe ≤
        (1/2:ℝ)*‖θ‖^2 + X - inner ℝ (difference (EuclideanSpace.single c 1) t r) probe

theorem oneHole_fifth_signed_test_iff (I : F →L[ℝ] H) (v : energyGraph n I) (p r : Column n H)
    (c i k : Fin n) (X : ℝ) :
    OneHoleFifthSignedTest I v p r c i k X ↔ OneHoleFifthPairCap I v (p+r) c i k (1/2) X := by
  simp only [OneHoleFifthSignedTest,OneHoleFifthPairCap,diff_add,inner_add_left,le_sub_iff_add_le]

/-- The rows and Hessians are supplied before selecting the word and
the signed test. No cost in the conclusion depends on either step. -/
def OneHoleFifthReady (I : F →L[ℝ] H) (V S R : Column n H) (B C Y A T : ℝ) : Prop :=
  ∃ (v : List (Fin n) → energyGraph n I) (p r : Fin n → Fin n → Column n H),
    energyValue I (v []) = V ∧
    (∀ a, a.length < 4 → ∀ i, energyValue I (v (i::a)) = energyGradient I i (v a)) ∧
    (∀ a, a.length ≤ 4 → ‖v a‖ ≤ B) ∧ OneHoleHessianRows S p ∧ OneHoleHessianRows R r ∧
    (∀ a b c t, ‖difference (EuclideanSpace.single c 1) t (p a b)‖ ≤ A) ∧
    (∀ a b c t, ‖difference (EuclideanSpace.single c 1) t (r a b)‖ ≤ T) ∧
    ∀ a b i c k X, OneHoleFifthSignedTest I (v [c,i,b,a]) (p a b) (r a b) c i k X →
      ∃ z : energyGraph n I, energyValue I z = energyGradient I k (v [c,i,b,a]) ∧
        ‖z‖ ≤ oneHoleFourthCost C Y X

theorem oneHole_fifth_ready (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) {C : ℝ} (hC : 0 ≤ C) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, D (A (A f))) (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ U)
    {B Y T P N : ℝ} (target : OneHoleEnergyRows 4 I K w φ B)
    (err : OneHoleEnergyRows 4 I J w φ Y)
    (S R : Column n H)
    (split : K.compLpL 2 volume (cutColumn φ G - chartError I φ w) = S + R)
    (inc : OneHoleHessian S P) (reg : OneHoleThirdSource R T)
    (signed : ∀ p, OneHoleHessianRows S p → ∀ a b c t,
      ‖difference (EuclideanSpace.single c 1) t (p a b)‖ ≤ N) :
    OneHoleFifthReady I (tagMaskedColumn φ K (energyValue I w)) S R B C Y N T := by
  obtain ⟨v,ev,read,cap⟩ := target
  obtain ⟨u,eu,loss,hy⟩ := err
  obtain ⟨gs,p,ws,ds,_⟩ := inc
  obtain ⟨gr,wr,rows⟩ := reg
  unfold OneHoleHessian at rows
  choose r j₃ dr dj cost using rows
  have hp : OneHoleHessianRows S p := ⟨gs,ws,ds⟩
  have hr : OneHoleHessianRows R r := ⟨gr,wr,dr⟩
  have hs := signed p hp
  have ht (a b c : Fin n) (t : ℝ) :
      ‖difference (EuclideanSpace.single c 1) t (r a b)‖ ≤ T :=
    (difference_norm_le (r a b) (j₃ a b) (dj a b) c t).trans (cost a b c)
  refine ⟨v,p,r,ev,read,cap,hp,hr,hs,ht,?_⟩
  intro a b i c k X test
  have same : v [] = transverseMask I A K compat (cutEnergy I φ w) := by
    apply energyValue_injective I inj
    rw [transverseMask_value,cutEnergy_value,cutColumn_compLp,ev]
  have val : energyValue I (u []) = J.compLpL 2 volume (energyValue I (cutEnergy I φ w)) := by
    rw [cutEnergy_value,cutColumn_compLp,eu]
  have start : OneHoleIMSPair I C 5 (v []) (S+R) (energyValue I (u [])) := by
    rw [same,val,← split]
    intro i h e
    have step := oneHole_ims_pair_of_law I A K J compat hC sym ims 4
      (energyDifference I e h (cutEnergy I φ w))
      (difference e h (cutColumn φ G - chartError I φ w))
      (oneHole_lift_difference_law I A K compat D range w G U base φ inside e h)
    rw [transverseMask_difference,energyDifference_value,difference_fiber,difference_fiber] at step
    exact step
  have weak (a : List (Fin n)) (ha : a.length < 4) :
      HasHilbertWeakGradientN (energyValue I (u a)) (fun i => energyValue I (u (i::a))) := by
    simp only [loss a ha]
    exact energyValue_gradient I _
  have first (a : Fin n) : OneHoleIMSPair I C 4 (v [a]) (gs a + gr a) (energyValue I (u [a])) :=
    oneHole_ims_pair_derivative I inj (m := 4) _ _ _ (fun j => v [j])
      (fun j => gs j + gr j) (fun j => energyValue I (u [j]))
      (read [] (by simp)) (gradient_add ws wr) (weak [] (by simp)) start a
  have second (a b : Fin n) :
      OneHoleIMSPair I C 3 (v [b,a]) (p a b + r a b) (energyValue I (u [b,a])) :=
    oneHole_ims_pair_derivative I inj (m := 3) _ _ _ (fun j => v [j,a])
      (fun j => p a j + r a j) (fun j => energyValue I (u [j,a]))
      (read [a] (by simp)) (gradient_add (ds a) (dr a)) (weak [a] (by simp)) (first a) b

  have step (t : ℝ) : ‖difference (EuclideanSpace.single c 1) t (p a b + r a b)‖ ≤ N + T := by
    rw [diff_add]
    exact (norm_add_le _ _).trans (add_le_add (hs a b c t) (ht a b c t))
  exact oneHole_fifth_of_pair I inj hC (v [b,a]) (u [b,a]) (p a b + r a b)
    (fun j => v [j,b,a]) (fun j => u [j,b,a]) i c k (fun j => v [j,i,b,a])
    (read [b,a] (by simp)) (loss [b,a] (by simp)) (read [i,b,a] (by simp))
    (second a b) step (u [i,c,b,a]) (loss [c,b,a] (by simp) i) (hy [i,c,b,a] (by simp))
    ((oneHole_fifth_signed_test_iff I _ _ _ _ _ _ _).mp test)

end ThermalCrystals.Ground.LiftRegularity
