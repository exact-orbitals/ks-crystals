import ThermalCrystals.Ground.OneHoleJetLiftThird

/-! # L² Hessian bookkeeping for one fixed spatial cutoff -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_add gradient_smul gradient_sum from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private source_sub from ThermalCrystals.Ground.OneHoleJetLiftWeakColumns

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The product rule pays each of its four terms against the same bound. -/
def OneHoleCutBudget (φ : Cutoff n) (D : ℝ) : Prop :=
  (∀ x, |φ x| ≤ D) ∧ (∀ i x, |cutDeriv i φ x| ≤ D) ∧
    ∀ i j x, |cutDeriv j (cutDeriv i φ) x| ≤ D

theorem oneHole_hessian_add {f u : Column n H} {A B : ℝ}
    (a : OneHoleHessian f A) (b : OneHoleHessian u B) :
    OneHoleHessian (f+u) (A+B) := by
  obtain ⟨g,p,h,hp,c⟩ := a
  obtain ⟨v,q,k,hq,d⟩ := b
  exact ⟨fun i => g i + v i,fun i j => p i j + q i j,gradient_add h k,
    fun i => gradient_add (hp i) (hq i),fun i j =>
      (norm_add_le _ _).trans (add_le_add (c i j) (d i j))⟩

theorem oneHole_hessian_sub {f u : Column n H} {A B : ℝ}
    (a : OneHoleHessian f A) (b : OneHoleHessian u B) :
    OneHoleHessian (f-u) (A+B) := by
  obtain ⟨g,p,h,hp,c⟩ := a
  obtain ⟨v,q,k,hq,d⟩ := b
  exact ⟨fun i => g i - v i,fun i j => p i j - q i j,source_sub f u g v h k,
    fun i => source_sub _ _ (p i) (q i) (hp i) (hq i),fun i j =>
      (norm_sub_le _ _).trans (add_le_add (c i j) (d i j))⟩

theorem oneHole_hessian_smul {f : Column n H} {A t T : ℝ}
    (a : OneHoleHessian f A) (ht : |t| ≤ T) :
    OneHoleHessian (t • f) (T*A) := by
  obtain ⟨g,p,h,hp,c⟩ := a
  refine ⟨fun i => t • g i,fun i j => t • p i j,gradient_smul t h,
    fun i => gradient_smul t (hp i),?_⟩
  intro i j
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul ht (c i j) (norm_nonneg _) ((abs_nonneg _).trans ht)

theorem oneHole_hessian_sum (f : Fin n → Column n H) {A : ℝ} (h : ∀ i, OneHoleHessian (f i) A) :
    OneHoleHessian (∑ i, f i) ((n : ℝ)*A) := by
  unfold OneHoleHessian at h
  choose g p a b c using h
  refine ⟨fun i => ∑ j, g j i,fun i k => ∑ j, p j i k,
    gradient_sum Finset.univ f g (fun j _ => a j),?_,?_⟩
  · intro i
    exact gradient_sum Finset.univ (fun j => g j i) (fun j => p j i) (fun j _ => b j i)
  · intro i k
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => c j i k)

theorem oneHole_cut_le (φ : Cutoff n) (u : Column n H) {D B : ℝ}
    (sup : ∀ x, |φ x| ≤ D) (cost : ‖u‖ ≤ B) : ‖cutColumn φ u‖ ≤ D*B := by
  have d : 0 ≤ D := (abs_nonneg _).trans (sup 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost d)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cutColumn_ae φ u] with x hx
  rw [hx,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (sup x) (norm_nonneg _)

/-- A bounded H² column multiplied by the actual spatial cutoff. -/
theorem oneHole_hessian_cut (φ : Cutoff n) {D : ℝ} (cap : OneHoleCutBudget φ D)
    (f : Column n H) (g : Fin n → Column n H) (p : Fin n → Fin n → Column n H)
    (weak : HasHilbertWeakGradientN f (fun i => g i))
    (nextRow : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    {B : ℝ} (zero : ‖f‖ ≤ B) (first : ∀ i, ‖g i‖ ≤ B) (second : ∀ i j, ‖p i j‖ ≤ B) :
    OneHoleHessian (cutColumn φ f) (4*D*B) := by
  obtain ⟨val,der,diag⟩ := cap
  let dp := fun i j => (cutColumn (cutDeriv j (cutDeriv i φ)) f + cutColumn (cutDeriv i φ) (g j)) +
      (cutColumn (cutDeriv j φ) (g i) + cutColumn φ (p i j))
  refine ⟨_,dp,cutColumn_gradient φ f g weak,?_,?_⟩
  · intro i
    exact gradient_add (cutColumn_gradient (cutDeriv i φ) f g weak)
      (cutColumn_gradient φ (g i) (p i) (nextRow i))
  · intro i j
    dsimp only [dp]
    rw [show 4*D*B = (D*B+D*B)+(D*B+D*B) by ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (oneHole_cut_le _ _ (diag i j) zero) (oneHole_cut_le _ _ (der i) (first j))))
      ((norm_add_le _ _).trans (add_le_add (oneHole_cut_le _ _ (der j) (first i)) (oneHole_cut_le _ _ val (second i j)))))

end ThermalCrystals.Ground.LiftRegularity
