import ThermalCrystals.Ground.OneHoleJetLiftModeOrderFive
import ThermalCrystals.Ground.GenericAngularDirichlet
import ThermalCrystals.Ground.LiftWeakMatrixTests

/-! # Ordered Cartesian estimates after deleting the low harmonics

The shifted trace commutes with projection in the free Dirichlet
pairing. A Cartesian derivative itself need not commute with projection.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private raw_id rawGraphInner from ThermalCrystals.Ground.OneHoleJetLiftModeTrace
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
private local instance tailOrderRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

omit [TopologicalSpace.SeparableSpace H] in
private theorem real_column (u v : Column 3 H) :
    inner ℝ u v = (inner ℂ u v).re := by
  calc
    inner ℝ u v = ∫ x : Space 3, inner ℝ (u x) (v x) := L2.inner_def (𝕜 := ℝ) u v
    _ = ∫ x : Space 3, (inner ℂ (u x) (v x)).re :=
      integral_congr_ae (.of_forall fun x => real_inner_eq_re_inner ℂ (u x) (v x))
    _ = (inner ℂ u v).re := by
      rw [L2.inner_def]
      exact integral_re (L2.integrable_inner (𝕜 := ℂ) u v)

omit [TopologicalSpace.SeparableSpace H] in
private theorem tail_pair (k : ℕ) (u v : Column 3 H) :
    inner ℝ (angularTail k u) v = inner ℝ u (angularTail k v) := by
  rw [real_column,real_column,inner_angularTail_left]

-- Expand before specializing the real inner product to L² of a complex fibre.
private theorem tail_trace_pair {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (u v : K) (p : Fin 3 → Fin 3 → K) (r : Fin 3 → ℝ)
    (ibp : ∀ i, inner ℝ (p i i) v = -r i) :
    inner ℝ (u - (1/2:ℝ) • ∑ i, p i i) v =
      inner ℝ u v + (1/2:ℝ) * ∑ i, r i := by
  rw [inner_sub_left,real_inner_smul_left,sum_inner]
  simp only [ibp,Finset.sum_neg_distrib,mul_neg,sub_neg_eq_add]

private theorem tail_gain (k s : ℕ) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (p : Fin 3 → Fin 3 → Column 3 H) (wu : HasHilbertWeakGradientN u (fun j => g j))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) {B : ℝ}
    (src : OneHoleModeOrder s (angularTail k (oneHoleShiftedTrace u p)) B) :
    OneHoleModeOrder (s+2) (angularTail k u) (4*B) := by
  let I := ContinuousLinearMap.id ℝ H
  obtain ⟨du,wd,_⟩ := angularTail_H1_contraction k u g (hasHilbertWeakGradientN_three_iff.mp wu)
  let w := energyOf I (angularTail k u) du (by
    rw [show I.compLpL 2 volume (angularTail k u) = angularTail k u from raw_id _]
    exact hasHilbertWeakGradientN_three_iff.mpr wd)
  have root (z : energyGraph 3 I) : energyValue I z = energyTransverse I z :=
    raw_id (energyTransverse I z)
  have ev : energyValue I w = angularTail k u := root w
  have read (i) : energyGradient I i w = du i := gradient_rowsOf (angularTail k u) du i
  let G := angularTail k (oneHoleShiftedTrace u p)
  letI : Inner ℝ (energyGraph 3 I) := rawGraphInner 3 I
  have law (z : energyGraph 3 I) : inner ℝ w z = inner ℝ G (energyValue I z) := by
    let v := energyValue I z
    let h := fun i => energyGradient I i z
    have wv := hasHilbertWeakGradientN_three_iff.mp (energyValue_gradient I z)
    obtain ⟨dv,wp,_⟩ := angularTail_H1_contraction k v h wv
    have kin : (∑ i, inner ℝ (du i) (h i)) = ∑ i, inner ℝ (g i) (dv i) := by
      simpa only [real_column,Complex.re_sum] using congrArg Complex.re
        (angularTail_dirichlet k u v g h du dv (hasHilbertWeakGradientN_three_iff.mp wu) wv wd wp)
    have ibp (i) : inner ℝ (p i i) (angularTail k v) = -inner ℝ (g i) (dv i) :=
      weak_rows_pair (g i) _ (p i) dv (grad i) (hasHilbertWeakGradientN_three_iff.mpr wp) i
    refine (energy_inner I w z).trans ?_
    rw [← root w,ev,← root z]
    simp only [read]
    change inner ℝ (angularTail k u) v + (1/2:ℝ) * ∑ i, inner ℝ (du i) (h i) =
      inner ℝ (angularTail k (oneHoleShiftedTrace u p)) v
    rw [kin,tail_pair,tail_pair]
    -- The weak rows integrate the real pairing on the fibre.
    let native : InnerProductSpace ℝ (Column 3 H) := L2.innerProductSpace
    exact (@tail_trace_pair (Column 3 H) _ native u (angularTail k v) p
      (fun i => inner ℝ (g i) (dv i)) ibp).symm
  rw [← ev]
  exact oneHole_mode_resolvent_order I (fun _ _ e => e) (fun _ => le_rfl) s w G law src

def oneHoleTailOrderCost : ℕ → ℝ → ℝ
  | 0, B => B
  | 1, B => 3*B
  | s+2, B => 4*oneHoleTailOrderCost s (oneHoleTraceCost B)

/-- The constants are independent of the fibre, angular threshold and
physical weights. The proof uses H¹ contraction only at odd order. -/
theorem oneHole_local_tail_order (k s : ℕ) (u : Column 3 H) {B : ℝ}
    (h : OneHoleModeOrder s u B) :
    OneHoleModeOrder s (angularTail k u) (oneHoleTailOrderCost s B) := by
  induction s using Nat.strongRecOn generalizing u B with
  | ind s ih =>
    match s with
    | 0 => exact (norm_angularTail_le k u).trans h
    | 1 =>
      obtain ⟨mass,g,w,bd⟩ := (show ‖u‖ ≤ B ∧ ∃ g : Fin 3 → Column 3 H,
        HasHilbertWeakGradientN u (fun i => g i) ∧ ∀ i, ‖g i‖ ≤ B from h)
      have pos := (norm_nonneg _).trans mass
      obtain ⟨v,hv,cost⟩ := angularTail_H1_contraction k u g (hasHilbertWeakGradientN_three_iff.mp w)
      change OneHoleModeOrder (0+1) (angularTail k u) (3*B)
      rw [OneHoleModeOrder]
      refine ⟨(norm_angularTail_le k _).trans (by linarith),v,
        hasHilbertWeakGradientN_three_iff.mpr hv,?_⟩
      intro i
      change ‖v i‖ ≤ 3*B
      apply le_of_sq_le_sq _ (by positivity)
      refine (Finset.single_le_sum (f := fun j => ‖v j‖^2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)).trans (cost.trans ?_)
      have est := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (bd j) 2)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at est
      nlinarith [sq_nonneg B]
    | r+2 =>
      obtain ⟨g,p,w,grad,paid⟩ := oneHole_order_trace r u h
      exact tail_gain k r u g p w grad (ih r (by omega) _ paid)

end ThermalCrystals.Ground.LiftRegularity
