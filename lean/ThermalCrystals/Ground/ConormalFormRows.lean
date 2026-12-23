module

public import ThermalCrystals.Ground.ConormalFormTransport
public import ThermalCrystals.Ground.ConormalCoulombSource

/-! # Extending real conormal distribution tests to form-valued multiplier rows -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

section Real
variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
variable (b : HilbertBasis ι ℝ Q)
/-- Finite real orthonormal projection in the form fibre. -/
private def rowProj (s : Finset ι) (w : Q) : Q := ∑ j ∈ s, ⟪b j,w⟫_ℝ • b j

omit [CompleteSpace Q] in
private theorem norm_rowProj (s : Finset ι) (w : Q) : ‖rowProj b s w‖ ≤ ‖w‖ := by
  have he := b.orthonormal.inner_sum (fun j => ⟪b j,w⟫_ℝ) (fun j => ⟪b j,w⟫_ℝ) s
  have h := b.orthonormal.sum_inner_products_le (s := s) (x := w)
  rw [real_inner_self_eq_norm_sq] at he
  simp only [RCLike.conj_to_real,←sq] at he
  simp only [Real.norm_eq_abs,sq_abs] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact he.trans_le h

omit [CompleteSpace Q] in
private theorem row_integral_series [Countable ι] (u : Phys → Q)
    (hu : LocallyIntegrable u (volume : Measure Phys))
    (A : Phys → Q →L[ℝ] ℝ) (hm : ∀ q, AEStronglyMeasurable (fun x => A x q) (volume : Measure Phys))
    {K : Set Phys} (hK : IsCompact K) (C : ℝ)
    (hb : ∀ x, ‖A x‖ ≤ K.indicator (fun _ => C) x) :
    HasSum (fun j => ∫ x : Phys, ⟪b j,u x⟫_ℝ * A x (b j)) (∫ x : Phys, A x (u x)) := by
  classical
  let f := fun (j : ι) (x : Phys) => ⟪b j,u x⟫_ℝ * A x (b j)
  let B := K.indicator (fun x : Phys => C*‖u x‖)
  have hi : Integrable B (volume : Measure Phys) := (integrable_indicator_iff hK.measurableSet).2
    ((hu.integrableOn_isCompact hK).norm.const_mul _)
  have hsum (s : Finset ι) (x : Phys) : ∑ j ∈ s, f j x = A x (rowProj b s (u x)) := by
    simp [f,rowProj,map_sum,map_smul,smul_eq_mul]
  have bound (s : Finset ι) (x : Phys) : ‖∑ j ∈ s, f j x‖ ≤ B x := by
    rw [hsum]
    apply ((A x).le_opNorm _).trans
    apply (mul_le_mul (hb x) (norm_rowProj b s _) (norm_nonneg _) ((norm_nonneg _).trans (hb x))).trans_eq
    by_cases hx : x ∈ K <;> simp [B,hx]
  have hmj (j : ι) : AEStronglyMeasurable (f j) (volume : Measure Phys) :=
    (((innerSL ℝ (b j)).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul (hm _))
  have hij (j : ι) : Integrable (f j) (volume : Measure Phys) :=
    hi.mono' (hmj j) (.of_forall fun x => by simpa using bound {j} x)
  have t := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter (Finset ι))) B
    (F := fun s x => ∑ j ∈ s, f j x) (f := fun x => A x (u x))
    (.of_forall fun s => s.aestronglyMeasurable_fun_sum fun j _ => hmj j)
    (.of_forall fun s => .of_forall (bound s)) hi (.of_forall fun x => ?_)
  · change Tendsto (fun s : Finset ι => ∑ j ∈ s, ∫ x, f j x) atTop _
    simpa only [integral_finsetSum _ (fun j _ => hij j)] using t
  · simp_rw [hsum]
    apply (A x).continuous.continuousAt.tendsto.comp
    change HasSum (fun j => ⟪b j,u x⟫_ℝ • b j) (u x)
    simpa only [HilbertBasis.repr_apply_apply] using (b.hasSum_repr (u x))

end Real

/-- A compact, uniformly bounded real-dual row is an admissible distributional test
if each fixed spectator evaluation is a smooth scalar chart test. Its adjoint conormal
derivative is likewise estimated only in the fixed form norm. -/
theorem ConormalGenerator.WeakDerivativeOn.row_test {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
    {V : ConormalGenerator} {U : Set Phys} {u v : Phys → Q}
    (d : V.WeakDerivativeOn U u v) (hu : LocallyIntegrable u (volume : Measure Phys))
    (hv : LocallyIntegrable v (volume : Measure Phys))
    (A B : Phys → Q →L[ℝ] ℝ) {K : Set Phys} (hK : IsCompact K) (hU : K ⊆ U)
    (hs : ∀ w, ContDiff ℝ ∞ (fun x => A x w)) (supp : ∀ w, tsupport (fun x => A x w) ⊆ K)
    (der : ∀ w x, B x w = V.adjointTest (fun y => A y w) x)
    (C D : ℝ) (hC : ∀ x, ‖A x‖ ≤ K.indicator (fun _ => C) x)
    (hD : ∀ x, ‖B x‖ ≤ K.indicator (fun _ => D) x) :
    (∫ x : Phys, B x (u x)) = -(∫ x : Phys, A x (v x)) := by
  let := InnerProductSpace.rclikeToReal ℂ Q
  obtain ⟨ι,b,_⟩ := _root_.exists_hilbertBasis ℝ Q
  have : Countable ι := by
    apply Pairwise.countable_of_isOpen_disjoint (s := fun j : ι => Metric.ball (b j) (1/2))
      _ (fun _ => Metric.isOpen_ball) (fun j => ⟨b j,Metric.mem_ball_self (by norm_num)⟩)
    intro i j hne
    apply Set.disjoint_left.2
    intro z hi hj
    have di : dist (b i) z < 1/2 := (dist_comm _ _).trans_lt hi
    have dj : dist z (b j) < 1/2 := hj
    have d0 := (dist_triangle (b i) z (b j)).trans_lt (add_lt_add di dj)
    rw [dist_eq_norm] at d0
    have he := norm_sub_sq_real (b i) (b j)
    rw [b.orthonormal.1 i,b.orthonormal.1 j,b.orthonormal.2 hne] at he
    nlinarith [norm_nonneg (b i-b j)]
  have hbs (w : Q) : ContDiff ℝ ∞ (fun x => B x w) := by
    simp_rw [der]
    exact V.adjointTest_smooth (hs w)
  have hA := row_integral_series b v hv A (fun w => (hs w).continuous.aestronglyMeasurable) hK C hC
  have hB := row_integral_series b u hu B (fun w => (hbs w).continuous.aestronglyMeasurable) hK D hD
  apply hB.unique
  apply hA.neg.congr_fun
  intro j
  let φ := fun x => A x (b j)
  let ψ := fun x => B x (b j)
  have hj : ψ = V.adjointTest φ := funext (der (b j))
  have sc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport _) (supp _)
  have dc : HasCompactSupport ψ := hj ▸ sc.of_isClosed_subset (isClosed_tsupport _) (V.adjointTest_support φ)
  have e := d φ (hs _) sc ((supp _).trans hU)
  change (∫ x : Phys, V.adjointTest φ x • u x) = -∫ x : Phys, φ x • v x at e
  rw [←hj] at e
  let L := innerSL ℝ (b j)
  have q := congrArg L e
  change L (∫ x : Phys, ψ x • u x) = L (-∫ x : Phys, φ x • v x) at q
  rw [map_neg,←L.integral_comp_comm (hu.integrable_smul_left_of_hasCompactSupport (hbs _).continuous dc),
    ←L.integral_comp_comm (hv.integrable_smul_left_of_hasCompactSupport (hs _).continuous sc)] at q
  simpa only [L,φ,ψ,map_smul,smul_eq_mul,innerSL_apply_apply,mul_comm] using q

/-- The weak successor already identified in the ambient Hilbert fibre has the
identical distributional derivative in the form domain, once its two representatives
are locally integrable there. No bounded inverse to the inclusion is used. -/
theorem ConormalGenerator.weakDerivative_of_inclusion {Q K : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : ConormalGenerator} {U : Set Phys} {u v : Phys → Q} (E : Q →L[ℂ] K)
    (inj : Function.Injective E) (hu : LocallyIntegrable u (volume : Measure Phys))
    (hv : LocallyIntegrable v (volume : Measure Phys))
    (d : V.WeakDerivativeOn U (fun x => E (u x)) (fun x => E (v x))) : V.WeakDerivativeOn U u v := by
  intro φ hφ hc hU
  change (∫ x : Phys, V.adjointTest φ x • u x) = -∫ x : Phys, φ x • v x
  have hdc : HasCompactSupport (V.adjointTest φ) := hc.of_isClosed_subset (isClosed_tsupport _) (V.adjointTest_support φ)
  apply inj
  rw [map_neg,←E.integral_comp_comm (hu.integrable_smul_left_of_hasCompactSupport (V.adjointTest_smooth hφ).continuous hdc),
    ←E.integral_comp_comm (hv.integrable_smul_left_of_hasCompactSupport hφ.continuous hc)]
  simpa only [ContinuousLinearMap.map_smul_of_tower,ConormalGenerator.adjointTest] using d φ hφ hc hU

end ThermalCrystals.Ground.ColumnRegularity
