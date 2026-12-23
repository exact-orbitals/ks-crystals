module

public import ThermalCrystals.Ground.ConormalFormRows
public import ThermalCrystals.Ground.AngularScalarJet

/-! # The differentiated spectator form in the weak conormal equation -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The first conormal derivative of the chart form exists in the same bounded
sesquilinear form space. Its norm vanishes at least linearly at the centre. -/
theorem ConormalGenerator.exists_form_jet {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (V : ConormalGenerator) (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) {U : Set Phys} (hU : IsOpen U)
    (hs : ∀ a b, ContDiffOn ℝ 1 (fun x => F x a b) U) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ U, ∀ a b, ‖fderiv ℝ (fun y => F y a b) x‖ ≤ C*‖a‖*‖b‖) :
    ∃ G : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ, ∀ x ∈ U,
      ‖G x‖ ≤ C*‖V.generatorMap‖*‖x‖ ∧ ∀ a b, G x a b = fderiv ℝ (fun y => F y a b) x (V.generatorMap x) := by
  classical
  have exist (x : Phys) (hx : x ∈ U) := exists_angular_scalar_jet F x 1 (fun _ => V.generatorMap x)
    (fun a b => (hs a b x hx).contDiffAt (hU.mem_nhds hx)) hC (fun a b => by simpa using hb x hx a b)
  choose A bd ev using exist
  refine ⟨fun x => if h : x ∈ U then A x h else 0,?_⟩
  intro x hx
  simp only [dite_eq_left hx]
  constructor
  · refine (bd x hx).trans ?_
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (V.generatorMap.le_opNorm x) hC
  · intro a b
    simpa using ev x hx a b

private theorem cutoff_row_smooth {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Phys} (ho : IsOpen U) {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hU : tsupport φ ⊆ U)
    (F : Phys → Q →L[ℝ] ℝ) (hs : ∀ q, ContDiffOn ℝ ∞ (fun x => F x q) U)
    (q : Q) : ContDiff ℝ ∞ (fun x => φ x*F x q) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hφ.contDiffAt.mul ((hs q x hx).contDiffAt (ho.mem_nhds hx))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun hh => hx (hU hh))] with y hy
    simp [hy]

/-- The scalar-row Leibniz formula across a chart. The preceding column and its conormal derivative
need only be locally integrable in Q. -/
theorem ConormalGenerator.WeakDerivativeOn.multiplier_row
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [TopologicalSpace.SeparableSpace Q] {V : ConormalGenerator} {U : Set Phys} (ho : IsOpen U)
    {u v : Phys → Q} (d : V.WeakDerivativeOn U u v)
    (hu : LocallyIntegrable u (volume : Measure Phys)) (hv : LocallyIntegrable v (volume : Measure Phys))
    (F G : Phys → Q →L[ℝ] ℝ) (hs : ∀ q, ContDiffOn ℝ ∞ (fun x => F x q) U)
    (hG : ∀ x ∈ U, ∀ q, G x q = fderiv ℝ (fun y => F y q) x (V.generatorMap x))
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ U)
    {C D : ℝ} (cap : ∀ x ∈ tsupport φ, ‖F x‖ ≤ C ∧ ‖G x‖ ≤ D) :
    (∫ x : Phys, V.adjointTest φ x*F x (u x) + φ x*G x (u x)) = -(∫ x : Phys, φ x*F x (v x)) := by
  let A := fun x => φ x • F x
  let B := fun x => V.adjointTest φ x • F x + φ x • G x
  obtain ⟨P,hP⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hd := V.adjointTest_smooth hφ
  have hdc : HasCompactSupport (V.adjointTest φ) := hc.of_isClosed_subset (isClosed_tsupport _) (V.adjointTest_support φ)
  obtain ⟨R,hR⟩ := hdc.exists_bound_of_continuous hd.continuous
  have sup (q : Q) : tsupport (fun x => A x q) ⊆ tsupport φ :=
    tsupport_mul_subset_left
  refine d.row_test hu hv A B hc hU (cutoff_row_smooth ho hφ hU F hs) sup ?_ (P*C) (R*C+P*D) ?_ ?_
  · intro q x
    by_cases hx : x ∈ tsupport φ
    · have hq := ((hs q x (hU hx)).contDiffAt (ho.mem_nhds (hU hx))).differentiableAt (by simp)
      change V.adjointTest φ x * F x q + φ x* G x q = V.adjointTest (fun y => φ y* F y q) x
      simp only [ConormalGenerator.adjointTest,V.testDerivative_eq,hG x (hU hx) q,
        fderiv_fun_mul (hφ.differentiable (by simp) x) hq,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
      ring
    · have hp := image_eq_zero_of_notMem_tsupport hx
      have ha := image_eq_zero_of_notMem_tsupport (fun e => hx (V.adjointTest_support φ e))
      have hz := image_eq_zero_of_notMem_tsupport (f := V.adjointTest (fun x => A x q))
        (x := x) (fun e => hx (sup q (V.adjointTest_support _ e)))
      simp [B,ha,hp,hz]
  · intro x
    by_cases hx : x ∈ tsupport φ
    · simpa [A,hx,norm_smul] using mul_le_mul (hP x) (cap x hx).1 (norm_nonneg _) ((norm_nonneg _).trans (hP x))
    · simp [A,hx,image_eq_zero_of_notMem_tsupport hx]
  · intro x
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx]
      apply (norm_add_le _ _).trans
      simp only [norm_smul]
      exact add_le_add (mul_le_mul (hR x) (cap x hx).1 (norm_nonneg _) ((norm_nonneg _).trans (hR x)))
        (mul_le_mul (hP x) (cap x hx).2 (norm_nonneg _) ((norm_nonneg _).trans (hP x)))
    · have ha := image_eq_zero_of_notMem_tsupport (fun e => hx (V.adjointTest_support φ e))
      simp [B,hx,image_eq_zero_of_notMem_tsupport hx,ha]

end ThermalCrystals.Ground.ColumnRegularity
