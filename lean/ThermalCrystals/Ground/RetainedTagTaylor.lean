module

public import ThermalCrystals.Ground.RetainedFormIncrement
public import ThermalCrystals.Ground.TaylorRemainder
public import ThermalCrystals.Ground.BoundedMultiplierVector

/-! # Taylor polynomials of the tag potentials on the test vectors

On a test vector of the chart the potential of a tag is its Taylor polynomial at the centre, up to a
bounded multiple of the next power of the distance. The coefficients of the polynomial map test
vectors to test vectors. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

/-- The Taylor polynomial of degree `N` of the potential of the tag `e`, applied to the test `τ`.
The derivative of order `j + 1` acts by adding its index to the list of `τ`. There is no term of
order zero, because the potential vanishes at the centre. -/
def taylorTest (n : ℕ) (τ : TestIndex) (e : Bool) (N : ℕ) (x : Phys) :
    U.Column (P.index n) :=
  ∑ j ∈ Finset.range N, ∑ ι : Fin (j+1) → Fin 3,
    (((Nat.factorial (j+1) : ℝ)⁻¹ * ∏ i, x (ι i) : ℝ) : ℂ) •
      (P.space n).evaluation (P.test n ((e,⟨j+1,ι⟩) :: τ.1,τ.2))

theorem taylorTest_ae (n : ℕ) (τ : TestIndex) (e : Bool) (N : ℕ) (hN : N ≤ U.q+4)
    (x : Phys) :
    P.taylorTest n τ e N x =ᵐ[twoTagColumnMeasure (U.cell (P.index n)) _] fun p =>
      ((taylorPolyAt (U.tagPotential (P.green n) e p) N 0 x : ℝ) : ℂ) *
        (P.space n).evaluation (P.test n τ) p := by
  let θ := (P.space n).evaluation (P.test n τ)
  let coeff (j : ℕ) (ι : Fin (j+1) → Fin 3) : ℝ :=
    (Nat.factorial (j+1) : ℝ)⁻¹ * ∏ i, x (ι i)
  let a (j : ℕ) (ι : Fin (j+1) → Fin 3) : TagDerivative := (e,⟨j+1,ι⟩)
  let v (j : ℕ) (ι : Fin (j+1) → Fin 3) :=
    (P.space n).evaluation (P.test n (a j ι :: τ.1,τ.2))
  let b (j : ℕ) (ι : Fin (j+1) → Fin 3) := (coeff j ι : ℂ) • v j ι
  let F (j : ℕ) (ι : Fin (j+1) → Fin 3) (p : TwoColumnIndex (U.spectatorCount (P.index n))) :=
    (coeff j ι : ℂ) * ((U.tagCoefficient (P.green n) (a j ι) p : ℂ) * θ p)
  have row (j : ℕ) (hj : j ∈ Finset.range N) :
      ⇑(∑ ι, b j ι) =ᵐ[twoTagColumnMeasure (U.cell (P.index n)) _] ∑ ι, F j ι := by
    refine (Lp.coeFn_finsetSum Finset.univ (b j)).trans (eventuallyEq_sum fun ι _ => ?_)
    have upper : j+1 ≤ U.q+4 := (Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans hN
    have hit := P.test_cons n (a j ι) τ.1 τ.2 (Nat.succ_pos j) upper
    filter_upwards [Lp.coeFn_smul (coeff j ι : ℂ) (v j ι),hit] with p hp h
    exact hp.trans (congrArg (fun z => (coeff j ι : ℂ) * z) h)
  refine (Lp.coeFn_finsetSum (Finset.range N) (fun j => ∑ ι, b j ι)).trans
    ((eventuallyEq_sum row).trans ?_)
  filter_upwards with p
  have zero : U.tagPotential (P.green n) e p 0 = 0 := twoHoleOneTagIncrement_zero _ _ _ _ _ _
  simp only [Finset.sum_apply,taylorPolyAt,Finset.sum_range_succ',iteratedFDeriv_zero_apply,
    zero,smul_zero,add_zero]
  rw [Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [multilinear_apply_diag_eq_sum,smul_eq_mul,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp only [F,coeff,a,tagCoefficient,θ,smul_eq_mul,Complex.ofReal_mul,mul_assoc]

/-- The potential of the tag `e` times a test vector differs from the Taylor polynomial of degree
`N` by at most a multiple of `‖x‖ ^ (N + 1)`: the test vector vanishes outside the set on which the
derivatives of the potential are bounded. -/
theorem taylorTest_bound (n : ℕ) (τ : TestIndex) (e : Bool) (N : ℕ) (hN : N ≤ U.q+4)
    (x : Phys) (hx : x ∈ ball (0 : Phys) P.r) (v : U.Column (P.index n))
    (hv : v =ᵐ[twoTagColumnMeasure (U.cell (P.index n)) _] fun p =>
      (U.tagPotential (P.green n) e p x : ℂ) * (P.space n).evaluation (P.test n τ) p) :
    ‖v - P.taylorTest n τ e N x‖ ≤
      P.C * ‖x‖ ^ (N+1) * ‖(P.space n).evaluation (P.test n τ)‖ := by
  let θ := (P.space n).evaluation (P.test n τ)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub v (P.taylorTest n τ e N x),hv,P.taylorTest_ae n τ e N hN x,
    P.test_mem_chartSet n τ] with p hp he ht good
  rw [hp,Pi.sub_apply,he,ht,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real]
  by_cases hn : θ p = 0
  · change _ * ‖θ p‖ ≤ _ * ‖θ p‖
    rw [hn,norm_zero,mul_zero,mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (0 : Phys) + t • x ∈ ball 0 P.r := by
    rw [zero_add,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hx)
  have smooth := P.potential_contDiff n p (good hn) e
  have order : N+1 ≤ U.q+5 := by omega
  have est := taylor_remainder_le (n := N) (a := 0) (y := x)
    (f := U.tagPotential (P.green n) e p)
    (fun t h => ((smooth.contDiffAt (isOpen_ball.mem_nhds (hseg t h))).of_le
      (by exact_mod_cast order)))
    (fun t h => P.potential_le n p (good hn) e (N+1) order _ (hseg t h))
  simpa only [zero_add] using est

/-- On the chart the second-tag potential times a test vector is a column, and `secondTagTerm` is
the inner product with it. -/
private theorem exists_secondTagVector (n : ℕ) (τ : TestIndex) {y : Phys}
    (hy : y ∈ ball (0 : Phys) P.r) : ∃ w : U.Column (P.index n),
      (w =ᵐ[twoTagColumnMeasure (U.cell (P.index n)) _] fun p =>
        (U.tagPotential (P.green n) true p y : ℂ) * (P.space n).evaluation (P.test n τ) p) ∧
      ∀ v, P.secondTagTerm n τ y v = inner ℂ w v := by
  let j := P.index n
  let S := U.cell j
  let θ := (P.space n).evaluation (P.test n τ)
  let W (p : TwoColumnIndex (U.spectatorCount j)) := U.tagPotential (P.green n) true p y
  have meas : Measurable W := ((U.seq.ensemble j).measurable_oneTagIncrement
    (Nat.sub_add_cancel (U.two j)).symm (P.green n) (reducePosition S c) (reducePosition S U.nucleus) y).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have bound : ∀ᵐ p ∂twoTagColumnMeasure S (U.spectatorCount j), θ p ≠ 0 → |W p| ≤ P.C := by
    filter_upwards [P.test_mem_chartSet n τ] with p hp hn
    have h := P.potential_le n p (hp hn) true 0 (Nat.zero_le _) y hy
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    exact h
  obtain ⟨w,hw⟩ := exists_multiplier_vector W meas θ bound
  refine ⟨w,hw,fun v => ?_⟩
  rw [secondTagTerm,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw] with p hp
  rw [hp]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal,W,θ]
  ring

private theorem secondTagTerm_remainder (n : ℕ) (τ : TestIndex) (y : Phys)
    (hy : y ∈ ball (0 : Phys) P.r) (v : U.Column (P.index n)) :
    ‖P.secondTagTerm n τ y v - inner ℂ (P.taylorTest n τ true 4 y) v‖ ≤
      P.C * ‖y‖ ^ 5 * ‖(P.space n).evaluation (P.test n τ)‖ * ‖v‖ := by
  obtain ⟨w,hw,pair⟩ := P.exists_secondTagVector n τ hy
  rw [pair,← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (P.taylorTest_bound n τ true 4 (by omega) y hy w hw) (norm_nonneg _))

/-- The second-tag term of a continuous family of columns is continuous on the chart, because the
potential has a bounded gradient on the good set. -/
theorem secondTagTerm_continuousOn (n : ℕ) (τ : TestIndex) {X : Type*} [TopologicalSpace X]
    {v : X → U.Column (P.index n)} (hv : Continuous v) {f : X → Phys} (hf : Continuous f)
    {s : Set X} (hs : MapsTo f s (ball 0 P.r)) :
    ContinuousOn (fun x => P.secondTagTerm n τ (f x) (v x)) s := by
  choose w hw pair using fun y : ball (0 : Phys) P.r => P.exists_secondTagVector n τ y.2
  let D := ‖(P.space n).evaluation (P.test n τ)‖
  have lip (y y' : ball (0 : Phys) P.r) : ‖w y - w y'‖ ≤ P.C * ‖(y : Phys) - y'‖ * D := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (w y) (w y'),hw y,hw y',P.test_mem_chartSet n τ] with p hp h h' good
    rw [hp,Pi.sub_apply,h,h',← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real]
    by_cases hn : (P.space n).evaluation (P.test n τ) p = 0
    · rw [hn,norm_zero,mul_zero,mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (convex_ball (0 : Phys) P.r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := U.tagPotential (P.green n) true p) (fun x hx => ?_) (fun x hx => ?_) y'.2 y.2
    · exact ((P.potential_contDiff n p (good hn) true).contDiffAt
        (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    · rw [← norm_iteratedFDeriv_one]
      exact P.potential_le n p (good hn) true 1 (by omega) x hx
  have cw : Continuous w := by
    refine LipschitzWith.continuous (K := ⟨P.C * D,mul_nonneg P.C_nonneg (norm_nonneg _)⟩)
      (LipschitzWith.of_dist_le_mul fun y y' => ?_)
    rw [dist_eq_norm,Subtype.dist_eq,dist_eq_norm]
    exact (lip y y').trans_eq (mul_right_comm _ _ _)
  rw [continuousOn_iff_continuous_domRestrict]
  have cf : Continuous fun x : s => (⟨f x,hs x.2⟩ : ball (0 : Phys) P.r) :=
    (hf.comp continuous_subtype_val).subtype_mk _
  exact ((cw.comp cf).inner (hv.comp continuous_subtype_val)).congr fun x => (pair ⟨f x,_⟩ _).symm

/-- The term of the second tag, applied to a mode, differs from its Taylor polynomial of degree four
by at most a multiple of `‖y‖ ^ 5`, uniformly in the cells. -/
theorem secondTagTerm_bound (d : ℕ) (hd : d ≤ U.q) (τ : TestIndex) :
    ∃ B : ℝ, ∀ n (a : Fin (2*d+1)) (z : MixedSobolev.PartialWaveSpace d × Phys), z.2 ∈ ball 0 P.r →
      let v := P.toModeChart.modeValue n d a z
      ‖P.secondTagTerm n τ z.2 v - inner ℂ (P.taylorTest n τ true 4 z.2) v‖ ≤
        B * ‖z.2‖ ^ 5 := by
  obtain ⟨D,bd⟩ := P.test_bound τ
  obtain ⟨A,hA,embed⟩ := mixed_pointValue (2*d+3) 3 (d+4) 2 (by omega) (by decide)
  refine ⟨P.C * D * Real.sqrt (A * P.C^2),?_⟩
  intro n a z hy v
  have J := P.jets n d (by omega) a
  have hv : ‖v‖ ≤ Real.sqrt (A * P.C^2) := by
    have sq := ((embed _ _ J.mode_jet).2.2 z.1 z.2).trans
      (mul_le_mul_of_nonneg_left J.mode_bound hA)
    exact Real.le_sqrt_of_sq_le sq
  have ev : ‖(P.space n).evaluation (P.test n τ)‖ ≤ D := calc
    _ ≤ ‖(P.space n).evaluation‖ * ‖P.test n τ‖ :=
      (P.space n).evaluation.le_opNorm _
    _ ≤ 1 * ‖P.test n τ‖ := mul_le_mul_of_nonneg_right (P.space n).contractive (norm_nonneg _)
    _ ≤ D := by rw [one_mul]; exact bd n
  have hD := (norm_nonneg _).trans ev
  have hC := P.C_nonneg
  refine (P.secondTagTerm_remainder n τ z.2 hy v).trans ?_
  calc
    _ ≤ P.C * ‖z.2‖ ^ 5 * D * Real.sqrt (A * P.C^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ev (by positivity)) hv (norm_nonneg _) (by positivity)
    _ = _ := by ring

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
