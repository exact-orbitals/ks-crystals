module

public import ThermalCrystals.Ground.CoulombCuspJetBound
public import ThermalCrystals.Ground.CoulombCuspC1Limit
public import ThermalCrystals.Ground.SobolevTraceTaylor
public import ThermalCrystals.EuclideanCalculus

/-!
# Half-Hölder bounds and limits of weak Coulomb equations

* `HalfHolderOn R M f`: `f` is bounded by `M` on `ball 0 R` and ½-Hölder there with constant `M`.
  Sums, products, inner products and constant multiples of such functions, and bounded Lipschitz
  functions on the ball, have this property with other constants.
* `hilbertRep_halfHolder`: a function on `ℝ³` with two square-integrable weak derivatives has
  a representative with this property.
* `coulombCusp_weak_limit`: if `-½Δtₙ - (ζ/|x|)tₙ = qₙ` weakly on the ball, the sources `qₙ` are
  uniformly ½-Hölder and the `tₙ` converge pointwise, then the limit solves the same equation with
  a ½-Hölder source.
-/

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace ThermalCrystals.Ground

/-- `f` is bounded by `M` on `ball 0 R` and `½`-Hölder there with constant `M`. -/
def HalfHolderOn {E : Type*} [SeminormedAddCommGroup E] (R M : ℝ) (f : Phys → E) : Prop :=
  (∀ x ∈ ball (0 : Phys) R, ‖f x‖ ≤ M) ∧
    ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R, ‖f x - f y‖ ≤ M * Real.sqrt ‖x - y‖

namespace HalfHolderOn

variable {E : Type*} [SeminormedAddCommGroup E] {R M M' : ℝ}

theorem mono {f : Phys → E} (h : HalfHolderOn R M f) (hM : M ≤ M') : HalfHolderOn R M' f :=
  ⟨fun x hx => (h.1 x hx).trans hM, fun x hx y hy =>
    (h.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _))⟩

theorem add {f g : Phys → E} (hf : HalfHolderOn R M f) (hg : HalfHolderOn R M' g) :
    HalfHolderOn R (M + M') (fun x => f x + g x) := by
  refine ⟨fun x hx => (norm_add_le _ _).trans (add_le_add (hf.1 x hx) (hg.1 x hx)),
    fun x hx y hy => ?_⟩
  calc ‖f x + g x - (f y + g y)‖ = ‖(f x - f y) + (g x - g y)‖ := by congr 1; abel
    _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
    _ ≤ M * Real.sqrt ‖x - y‖ + M' * Real.sqrt ‖x - y‖ := add_le_add (hf.2 x hx y hy) (hg.2 x hx y hy)
    _ = (M + M') * Real.sqrt ‖x - y‖ := by ring

theorem neg {f : Phys → E} (hf : HalfHolderOn R M f) : HalfHolderOn R M (fun x => -f x) :=
  ⟨fun x hx => by rw [norm_neg]; exact hf.1 x hx, fun x hx y hy => by
    rw [show -f x - -f y = -(f x - f y) by abel, norm_neg]; exact hf.2 x hx y hy⟩

theorem sub {f g : Phys → E} (hf : HalfHolderOn R M f) (hg : HalfHolderOn R M' g) :
    HalfHolderOn R (M + M') (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem zero (hM : 0 ≤ M) : HalfHolderOn R M (fun _ => (0 : E)) :=
  ⟨fun _ _ => by simpa using hM, fun _ _ _ _ => by simpa using mul_nonneg hM (Real.sqrt_nonneg _)⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Phys → E} {M : ι → ℝ}
    (hf : ∀ i ∈ s, HalfHolderOn R (M i) (f i)) :
    HalfHolderOn R (∑ i ∈ s, M i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero le_rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Products of complex functions. -/
theorem mul {f g : Phys → ℂ} (hf : HalfHolderOn R M f) (hg : HalfHolderOn R M' g)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') : HalfHolderOn R (2 * M * M') (fun x => f x * g x) := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [norm_mul]
    calc ‖f x‖ * ‖g x‖ ≤ M * M' := mul_le_mul (hf.1 x hx) (hg.1 x hx) (norm_nonneg _) hM
      _ ≤ 2 * M * M' := by nlinarith [mul_nonneg hM hM']
  · have e : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
    rw [e]
    have hs := Real.sqrt_nonneg ‖x - y‖
    calc ‖f x * (g x - g y) + (f x - f y) * g y‖
        ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ M * (M' * Real.sqrt ‖x - y‖) + M * Real.sqrt ‖x - y‖ * M' :=
          add_le_add (mul_le_mul (hf.1 x hx) (hg.2 x hx y hy) (norm_nonneg _) hM)
            (mul_le_mul (hf.2 x hx y hy) (hg.1 y hy) (norm_nonneg _) (by positivity))
      _ = 2 * M * M' * Real.sqrt ‖x - y‖ := by ring

/-- Inner products of vector functions. -/
theorem inner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {f g : Phys → K}
    (hf : HalfHolderOn R M f) (hg : HalfHolderOn R M' g) (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    HalfHolderOn R (2 * M * M') (fun x => ⟪f x, g x⟫_ℂ) := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · calc ‖⟪f x, g x⟫_ℂ‖ ≤ ‖f x‖ * ‖g x‖ := norm_inner_le_norm _ _
      _ ≤ M * M' := mul_le_mul (hf.1 x hx) (hg.1 x hx) (norm_nonneg _) hM
      _ ≤ 2 * M * M' := by nlinarith [mul_nonneg hM hM']
  · have e : ⟪f x, g x⟫_ℂ - ⟪f y, g y⟫_ℂ = ⟪f x, g x - g y⟫_ℂ + ⟪f x - f y, g y⟫_ℂ := by
      rw [inner_sub_right, inner_sub_left]; ring
    rw [e]
    calc ‖⟪f x, g x - g y⟫_ℂ + ⟪f x - f y, g y⟫_ℂ‖
        ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ M * (M' * Real.sqrt ‖x - y‖) + M * Real.sqrt ‖x - y‖ * M' :=
          add_le_add (mul_le_mul (hf.1 x hx) (hg.2 x hx y hy) (norm_nonneg _) hM)
            (mul_le_mul (hf.2 x hx y hy) (hg.1 y hy) (norm_nonneg _) (by positivity))
      _ = 2 * M * M' * Real.sqrt ‖x - y‖ := by ring

theorem const_mul {f : Phys → ℂ} (hf : HalfHolderOn R M f) (c : ℂ) :
    HalfHolderOn R (‖c‖ * M) (fun x => c * f x) := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf.1 x hx) (norm_nonneg _)
  · rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.2 x hx y hy) (norm_nonneg _)

/-- A bounded Lipschitz function on the ball. -/
theorem of_lipschitz {f : Phys → E} {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ x ∈ ball (0 : Phys) R, ‖f x‖ ≤ A)
    (hl : ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R, ‖f x - f y‖ ≤ A * ‖x - y‖) :
    HalfHolderOn R (A * (1 + Real.sqrt (2 * R))) f := by
  have h1 : A ≤ A * (1 + Real.sqrt (2 * R)) := by
    have := Real.sqrt_nonneg (2 * R)
    nlinarith
  refine ⟨fun x hx => (hb x hx).trans h1, fun x hx y hy => ?_⟩
  have hxy : ‖x - y‖ ≤ 2 * R := by
    have := norm_sub_le x y
    rw [mem_ball_zero_iff] at hx hy
    linarith
  have hs : ‖x - y‖ ≤ Real.sqrt ‖x - y‖ * Real.sqrt (2 * R) := by
    calc ‖x - y‖ = Real.sqrt ‖x - y‖ * Real.sqrt ‖x - y‖ :=
          (Real.mul_self_sqrt (norm_nonneg _)).symm
      _ ≤ Real.sqrt ‖x - y‖ * Real.sqrt (2 * R) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _)
  calc ‖f x - f y‖ ≤ A * ‖x - y‖ := hl x hx y hy
    _ ≤ A * (Real.sqrt ‖x - y‖ * Real.sqrt (2 * R)) := mul_le_mul_of_nonneg_left hs hA
    _ ≤ A * (1 + Real.sqrt (2 * R)) * Real.sqrt ‖x - y‖ := by
        have := Real.sqrt_nonneg ‖x - y‖
        nlinarith [mul_nonneg hA this]

theorem continuousOn {f : Phys → E} (h : HalfHolderOn R M f) : ContinuousOn f (ball 0 R) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hM : 0 < |M| + 1 := by positivity
  refine ⟨(ε / (|M| + 1)) ^ 2, by positivity, fun y hy hxy => ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  have h2 : Real.sqrt ‖y - x‖ < ε / (|M| + 1) := by
    rw [show ε / (|M| + 1) = Real.sqrt ((ε / (|M| + 1)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt (norm_nonneg _) hxy
  calc ‖f y - f x‖ ≤ M * Real.sqrt ‖y - x‖ := h.2 y hy x hx
    _ ≤ (|M| + 1) * Real.sqrt ‖y - x‖ :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
          (Real.sqrt_nonneg _)
    _ < (|M| + 1) * (ε / (|M| + 1)) := mul_lt_mul_of_pos_left h2 hM
    _ = ε := by field_simp

end HalfHolderOn

/-- `|e^a − e^b| ≤ e^{max a b} |a − b|`. -/
theorem abs_exp_sub_exp_le_max (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, max_comm, abs_sub_comm a b]
    exact this b a (not_le.1 hab).le
  rw [max_eq_left hab, abs_of_nonneg (sub_nonneg.2 hab),
    abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab))]
  have h := Real.add_one_le_exp (b - a)
  have e : Real.exp b = Real.exp a * Real.exp (b - a) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have := Real.exp_pos a
  nlinarith

/-- The function `y ↦ e^{c|y|}` on a ball. -/
theorem halfHolderOn_gauge (c : ℝ) {R : ℝ} :
    HalfHolderOn R ((Real.exp (|c| * R) * (1 + |c|)) * (1 + Real.sqrt (2 * R)))
      (fun y : Phys => ((Real.exp (c * ‖y‖) : ℝ) : ℂ)) := by
  have hE : ∀ y ∈ ball (0 : Phys) R, c * ‖y‖ ≤ |c| * R := fun y hy => by
    have := mem_ball_zero_iff.1 hy
    calc c * ‖y‖ ≤ |c| * ‖y‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |c| * R := mul_le_mul_of_nonneg_left this.le (abs_nonneg _)
  refine HalfHolderOn.of_lipschitz (by positivity) (fun y hy => ?_) (fun x hx y hy => ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (c * ‖y‖) ≤ Real.exp (|c| * R) := Real.exp_le_exp.2 (hE y hy)
    have h2 : Real.exp (|c| * R) ≤ Real.exp (|c| * R) * (1 + |c|) := by
      have := Real.exp_pos (|c| * R)
      nlinarith [abs_nonneg c]
    linarith
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_exp_sub_exp_le_max _ _).trans ?_
    have h1 : Real.exp (max (c * ‖x‖) (c * ‖y‖)) ≤ Real.exp (|c| * R) :=
      Real.exp_le_exp.2 (max_le (hE x hx) (hE y hy))
    have h2 : |c * ‖x‖ - c * ‖y‖| ≤ |c| * ‖x - y‖ := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (abs_nonneg _)
    have h3 : |c| * ‖x - y‖ ≤ (1 + |c|) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc Real.exp (max (c * ‖x‖) (c * ‖y‖)) * |c * ‖x‖ - c * ‖y‖|
        ≤ Real.exp (|c| * R) * ((1 + |c|) * ‖x - y‖) :=
          mul_le_mul h1 (h2.trans h3) (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (|c| * R) * (1 + |c|) * ‖x - y‖ := by ring

/-- The representative of a function on `ℝ³` with two square-integrable weak derivatives is
bounded and ½-Hölder, with a constant times the square root of the squared Sobolev norm. -/
theorem hilbertRep_halfHolder : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin 3) → Phys → H),
      IsHilbertSobolevJet 2 J →
        ∀ R : ℝ, HalfHolderOn R (C * Real.sqrt (hilbertJetNormSq J 2)) (hilbertRep (J [])) := by
  obtain ⟨C2, hC2, h2⟩ := jet_embedding.{0} 3 2 (by norm_num)
  obtain ⟨Ch, hCh, hh⟩ := jet_holder.{0} 3 2 (by norm_num)
  refine ⟨Real.sqrt (2 * C2) + Real.sqrt Ch, by positivity, fun H _ _ _ _ _ J hJ => ?_⟩
  set N := hilbertJetNormSq J 2
  have hN : 0 ≤ N := hilbertJetNormSq_nonneg J 2
  have hle : ∀ k, k ≤ 2 → hardyJetIntegral J k [] ≤ N := fun k hk =>
    hardyJetIntegral_le_hilbertJetNormSq J hk
  obtain ⟨-, -, hb⟩ := h2 H J hJ
  refine fun R => ⟨fun x _ => ?_, fun x _ y _ => ?_⟩
  · have hb1 := hb 1 one_pos x
    simp only [one_pow, one_mul, div_one] at hb1
    have hsq : ‖hilbertRep (J []) x‖ ^ 2 ≤ 2 * C2 * N := by
      calc _ ≤ C2 * (hardyJetIntegral J 0 [] + hardyJetIntegral J 2 []) := hb1
        _ ≤ C2 * (N + N) := by gcongr <;> exact hle _ (by norm_num)
        _ = 2 * C2 * N := by ring
    have : ‖hilbertRep (J []) x‖ ≤ Real.sqrt (2 * C2) * Real.sqrt N := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hsq
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have := Real.sqrt_nonneg Ch
    linarith
  · have hsq : ‖hilbertRep (J []) x - hilbertRep (J []) y‖ ^ 2 ≤ Ch * N * ‖x - y‖ := by
      calc _ ≤ Ch * ‖x - y‖ * hardyJetIntegral J 2 [] := hh H J hJ x y
        _ ≤ Ch * ‖x - y‖ * N := by gcongr; exact hle 2 le_rfl
        _ = Ch * N * ‖x - y‖ := by ring
    have : ‖hilbertRep (J []) x - hilbertRep (J []) y‖ ≤
        Real.sqrt Ch * Real.sqrt N * Real.sqrt ‖x - y‖ := by
      rw [← Real.sqrt_mul hCh, ← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hsq
    refine this.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have := Real.sqrt_nonneg (2 * C2)
    linarith

/-- The Laplacian of a function vanishes off its topological support. -/
theorem coulombCusp_laplacian_eq_zero_of_notMem_tsupport {φ : Phys → ℝ} {x : Phys}
    (hx : x ∉ tsupport φ) : Laplacian.laplacian φ x = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have h : iteratedFDeriv ℝ 2 φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_iteratedFDeriv_subset 2 h)
  simp [h]

/-- The integrand `(-½Δφ - (ζ/|x|)φ) f` of the weak Coulomb equation is integrable if `f` is
measurable and bounded on the ball and `φ` is a smooth test function supported there. -/
theorem coulombCusp_integrable_coulombTest {R ζ M : ℝ} {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 R) {f : Phys → ℂ}
    (hfm : AEStronglyMeasurable f (volume.restrict (ball (0 : Phys) R)))
    (hfb : ∀ x ∈ ball (0 : Phys) R, ‖f x‖ ≤ M) :
    Integrable (fun x => (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • f x) := by
  have hzero : ∀ x ∉ ball (0 : Phys) R,
      (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • f x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport φ := fun h => hx (hs h)
    rw [coulombCusp_laplacian_eq_zero_of_notMem_tsupport hx', image_eq_zero_of_notMem_tsupport hx']
    simp
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : Phys) R)]
  refine IntegrableOn.union ?_ (integrableOn_zero.congr_fun (fun x hx => (hzero x hx).symm)
    measurableSet_ball.compl)
  have hΔ : Continuous (Laplacian.laplacian φ) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_eval_const _).comp (hφ.continuous_iteratedFDeriv (m := 2) (by simp))
  obtain ⟨Cφ, hCφ⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨CΔ, hCΔ⟩ := (hc.mono' fun x hx => by_contra fun h => hx (coulombCusp_laplacian_eq_zero_of_notMem_tsupport h)).exists_bound_of_continuous hΔ
  have hM : ∀ x ∈ ball (0 : Phys) R, 0 ≤ M := fun x hx => (norm_nonneg _).trans (hfb x hx)
  -- dominating function
  have hdom : IntegrableOn (fun x : Phys => (1 / 2 * |CΔ| + |ζ| * |Cφ| * (1 / ‖x‖)) * |M|)
      (ball (0 : Phys) R) := by
    refine Integrable.mul_const ?_ _
    refine Integrable.add ?_ ?_
    · exact integrableOn_const measure_ball_lt_top.ne
    · exact (integrableOn_inv_norm_ball R).const_mul _
  refine hdom.mono' ?_ ?_
  · refine AEStronglyMeasurable.smul (f := fun x =>
      -(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) ?_ hfm
    refine (Continuous.aestronglyMeasurable (continuous_const.mul hΔ)).sub ?_
    exact ((measurable_const.div measurable_norm).mul hφ.continuous.measurable).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_ball]
    refine Eventually.of_forall fun x hx => ?_
    rw [norm_smul]
    refine mul_le_mul ?_ ((hfb x hx).trans (le_abs_self _)) (norm_nonneg _) ?_
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_norm]
      have h1 : |Laplacian.laplacian φ x| ≤ |CΔ| := (hCΔ x).trans (le_abs_self _)
      have h2 : |φ x| ≤ |Cφ| := (hCφ x).trans (le_abs_self _)
      have h3 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [h3]
      have h4 : |ζ| / ‖x‖ * |φ x| ≤ |ζ| * |Cφ| * (1 / ‖x‖) := by
        rw [div_mul_eq_mul_div, mul_one_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (norm_nonneg _)
      nlinarith
    · have := Real.sqrt_nonneg 1
      positivity

namespace CuspWeakLimit

theorem lap_continuous {φ : Phys → ℝ} (h : ContDiff ℝ ∞ φ) :
    Continuous (Laplacian.laplacian φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_eval_const _).comp (h.continuous_iteratedFDeriv (by simp))

/-- The function `-½Δφ - (ζ/|x|)φ`. -/
def weight (ζ : ℝ) (φ : Phys → ℝ) (x : Phys) : ℝ :=
  -(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x

theorem weight_zero {ζ : ℝ} {φ : Phys → ℝ} {x : Phys} (hx : x ∉ tsupport φ) :
    weight ζ φ x = 0 := by
  have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h1 : Laplacian.laplacian φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_laplacian_subset h))
  simp [weight, h0, h1]

theorem weight_integrable {ζ : ℝ} {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : Integrable (weight ζ φ) := by
  have hL : Integrable (Laplacian.laplacian φ) :=
    (lap_continuous hφ).integrable_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _) tsupport_laplacian_subset)
  have hinv : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1) ?_ (by norm_num) ?_ ?_
    · simp
    · refine ae_of_all _ fun x => ?_
      simp [Real.rpow_neg_one]
    · exact (measurable_norm.inv).aestronglyMeasurable
  have hP : Integrable (fun x : Phys => φ x • ‖x‖⁻¹) :=
    hinv.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have := (hL.const_mul (-(1 / 2 : ℝ))).sub (hP.const_mul ζ)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [weight, smul_eq_mul, Pi.sub_apply]
  ring

/-- Dominated convergence for bounded functions on a ball, against an integrable weight. -/
theorem tendsto_integral_smul {R M : ℝ} (t : ℕ → Phys → ℂ) (u : Phys → ℂ)
    (hmeas : ∀ n, AEStronglyMeasurable (t n) (volume.restrict (ball (0 : Phys) R)))
    (hbd : ∀ n, ∀ x ∈ ball (0 : Phys) R, ‖t n x‖ ≤ M)
    (hlim : ∀ x ∈ ball (0 : Phys) R, Tendsto (fun n => t n x) atTop (𝓝 (u x)))
    {s : Phys → ℝ} (hs : Integrable s) (hz : ∀ x, x ∉ ball (0 : Phys) R → s x = 0) :
    Tendsto (fun n => ∫ x, s x • t n x) atTop (𝓝 (∫ x, s x • u x)) := by
  have hrestrict : ∀ F : Phys → ℂ, (∀ x, x ∉ ball (0 : Phys) R → s x • F x = 0) →
      ∫ x, s x • F x = ∫ x in ball (0 : Phys) R, s x • F x := fun F hF =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm
  have h0 : ∀ F : Phys → ℂ, ∀ x, x ∉ ball (0 : Phys) R → s x • F x = 0 := fun F x hx => by
    simp [hz x hx]
  simp_rw [hrestrict _ (h0 _)]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖s x‖ * M) ?_ ?_ ?_ ?_
  · exact fun n => hs.aestronglyMeasurable.restrict.smul (hmeas n)
  · exact (hs.norm.mul_const M).integrableOn
  · intro n
    refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hbd n x hx) (norm_nonneg _)
  · refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx => ?_)
    exact (hlim x hx).const_smul (s x)

end CuspWeakLimit

/-- The two sides of the weak Coulomb equation converge for bounded functions that converge
pointwise on the ball. -/
theorem coulombCusp_weakLimit :
  ∀ {R M ζ : ℝ} (t : ℕ → Phys → ℂ) (u : Phys → ℂ),
      (∀ n, AEStronglyMeasurable (t n) (volume.restrict (ball (0 : Phys) R))) →
      (∀ n, ∀ x ∈ ball (0 : Phys) R, ‖t n x‖ ≤ M) →
      (∀ x ∈ ball (0 : Phys) R, Tendsto (fun n => t n x) atTop (𝓝 (u x))) →
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
        Tendsto (fun n => ∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • t n x)
            atTop (𝓝 (∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • u x)) ∧
          Tendsto (fun n => ∫ x, φ x • t n x) atTop (𝓝 (∫ x, φ x • u x)) := by
  intro R M ζ t u hmeas hbd hlim φ hφ hc hs
  have hz : ∀ x, x ∉ ball (0 : Phys) R → x ∉ tsupport φ := fun x hx h => hx (hs h)
  refine ⟨?_, ?_⟩
  · exact CuspWeakLimit.tendsto_integral_smul t u hmeas hbd hlim (s := CuspWeakLimit.weight ζ φ)
      (CuspWeakLimit.weight_integrable hφ hc) (fun x hx => CuspWeakLimit.weight_zero (hz x hx))
  · refine CuspWeakLimit.tendsto_integral_smul t u hmeas hbd hlim (s := φ)
      (hφ.continuous.integrable_of_hasCompactSupport hc)
      (fun x hx => image_eq_zero_of_notMem_tsupport (hz x hx))

/-- **Weak Coulomb equations pass to the limit.** The limit of bounded, pointwise convergent
solutions with uniformly ½-Hölder sources solves the equation with a ½-Hölder source. -/
theorem coulombCusp_weak_limit
    {R M ζ : ℝ} (t q : ℕ → Phys → ℂ) (π : Phys → ℂ)
    (htm : ∀ n, AEStronglyMeasurable (t n) (volume.restrict (ball (0 : Phys) R)))
    (htb : ∀ n, ∀ x ∈ ball (0 : Phys) R, ‖t n x‖ ≤ M)
    (htπ : ∀ x ∈ ball (0 : Phys) R, Tendsto (fun n => t n x) atTop (𝓝 (π x)))
    (hq : ∀ n, HalfHolderOn R M (q n))
    (heq : ∀ n, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      (∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • t n x) =
        ∫ x, φ x • q n x) :
    ∃ q' : Phys → ℂ, HalfHolderOn R M q' ∧
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
        (∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • π x) =
          ∫ x, φ x • q' x := by
  obtain ⟨σ, q', hσ, hq'c, hq'b, hq'h, -⟩ := CuspC1Limit.holder_subseq q (fun n => (hq n).1) (fun n => (hq n).2)
  refine ⟨q', ⟨hq'b, hq'h⟩, fun φ hφ hc hs => ?_⟩
  have hqm : ∀ n, AEStronglyMeasurable (q (σ n)) (volume.restrict (ball (0 : Phys) R)) :=
    fun n => (hq (σ n)).continuousOn.aestronglyMeasurable measurableSet_ball
  have h1 := (coulombCusp_weakLimit (ζ := ζ) (fun n => t (σ n)) π (fun n => htm (σ n)) (fun n => htb (σ n))
    (fun x hx => (htπ x hx).comp hσ.tendsto_atTop) φ hφ hc hs).1
  have h2 := (coulombCusp_weakLimit (ζ := ζ) (fun n => q (σ n)) q' hqm (fun n => (hq (σ n)).1) hq'c φ hφ hc hs).2
  refine tendsto_nhds_unique h1 ?_
  exact h2.congr fun n => (heq (σ n) φ hφ hc hs).symm

end ThermalCrystals.Ground
