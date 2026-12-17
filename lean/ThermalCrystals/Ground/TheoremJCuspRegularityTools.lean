import ThermalCrystals.Ground.TheoremJCuspJetBound
import ThermalCrystals.Ground.TheoremJCuspC1Limit
import ThermalCrystals.Ground.TheoremJCuspSourceLeafStatements

/-! # Generic tools for the regularity half of R-cusp

* `HalfHolderOn R M f`: `f` is bounded by `M` on `ball 0 R` and `½`-Hölder there with constant
  `M`. It is closed under sums, products, inner products and constant multiples, and a bounded
  Lipschitz function on the ball has it.
* `theoremJ_jet_halfHolder`: the representative of an order-two jet in `ℝ³` has it, with a
  constant times the square root of the jet norm.
* `theoremJ_cusp_c1_of_jets` (with `theoremJ_cusp_c1Limit_holds`): pointwise limits of finite combinations of
  representatives of uniformly bounded order-three jets are `C^{1,1/2}` on the ball.
* `theoremJ_cusp_weak_limit` (with `theoremJ_cusp_holderLimit_holds` and `theoremJ_cusp_weakLimit_holds`): weak Coulomb equations with uniformly
  `½`-Hölder sources pass to a pointwise limit of the solutions, along a subsequence of the
  sources, with a `½`-Hölder limit source.
-/

noncomputable section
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
theorem of_lipschitz {f : Phys → E} {A : ℝ} (hA : 0 ≤ A) (_hR : 0 ≤ R)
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

/-- The radial gauge `y ↦ e^{c|y|}` on a ball. -/
theorem halfHolderOn_gauge (c : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    HalfHolderOn R ((Real.exp (|c| * R) * (1 + |c|)) * (1 + Real.sqrt (2 * R)))
      (fun y : Phys => ((Real.exp (c * ‖y‖) : ℝ) : ℂ)) := by
  have hE : ∀ y ∈ ball (0 : Phys) R, c * ‖y‖ ≤ |c| * R := fun y hy => by
    have := mem_ball_zero_iff.1 hy
    calc c * ‖y‖ ≤ |c| * ‖y‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |c| * R := mul_le_mul_of_nonneg_left this.le (abs_nonneg _)
  refine HalfHolderOn.of_lipschitz (by positivity) hR (fun y hy => ?_) (fun x hx y hy => ?_)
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

/-- The representative of an order-two jet in `ℝ³` is continuous and `½`-Hölder, uniformly. -/
theorem theoremJ_jet_halfHolder : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin 3) → Phys → H),
      IsHilbertSobolevJet 2 J →
        Continuous (hilbertRep (J [])) ∧
        ∀ R : ℝ, HalfHolderOn R (C * Real.sqrt (hilbertJetNormSq J 2)) (hilbertRep (J [])) := by
  obtain ⟨C2, hC2, h2⟩ := jet_embedding.{0} 3 2 (by norm_num)
  obtain ⟨Ch, hCh, hh⟩ := jet_holder.{0} 3 2 (by norm_num)
  refine ⟨Real.sqrt (2 * C2) + Real.sqrt Ch, by positivity, fun H _ _ _ _ _ J hJ => ?_⟩
  set N := hilbertJetNormSq J 2
  have hN : 0 ≤ N := hilbertJetNormSq_nonneg J 2
  have hle : ∀ k, k ≤ 2 → hardyJetIntegral J k [] ≤ N := fun k hk =>
    hardyJetIntegral_le_hilbertJetNormSq J hk
  obtain ⟨hcont, -, hb⟩ := h2 H J hJ
  refine ⟨hcont, fun R => ⟨fun x _ => ?_, fun x _ y _ => ?_⟩⟩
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

private theorem theoremJ_clm_norm_smul_le (c : ℂ) (D : Phys →L[ℝ] ℂ) : ‖c • D‖ ≤ ‖c‖ * ‖D‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg _)

/-- `C^{1,1/2}` limits of finite combinations of representatives of bounded order-three jets
(`theoremJ_cusp_c1Limit_holds` with `theoremJ_cusp_jetC1_holds`). -/
theorem theoremJ_cusp_c1_of_jets {ι : Type*} [Fintype ι] {R B : ℝ} (cf : ι → ℂ)
    (T : ℕ → ι → List (Fin 3) → Phys → ℂ) (hT : ∀ n a, IsHilbertSobolevJet 3 (T n a))
    (hTb : ∀ n a, hilbertJetNormSq (T n a) 3 ≤ B) (g : Phys → ℂ)
    (hg : ∀ x ∈ ball (0 : Phys) R,
      Tendsto (fun n => ∑ a, cf a * hilbertRep (T n a []) x) atTop (𝓝 (g x))) :
    ∃ (D : Phys → Phys →L[ℝ] ℂ) (Mh : ℝ),
      (∀ x ∈ ball (0 : Phys) R, HasFDerivAt g (D x) x) ∧
      (∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R, ‖D x - D y‖ ≤ Mh * Real.sqrt ‖x - y‖) := by
  obtain ⟨Cb, hCb, hb⟩ := theoremJ_jet_c1Bound
  let Mb : ℝ := ∑ a, ‖cf a‖ * (Cb * Real.sqrt B)
  let Dn : ℕ → Phys → Phys →L[ℝ] ℂ := fun n x => ∑ a, cf a • theoremJ_jetDeriv (T n a) x
  have hsB : ∀ n a, Cb * Real.sqrt (hilbertJetNormSq (T n a) 3) ≤ Cb * Real.sqrt B := fun n a =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hTb n a)) hCb
  have hD : ∀ n, ∀ x ∈ ball (0 : Phys) R,
      HasFDerivAt (fun x => ∑ a, cf a * hilbertRep (T n a []) x) (Dn n x) x := by
    intro n x _
    exact HasFDerivAt.fun_sum fun a _ => ((hb ℂ (T n a) (hT n a)).2.1 x).const_mul (cf a)
  have hDb : ∀ n, ∀ x ∈ ball (0 : Phys) R, ‖Dn n x‖ ≤ Mb := by
    intro n x _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (theoremJ_clm_norm_smul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (((hb ℂ (T n a) (hT n a)).2.2.2.1 x).trans (hsB n a))
      (norm_nonneg _)
  have hDh : ∀ n, ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
      ‖Dn n x - Dn n y‖ ≤ Mb * Real.sqrt ‖x - y‖ := by
    intro n x _ y _
    have e : Dn n x - Dn n y =
        ∑ a, cf a • (theoremJ_jetDeriv (T n a) x - theoremJ_jetDeriv (T n a) y) := by
      simp only [Dn, ← Finset.sum_sub_distrib, smul_sub]
    rw [e, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (theoremJ_clm_norm_smul_le _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (((hb ℂ (T n a) (hT n a)).2.2.2.2 x y).trans ?_)
      (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (hsB n a) (Real.sqrt_nonneg _)
  obtain ⟨Dg, hDg, -, hDgh⟩ := theoremJ_cusp_c1Limit_holds
    (fun n x => ∑ a, cf a * hilbertRep (T n a []) x) Dn g hD hDb hDh hg
  exact ⟨Dg, Mb, hDg, hDgh⟩

/-- `1/‖y‖` is integrable on every ball of `ℝ³` centred at the origin. -/
theorem theoremJ_integrableOn_inv_norm_ball (R : ℝ) :
    IntegrableOn (fun y : Phys => 1 / ‖y‖) (ball (0 : Phys) R) := by
  have hfin : Module.finrank ℝ Phys = 3 := by simp
  refine (integrableOn_fun_norm_addHaar (μ := (volume : Measure Phys))
    (f := fun s : ℝ => 1 / s)).mpr ?_
  rw [hfin]
  refine (continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun s hs => ?_) measurableSet_Ioo
  have hs0 : s ≠ 0 := hs.1.ne'
  simp only [id, smul_eq_mul]
  field_simp

/-- The Laplacian of a function vanishes off its topological support. -/
theorem theoremJ_laplacian_eq_zero_of_notMem_tsupport {φ : Phys → ℝ} {x : Phys}
    (hx : x ∉ tsupport φ) : Laplacian.laplacian φ x = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have h : iteratedFDeriv ℝ 2 φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_iteratedFDeriv_subset 2 h)
  simp [h]

/-- The Coulomb test pairing of a function bounded and almost everywhere strongly measurable on a
ball is integrable, for a smooth test supported in the ball. -/
theorem theoremJ_integrable_coulombTest {R ζ M : ℝ} {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 R) {f : Phys → ℂ}
    (hfm : AEStronglyMeasurable f (volume.restrict (ball (0 : Phys) R)))
    (hfb : ∀ x ∈ ball (0 : Phys) R, ‖f x‖ ≤ M) :
    Integrable (fun x => (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • f x) := by
  have hzero : ∀ x ∉ ball (0 : Phys) R,
      (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • f x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport φ := fun h => hx (hs h)
    rw [theoremJ_laplacian_eq_zero_of_notMem_tsupport hx', image_eq_zero_of_notMem_tsupport hx']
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
  obtain ⟨CΔ, hCΔ⟩ := (hc.mono' fun x hx => by_contra fun h => hx (theoremJ_laplacian_eq_zero_of_notMem_tsupport h)).exists_bound_of_continuous hΔ
  have hM : ∀ x ∈ ball (0 : Phys) R, 0 ≤ M := fun x hx => (norm_nonneg _).trans (hfb x hx)
  -- dominating function
  have hdom : IntegrableOn (fun x : Phys => (1 / 2 * |CΔ| + |ζ| * |Cφ| * (1 / ‖x‖)) * |M|)
      (ball (0 : Phys) R) := by
    refine Integrable.mul_const ?_ _
    refine Integrable.add ?_ ?_
    · exact integrableOn_const measure_ball_lt_top.ne
    · exact (theoremJ_integrableOn_inv_norm_ball R).const_mul _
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

/-- **Weak Coulomb equations pass to the limit** (`theoremJ_cusp_holderLimit_holds` + `theoremJ_cusp_weakLimit_holds`). -/
theorem theoremJ_cusp_weak_limit (h5 : theoremJ_cusp_holderLimit_statement)
    (h6 : theoremJ_cusp_weakLimit_statement) {R M ζ : ℝ} (t q : ℕ → Phys → ℂ) (π : Phys → ℂ)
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
  obtain ⟨σ, hσ, q', hq'c, hq'b, hq'h⟩ := h5 q (fun n => (hq n).1) (fun n => (hq n).2)
  refine ⟨q', ⟨hq'b, hq'h⟩, fun φ hφ hc hs => ?_⟩
  have hqm : ∀ n, AEStronglyMeasurable (q (σ n)) (volume.restrict (ball (0 : Phys) R)) :=
    fun n => (hq (σ n)).continuousOn.aestronglyMeasurable measurableSet_ball
  have h1 := (h6 (ζ := ζ) (fun n => t (σ n)) π (fun n => htm (σ n)) (fun n => htb (σ n))
    (fun x hx => (htπ x hx).comp hσ.tendsto_atTop) φ hφ hc hs).1
  have h2 := (h6 (ζ := ζ) (fun n => q (σ n)) q' hqm (fun n => (hq (σ n)).1) hq'c φ hφ hc hs).2
  refine tendsto_nhds_unique h1 ?_
  exact h2.congr fun n => (heq (σ n) φ hφ hc hs).symm

end ThermalCrystals.Ground
