import ThermalCrystals.Ground.TwoHoleTailYWeak
import ThermalCrystals.Ground.TwoHoleTailWeakSection

/-!
# The y-difference quotients converge weakly to the y-derivative

* `yQuot j h`: the y-difference quotient `h⁻¹ (τ_{h e_j} − 1)` on `L²_y(B)`, a bounded operator;
* `yQuot_weakTo`: for a sequence of steps `h_k → 0` along which the quotients of a column
  `W ∈ L²_x(L²_y(B))` are bounded by `M`, a subsequence of the quotient columns converges weakly
  to a slicewise weak y-derivative `G` with mass at most `M`;
* `weakTo_smul_real`, `weakTo_localizedTail`: weak convergence of columns passes to their
  weighted, masked, localized vectors (bounded radial factor, bounded mask, the angular tail);
* `section_of_weak_columns_closed` passes to the limit when the full transverse jet is weakly
  closed. For a common mask and cutoff, the section energy bound passes from `K` to `5K`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

section Quotient

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]

/-- The y-difference quotient `h⁻¹ (τ_{h e_j} − 1)` in direction `j` on `L²_y(B)`. -/
def yQuot (j : Fin 3) (h : ℝ) : Lp B 2 μ →L[ℂ] Lp B 2 μ :=
  ((h⁻¹ : ℝ) : ℂ) • (TransverseDomain.yShift (h • EuclideanSpace.single j 1) - ContinuousLinearMap.id ℂ _)

omit [CompleteSpace B] in
theorem yQuot_apply (j : Fin 3) (h : ℝ) (v : Lp B 2 μ) :
    yQuot j h v = h⁻¹ • (TransverseDomain.yShift (h • EuclideanSpace.single j 1) v - v) := by
  simp only [yQuot, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
    ContinuousLinearMap.id_apply, Complex.coe_smul]
  rfl

set_option maxHeartbeats 1600000 in
/-- **B3: the quotient columns converge weakly to a slicewise y-derivative.** Along steps
`h_k → 0` with `0 < |h_k| ≤ 1` and quotient mass at most `M`, a subsequence of the quotient
columns `(yQuot j h_k) ∘ W` converges weakly in `L²_x(L²_y)` to `G` with mass at most `M`, and `G`
is, for every test `φ(y)` and almost every `x`, the weak `∂_{y_j}`-derivative of `W(x)`. -/
theorem yQuot_weakTo [TopologicalSpace.SeparableSpace B] (W : Lp (Lp B 2 μ) 2 μ) (j : Fin 3) {M : ℝ}
    (hM0 : 0 ≤ M) (hk : ℕ → ℝ) (hk0 : ∀ k, hk k ≠ 0) (hk1 : ∀ k, |hk k| ≤ 1)
    (hklim : Tendsto hk atTop (𝓝 0))
    (hM : ∀ k, ∫ x, ‖yQuot j (hk k) (W x)‖^2 ≤ M) :
    ∃ G : Lp (Lp B 2 μ) 2 μ, (∫ x, ‖G x‖^2) ≤ M ∧
      (∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ᵐ x ∂μ, ∫ y, fderiv ℝ φ y (EuclideanSpace.single j 1) • W x y = -∫ y, φ y • G x y) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ WeakTo (fun k => (yQuot j (hk (ψ k))).compLp W) G := by
  set e : Phys := EuclideanSpace.single j (1 : ℝ) with he
  have hFact : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Lp B 2 μ) := Lp.SecondCountableTopology
  have : SecondCountableTopology (Lp (Lp B 2 μ) 2 μ) := Lp.SecondCountableTopology
  obtain ⟨D, hD⟩ : ∃ D : ℝ → (Lp B 2 μ →L[ℂ] Lp B 2 μ), D = yQuot j := ⟨_, rfl⟩
  rw [← hD] at hM ⊢
  have Dapp : ∀ (h : ℝ) (v : Lp B 2 μ), D h v = h⁻¹ • (DifferenceQuotientLimit.shift (h • e) v - v) := by
    intro h v; rw [hD, yQuot_apply, yShift_eq_shift]
  obtain ⟨d, deq, dae⟩ : ∃ d : ℕ → Lp (Lp B 2 μ) 2 μ, (∀ k, (D (hk k)).compLp W = d k) ∧
      ∀ k, ⇑(d k) =ᵐ[μ] fun x => D (hk k) (W x) :=
    ⟨fun k => (D (hk k)).compLp W, fun k => rfl, fun k => (D (hk k)).coeFn_compLp W⟩
  have hdn : ∀ k, ‖d k‖ ≤ Real.sqrt M := by
    intro k
    have h1 : ‖d k‖ ^ 2 ≤ M := by
      rw [← DifferenceQuotientLimit.integral_norm_sq]
      refine le_trans (le_of_eq ?_) (hM k)
      refine integral_congr_ae ?_
      filter_upwards [dae k] with x hx
      rw [hx]
    exact Real.le_sqrt_of_sq_le h1
  obtain ⟨G, hG, φ', hφ', hlim⟩ := DifferenceQuotientLimit.weak_limit d (Real.sqrt M) hdn
  refine ⟨G, ?_, ?_, φ', hφ', fun f => by simpa only [deq] using hlim f⟩
  · rw [DifferenceQuotientLimit.integral_norm_sq]
    calc ‖G‖ ^ 2 ≤ (Real.sqrt M) ^ 2 := by gcongr
      _ = M := Real.sq_sqrt hM0
  intro φ hφ hc
  have scalar (b : B) : ∀ᵐ x ∂μ, ⟪b, ∫ y, fderiv ℝ φ y e • W x y⟫_ℂ = ⟪b, -∫ y, φ y • G x y⟫_ℂ := by
    have hψ' : ContDiff ℝ ∞ (fun y => -(fderiv ℝ φ y e)) := (fderiv_apply_contDiff hφ e).neg
    have hψc : HasCompactSupport (fun y => -(fderiv ℝ φ y e)) := (hc.fderiv_apply ℝ e).neg
    obtain ⟨a, aae⟩ := exists_pairing_op (DifferenceQuotientLimit.tvec φ hφ hc b)
    obtain ⟨a', a'ae⟩ := exists_pairing_op (DifferenceQuotientLimit.tvec _ hψ' hψc b)
    have key : a G = a' W := by
      refine ext_inner_left ℂ fun θ => ?_
      have l1 := weak_comp_tendsto (fun k => d (φ' k)) G (fun f => (hlim f)) a θ
      have pair (k : ℕ) : ⟪θ, a (d (φ' k))⟫_ℂ = ∫ x, (starRingEnd ℂ) (θ x) *
          ⟪(hk (φ' k))⁻¹ • (DifferenceQuotientLimit.shift (-(hk (φ' k) • e)) (DifferenceQuotientLimit.tvec φ hφ hc b) - DifferenceQuotientLimit.tvec φ hφ hc b), W x⟫_ℂ := by
        refine inner_lp_scalar θ _ _ ?_
        filter_upwards [aae (d (φ' k)), dae (φ' k)] with x h1 h2
        rw [h1, h2, Dapp, DifferenceQuotientLimit.dq_pairing]
      have l2 := pairing_tendsto W θ
        (fun k => (hk (φ' k))⁻¹ • (DifferenceQuotientLimit.shift (-(hk (φ' k) • e)) (DifferenceQuotientLimit.tvec φ hφ hc b) - DifferenceQuotientLimit.tvec φ hφ hc b))
        (DifferenceQuotientLimit.tvec _ hψ' hψc b) (fun k => tvec_diffQuot_le φ hφ hc b e _ (hk0 _))
        (fun v => by
          have tl := DifferenceQuotientLimit.tvec_lim φ hφ hc b v e (fun k => hk (φ' k)) (fun k => hk0 _) (fun k => hk1 _)
            (hklim.comp hφ'.tendsto_atTop)
          convert tl using 2
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [DifferenceQuotientLimit.tvec_ae _ hψ' hψc b] with y hy
          rw [hy, DifferenceQuotientLimit.inner_rsmul_left, Complex.real_smul])
      rw [inner_lp_scalar θ (a' W) _ (a'ae W)]
      exact tendsto_nhds_unique l1 (l2.congr fun k => (pair k).symm)
    have ev : ⇑(a G) =ᵐ[μ] ⇑(a' W) := by rw [key]
    filter_upwards [aae G, a'ae W, ev] with x h1 h2 h3
    rw [h1, h2, inner_tvec, inner_tvec] at h3
    have n1 : (∫ y, (-(fderiv ℝ φ y e)) • W x y) = -∫ y, fderiv ℝ φ y e • W x y := by
      simp only [neg_smul, integral_neg]
    rw [n1, inner_neg_right] at h3
    rw [inner_neg_right, h3, neg_neg]
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq B
  filter_upwards [ae_all_iff.2 fun n => scalar (s n)] with x hx
  exact eq_of_inner_dense hs hx

end Quotient

section Weighted

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Weak convergence passes to multiplication by a bounded measurable real function. -/
theorem weakTo_smul_real {s : ℕ → Lp H 2 μ} {v : Lp H 2 μ} (h : WeakTo s v) (ψ : Phys → ℝ)
    (hψ : AEStronglyMeasurable ψ μ) {C : ℝ} (hC : ∀ x, |ψ x| ≤ C)
    (ms : ∀ n, MemLp (fun x => (ψ x : ℂ) • s n x) 2 μ) (mv : MemLp (fun x => (ψ x : ℂ) • v x) 2 μ) :
    WeakTo (fun n => (ms n).toLp _) (mv.toLp _) := by
  have hψc : AEStronglyMeasurable (fun x => (ψ x : ℂ)) μ := Complex.continuous_ofReal.comp_aestronglyMeasurable hψ
  have mul (f : Lp H 2 μ) : MemLp (fun x => (ψ x : ℂ) • f x) 2 μ := by
    refine (Lp.memLp f).of_le_mul (c := C) (hψc.smul (Lp.aestronglyMeasurable f)) (.of_forall fun x => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have swap (g f : Lp H 2 μ) (mg : MemLp (fun x => (ψ x : ℂ) • g x) 2 μ) :
      ⟪mg.toLp _, f⟫_ℂ = ⟪g, (mul f).toLp _⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mg.coeFn_toLp, (mul f).coeFn_toLp] with x h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  intro f
  simp only [swap _ f]
  exact h _

/-- The weighted, masked, localized vectors of weakly convergent columns converge weakly. -/
theorem weakTo_localizedTail {s : ℕ → Lp H 2 μ} {v : Lp H 2 μ} (h : WeakTo s v) (k : ℕ) (J : H →L[ℂ] H)
    (χ : ℝ → ℝ) (hχ : Measurable χ) {C : ℝ} (hC : ∀ r, |χ r| ≤ C)
    (ms : ∀ n, MemLp (localizedTail k (s n) J χ) 2 μ) (mv : MemLp (localizedTail k v J χ) 2 μ) :
    WeakTo (fun n => (ms n).toLp _) (mv.toLp _) := by
  have hFact : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  set T : Lp H 2 μ →L[ℂ] Lp H 2 μ := (J.compLpL 2 μ).comp (angularTail k)
  have hT : ∀ w, ⇑(T w) =ᵐ[μ] ⇑(J.compLp (angularTail k w)) := fun w => by
    simp only [T, ContinuousLinearMap.comp_apply]
    exact (J.coeFn_compLpL (p := 2) _).trans (EventuallyEq.symm (J.coeFn_compLp _))
  have ht := h.map T
  have mψ : AEStronglyMeasurable (fun x : Phys => χ ‖x‖) μ :=
    (hχ.comp continuous_norm.measurable).aestronglyMeasurable
  have mt (w : Lp H 2 μ) (mw : MemLp (localizedTail k w J χ) 2 μ) :
      MemLp (fun x => (χ ‖x‖ : ℂ) • T w x) 2 μ :=
    mw.ae_eq (by filter_upwards [hT w] with x hx; simp only [localizedTail, hx])
  have key := weakTo_smul_real ht (fun x => χ ‖x‖) mψ (fun x => hC _) (fun n => mt _ (ms n)) (mt _ mv)
  have eqn (w : Lp H 2 μ) (mw : MemLp (localizedTail k w J χ) 2 μ) : mw.toLp _ = (mt w mw).toLp _ :=
    MemLp.toLp_congr _ _ (by filter_upwards [hT w] with x hx; simp only [localizedTail, hx])
  simp only [eqn]
  exact key

/-- A localized tail with a bounded measurable radial factor is square integrable. -/
theorem memLp_localizedTail (k : ℕ) (u : Lp H 2 μ) (J : H →L[ℂ] H) (χ : ℝ → ℝ) (hχ : Measurable χ) {C : ℝ}
    (hC : ∀ r, |χ r| ≤ C) : MemLp (localizedTail k u J χ) 2 μ := by
  have mψ : AEStronglyMeasurable (fun x : Phys => (χ ‖x‖ : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hχ.comp continuous_norm.measurable).aestronglyMeasurable
  change MemLp (fun x => (χ ‖x‖ : ℂ) • J.compLp (angularTail k u) x) 2 μ
  refine (Lp.memLp (J.compLp (angularTail k u))).of_le_mul (c := C)
    (mψ.smul (Lp.aestronglyMeasurable _)) (.of_forall fun x => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem measurable_angularWeight (a δ : ℝ) : Measurable (angularWeight a δ) := by
  unfold angularWeight; fun_prop

theorem abs_angularWeight_le (a : ℝ) (ha : 0 ≤ a) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    |angularWeight a δ r| ≤ (δ^2)^(-a/2 : ℝ) := by
  rw [abs_of_pos (angularWeight_pos a hδ r)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg r]) (by linarith)

/-- **Route B, limit step, with a closed full jet.** -/
theorem section_of_weak_columns_closed [TopologicalSpace.SeparableSpace H] {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
    {ny : ℕ}
    (A : AngularEnergyFibre H Q ny) (hA : A.JetClosed)
    {k : ℕ} {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (J : H →L[ℂ] H) (χ : ℝ → ℝ) (hχ : Measurable χ) {Cχ : ℝ}
    (hCχ : ∀ r, |χ r| ≤ Cχ) {s : ℕ → Lp H 2 μ} {u : Lp H 2 μ} (h : WeakTo s u)
    (D : ℕ → AngularEnergySection A k a δ) (hu : ∀ n, (D n).u = s n) (hJ : ∀ n, (D n).J = J)
    (hχn : ∀ n, (D n).χ = χ) {K : ℝ} (hK : ∀ n, (D n).energy ≤ K) :
    ∃ D' : AngularEnergySection A k a δ, D'.u = u ∧ D'.J = J ∧ D'.χ = χ ∧ D'.energy ≤ 5*K := by
  have hw : Measurable (fun r => angularWeight a δ r * χ r) := (measurable_angularWeight a δ).mul hχ
  have hCw : ∀ r, |angularWeight a δ r * χ r| ≤ (δ^2)^(-a/2 : ℝ) * Cχ := fun r => by
    rw [abs_mul]
    exact mul_le_mul (abs_angularWeight_le a ha hδ r) (hCχ r) (abs_nonneg _) (by positivity)
  have ms (n : ℕ) := memLp_localizedTail k (s n) J _ hw hCw
  have wmem := memLp_localizedTail k u J _ hw hCw
  have conv := weakTo_localizedTail h k J _ hw hCw ms wmem
  have eqn (n : ℕ) : (D n).weighted_mem.toLp _ = (ms n).toLp _ :=
    MemLp.toLp_congr _ _ (.of_forall fun x => by rw [hu n, hJ n, hχn n])
  simp only [← eqn] at conv
  exact section_of_weakTo_closed A hA J χ u (memLp_localizedTail k u J χ hχ hCχ) wmem D conv hK

end Weighted

end ThermalCrystals.Ground.ColumnEngine
