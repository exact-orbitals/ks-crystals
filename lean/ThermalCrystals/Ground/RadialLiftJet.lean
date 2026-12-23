module

public import ThermalCrystals.Ground.RadialLiftEnergy
public import ThermalCrystals.Ground.RadialLiftApprox
public import ThermalCrystals.Ground.LiftRealModeMass
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The radial lift of a mixed jet

For a jet `J` on `ℝ³ × ℝ³`, the function
`(X, y) ↦ |X|⁻ᵈ [J(·, y)]_{d,α}(|X|)` on `ℝ^{2d+3} × ℝ³` carries a jet of the same orders whose
norm is bounded by that of `J`; its derivatives in `y`, its radial derivative and its Laplacian in
`X` are lifts of the corresponding derivatives of `J` (`exists_radial_lift`). The jet is the `L²`
limit of the lifts of smooth compactly supported approximations of `J`.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.RadialLift

/-! ## Sums over words -/

/-- The sum of `F` over all words of length `i`. -/
def wsum {n : ℕ} : ℕ → (List (Fin n) → ℝ) → ℝ
  | 0, F => F []
  | i + 1, F => ∑ k, wsum i fun z => F (z ++ [k])

section Wsum
variable {n : ℕ}

theorem wsum_mono : ∀ (i : ℕ) {F G : List (Fin n) → ℝ},
    (∀ z, z.length = i → F z ≤ G z) → wsum i F ≤ wsum i G
  | 0, _, _, h => h [] rfl
  | i + 1, _, _, h => Finset.sum_le_sum fun _ _ => wsum_mono i fun z hz => h _ (by simp [hz])

theorem wsum_add : ∀ (i : ℕ) (F G : List (Fin n) → ℝ),
    wsum i (fun z => F z + G z) = wsum i F + wsum i G
  | 0, _, _ => rfl
  | i + 1, F, G => by
    simp only [wsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => wsum_add i _ _

theorem wsum_const_mul (c : ℝ) : ∀ (i : ℕ) (F : List (Fin n) → ℝ),
    wsum i (fun z => c * F z) = c * wsum i F
  | 0, _ => rfl
  | i + 1, F => by
    simp only [wsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => wsum_const_mul c i _

theorem wsum_nonneg : ∀ (i : ℕ) {F : List (Fin n) → ℝ}, (∀ z, 0 ≤ F z) → 0 ≤ wsum i F
  | 0, _, h => h []
  | i + 1, _, h => Finset.sum_nonneg fun _ _ => wsum_nonneg i fun _ => h _

theorem le_wsum : ∀ (w : List (Fin n)) {F : List (Fin n) → ℝ}, (∀ z, 0 ≤ F z) →
    F w ≤ wsum w.length F := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ => le_rfl
  | append_singleton w k ih =>
    intro F h
    rw [List.length_append, List.length_singleton]
    exact (ih (F := fun z => F (z ++ [k])) fun z => h _).trans
      (Finset.single_le_sum (f := fun k => wsum w.length fun z => F (z ++ [k]))
        (fun _ _ => wsum_nonneg _ fun z => h _) (Finset.mem_univ k))

theorem wsum_tendsto : ∀ (i : ℕ) {F : ℕ → List (Fin n) → ℝ} {G : List (Fin n) → ℝ},
    (∀ z, z.length = i → Tendsto (fun k => F k z) atTop (𝓝 (G z))) →
    Tendsto (fun k => wsum i (F k)) atTop (𝓝 (wsum i G))
  | 0, _, _, h => h [] rfl
  | i + 1, _, _, h => tendsto_finsetSum _ fun _ _ => wsum_tendsto i fun z hz => h _ (by simp [hz])

theorem integrable_wsum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} :
    ∀ (i : ℕ) {f : List (Fin n) → Ω → ℝ}, (∀ z, z.length = i → Integrable (f z) μ) →
    Integrable (fun y => wsum i fun z => f z y) μ
  | 0, _, h => h [] rfl
  | i + 1, _, h => integrable_finsetSum _ fun _ _ =>
    integrable_wsum i fun z hz => h _ (by simp [hz])

theorem integral_wsum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} :
    ∀ (i : ℕ) {f : List (Fin n) → Ω → ℝ}, (∀ z, z.length = i → Integrable (f z) μ) →
    ∫ y, (wsum i fun z => f z y) ∂μ = wsum i fun z => ∫ y, f z y ∂μ
  | 0, _, _ => rfl
  | i + 1, f, h => by
    simp only [wsum]
    rw [integral_finsetSum _ fun k _ => integrable_wsum i fun z hz => h _ (by simp [hz])]
    exact Finset.sum_congr rfl fun k _ =>
      integral_wsum i (f := fun z => f (z ++ [k])) fun z hz => h _ (by simp [hz])

theorem wsum_comm {m : ℕ} (l : ℕ) : ∀ (i : ℕ) (F : List (Fin n) → List (Fin m) → ℝ),
    (wsum i fun z => wsum l fun t => F z t) = wsum l fun t => wsum i fun z => F z t
  | 0, _ => rfl
  | i + 1, F => by
    have sum (l : ℕ) (f : Fin n → List (Fin m) → ℝ) :
        (wsum l fun t => ∑ k, f k t) = ∑ k, wsum l (f k) := by
      induction l generalizing f with
      | zero => rfl
      | succ l ih =>
        simp only [wsum, ih]
        exact Finset.sum_comm
    simp only [wsum]
    rw [sum]
    exact Finset.sum_congr rfl fun k _ => wsum_comm l i fun z t => F (z ++ [k]) t

end Wsum

/-- A mixed seminorm is a double sum over words. -/
theorem mixedJetIntegral_eq_wsum {n m : ℕ} {K : Type*} [NormedAddCommGroup K]
    (J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K)
    (i l : ℕ) (w : List (Fin n)) (v : List (Fin m)) :
    mixedJetIntegral J i l w v =
      wsum i fun z => wsum l fun t => ∫ p, ‖J (z ++ w) (t ++ v) p‖ ^ 2 := by
  induction i generalizing w with
  | zero =>
    induction l generalizing v with
    | zero => simp [mixedJetIntegral, wsum]
    | succ l ih =>
      simp only [mixedJetIntegral, wsum] at ih ⊢
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [ih, List.append_assoc]
  | succ i ih =>
    simp only [mixedJetIntegral, wsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ih, List.append_assoc]

theorem hardyCartesianDerivative_partialD {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (V : EuclideanSpace ℝ (Fin n) → E) (k : Fin n) :
    ∀ z, hardyCartesianDerivative (partialD k V) z = hardyCartesianDerivative V (z ++ [k])
  | [] => rfl
  | j :: z => by
    funext x
    simp only [List.cons_append, hardyCartesianDerivative,
      hardyCartesianDerivative_partialD V k z]

theorem wordEnergy_eq_wsum {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ (i : ℕ) (V : EuclideanSpace ℝ (Fin n) → E),
      wordEnergy i V = wsum i fun z => ∫ x, ‖hardyCartesianDerivative V z x‖ ^ 2
  | 0, _ => rfl
  | i + 1, V => by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wordEnergy_eq_wsum i]
    simp only [hardyCartesianDerivative_partialD]

/-! ## Limits in `L²` -/

section Limits
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E]

theorem norm_toLp_sq {f : Ω → E} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have pos : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  norm_num
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg pos _), ← Real.rpow_natCast,
    ← Real.rpow_mul pos]
  norm_num

theorem tendsto_integral_sq_of_eLpNorm {f : ℕ → Ω → E} {g : Ω → E} (hf : ∀ k, MemLp (f k) 2 μ)
    (hg : MemLp g 2 μ) (h : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖f k x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
  have lim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 h
  have := lim.norm.pow 2
  simpa only [norm_toLp_sq] using this

variable [NormedSpace ℝ E]

theorem integrable_smul_of_memLp {ψ : Ω → ℝ} {u : Ω → E} (hψ : MemLp ψ 2 μ) (hu : MemLp u 2 μ) :
    Integrable (fun x => ψ x • u x) μ := memLp_one_iff_integrable.1 (hψ.smul hu)

theorem tendsto_integral_smul_of_eLpNorm {f : ℕ → Ω → E} {g : Ω → E} {ψ : Ω → ℝ}
    (hψ : MemLp ψ 2 μ) (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ψ x • f k x ∂μ) atTop (𝓝 (∫ x, ψ x • g x ∂μ)) := by
  refine tendsto_integral_of_L1' _
    (.of_forall fun k => integrable_smul_of_memLp hψ (hf k)) ?_
  have bound (k : ℕ) : eLpNorm ((fun x => ψ x • f k x) - fun x => ψ x • g x) 1 μ ≤
      eLpNorm ψ 2 μ * eLpNorm (f k - g) 2 μ := by
    have e : ((fun x => ψ x • f k x) - fun x => ψ x • g x) = ψ • (f k - g) := by
      funext x
      simp [smul_sub]
    rw [e]
    exact eLpNorm_smul_le_mul_eLpNorm hψ.aestronglyMeasurable ((hf k).sub hg).aestronglyMeasurable
  have lim := ENNReal.Tendsto.const_mul (a := eLpNorm ψ 2 μ) h (Or.inr hψ.eLpNorm_ne_top)
  rw [mul_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => zero_le) bound

variable [CompleteSpace E]

open Classical in
/-- A limit of `f` in `L²`, and zero when there is none. -/
def l2lim (μ : Measure Ω) (f : ℕ → Ω → E) : Ω → E :=
  if h : ∃ g, MemLp g 2 μ ∧ Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0) then h.choose
  else 0

omit [NormedSpace ℝ E] in
theorem l2lim_spec {f : ℕ → Ω → E} (hf : ∀ k, MemLp (f k) 2 μ) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (cauchy : ∀ m n, ∫ x, ‖(f m - f n) x‖ ^ 2 ∂μ ≤ b m + b n) :
    MemLp (l2lim μ f) 2 μ ∧
      Tendsto (fun k => eLpNorm (f k - l2lim μ f) 2 μ) atTop (𝓝 0) := by
  have ex : ∃ g, MemLp g 2 μ ∧ Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0) := by
    have cs : CauchySeq fun k => (hf k).toLp (f k) := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      have small := hb.eventually_lt_const (show (0:ℝ) < ε ^ 2 / 2 by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1 small
      refine ⟨N, fun m hm n hn => ?_⟩
      have sq : dist ((hf m).toLp (f m)) ((hf n).toLp (f n)) ^ 2 < ε ^ 2 := by
        rw [dist_eq_norm, ← MemLp.toLp_sub (hf m) (hf n), norm_toLp_sq]
        exact (cauchy m n).trans_lt (by linarith [hN m hm, hN n hn])
      exact lt_of_pow_lt_pow_left₀ 2 hε.le sq
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete cs
    refine ⟨g, Lp.memLp g, ?_⟩
    have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hg
    refine this.congr fun k => eLpNorm_congr_ae ?_
    exact (hf k).coeFn_toLp.sub EventuallyEq.rfl
  unfold l2lim
  rw [dite_eq_left ex]
  exact ex.choose_spec

end Limits

/-! ## The lift of a smooth function of two variables -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] InnerProductSpace.complexToReal

variable (d : ℕ) (α : Fin (2 * d + 1))

/-- Smooth with compact support on `ℝ³ × ℝ³`. -/
structure Test₂ (G : Phys × Phys → H) : Prop where
  smooth : ContDiff ℝ ∞ G
  compact : HasCompactSupport G

/-- The derivatives in `X` of the lift of each slice of `G`. -/
def liftW (G : Phys × Phys → H) (w : List (Fin (2 * d + 3))) (p : MixedSobolev.PartialWaveSpace d × Phys) : H :=
  hardyCartesianDerivative (radialLift d α fun x => G (x, p.2)) w p.1

/-- The lift of the angular coefficient of each slice. -/
def lift₀ (F : Phys × Phys → H) (p : MixedSobolev.PartialWaveSpace d × Phys) : H :=
  (‖p.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ (fun x => F (x, p.2)) ‖p.1‖

variable {G G' : Phys × Phys → H}

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem support_slice [NormedSpace ℝ H] (hG : HasCompactSupport G) (y : Phys) :
    HasCompactSupport fun x => G (x, y) := by
  refine HasCompactSupport.of_support_subset_isCompact (hG.image continuous_fst) fun x hx => ?_
  exact ⟨(x, y), subset_tsupport _ hx, rfl⟩

theorem Test₂.slice (hG : Test₂ G) (y : Phys) : Test fun x => G (x, y) :=
  ⟨hG.smooth.comp (contDiff_id.prodMk contDiff_const), support_slice hG.compact y⟩

theorem Test₂.dAlong (hG : Test₂ G) (e : Phys × Phys) : Test₂ (RadialLift.dAlong e G) :=
  ⟨contDiff_dAlong hG.smooth e, hG.compact.fderiv_apply ℝ e⟩

theorem Test₂.dX (hG : Test₂ G) (w : List (Fin 3)) : Test₂ (RadialLift.dX w G) :=
  ⟨contDiff_dX hG.smooth w, compact_dX hG.compact w⟩

theorem Test₂.sub (hG : Test₂ G) (hG' : Test₂ G') : Test₂ (G - G') := by
  refine ⟨hG.smooth.sub hG'.smooth, ?_⟩
  rw [sub_eq_add_neg]
  exact hG.compact.add (hG'.compact.comp_left neg_zero)

theorem Test₂.memLp (hG : Test₂ G) : MemLp G 2 volume :=
  hG.smooth.continuous.memLp_of_hasCompactSupport hG.compact

omit [CompleteSpace H] in
private theorem hardy_slice (hG : ContDiff ℝ ∞ G) (y : Phys) :
    ∀ u, hardyCartesianDerivative (fun x => G (x, y)) u = fun x => dX u G (x, y)
  | [] => rfl
  | j :: u => by
    funext x
    have h := (((contDiff_dX hG u).differentiable (by simp) (x, y)).hasFDerivAt).comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    simp only [hardyCartesianDerivative, hardy_slice hG y u]
    change fderiv ℝ ((dX u G) ∘ fun x => (x, y)) x _ = _
    rw [h.fderiv]
    rfl

omit [CompleteSpace H] in
private theorem test_hardy {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → H} (hV : Test V) :
    ∀ w, Test (hardyCartesianDerivative V w)
  | [] => hV
  | j :: w => (test_hardy hV w).partialD j

theorem test_liftSlice (hG : Test₂ G) (y : Phys) (w : List (Fin (2 * d + 3))) :
    Test fun X => liftW d α G w (X, y) :=
  test_hardy (test_radialLift d α (hG.slice y)) w

private theorem stronglyMeasurable_lift₀ {F : Phys × Phys → H} (hF : StronglyMeasurable F) :
    StronglyMeasurable (lift₀ d α F) := by
  have inner : StronglyMeasurable
      fun q : (MixedSobolev.PartialWaveSpace d × Phys) × sphere (0 : Phys) 1 =>
        Yk ⟨d, α⟩ q.2 • F (‖q.1.1‖ • (q.2 : Phys), q.1.2) :=
    (((continuous_Yk _).comp (continuous_subtype_val.comp continuous_snd)).stronglyMeasurable).smul
      (hF.comp_measurable
        (((measurable_norm.comp (measurable_fst.comp measurable_fst)).smul
          (measurable_subtype_coe.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst)))
  exact ((measurable_norm.comp measurable_fst).inv.pow_const d).stronglyMeasurable.smul
    inner.integral_prod_right'

private theorem liftW_nil_of_ne (G : Phys × Phys → H) {p : MixedSobolev.PartialWaveSpace d × Phys}
    (hp : p.1 ≠ 0) : liftW d α G [] p = lift₀ d α G p :=
  radialLift_of_ne d α hp

private theorem stronglyMeasurable_liftW (hG : Test₂ G) :
    ∀ w, StronglyMeasurable (liftW d α G w)
  | [] => by
    set e : ℕ → MixedSobolev.PartialWaveSpace d := fun n =>
      ((n:ℝ) + 1)⁻¹ • EuclideanSpace.single ⟨0, by omega⟩ (1:ℝ) with he
    have e0 : Tendsto e atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => ((n:ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [he] using h.smul_const (EuclideanSpace.single (⟨0, by omega⟩ : Fin (2 * d + 3)) (1:ℝ))
    have ne (n : ℕ) : e n ≠ 0 := by
      refine smul_ne_zero (by positivity) fun h => ?_
      have := congrArg norm h
      simp at this
    refine stronglyMeasurable_of_tendsto atTop
      (f := fun n p => lift₀ d α G (p.1 + e n, p.2)) (fun n => ?_) ?_
    · exact (stronglyMeasurable_lift₀ d α hG.smooth.continuous.stronglyMeasurable).comp_measurable
        ((measurable_fst.add_const _).prodMk measurable_snd)
    · refine tendsto_pi_nhds.2 fun p => ?_
      have cont := (test_liftSlice d α hG p.2 []).smooth.continuous
      have lim : Tendsto (fun n => p.1 + e n) atTop (𝓝 p.1) := by
        simpa using tendsto_const_nhds.add e0
      refine ((cont.tendsto p.1).comp lim).congr' ?_
      have nz : ∀ᶠ n in atTop, p.1 + e n ≠ 0 := by
        by_cases h : p.1 = 0
        · exact .of_forall fun n => by simpa [h] using ne n
        · exact lim.eventually_ne h
      filter_upwards [nz] with n hn
      exact liftW_nil_of_ne d α G (p := (p.1 + e n, p.2)) hn
  | j :: w => by
    have ih := stronglyMeasurable_liftW hG w
    set v : MixedSobolev.PartialWaveSpace d := EuclideanSpace.single j (1:ℝ) with hv
    set t : ℕ → ℝ := fun n => ((n:ℝ) + 1)⁻¹ with ht
    have t0 : Tendsto t atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
      · simpa [ht, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · exact show (0:ℝ) < t n by positivity
    refine stronglyMeasurable_of_tendsto atTop (f := fun n p =>
      (t n)⁻¹ • (liftW d α G w (p.1 + t n • v, p.2) - liftW d α G w p)) (fun n => ?_) ?_
    · exact ((ih.comp_measurable ((measurable_fst.add_const _).prodMk measurable_snd)).sub
        ih).const_smul _
    · refine tendsto_pi_nhds.2 fun p => ?_
      have diff := ((test_liftSlice d α hG p.2 w).smooth.differentiable (by simp) p.1).hasFDerivAt
      exact (diff.hasLineDerivAt v).tendsto_slope_zero_right.comp t0

private theorem radialLift_sub {g h : Phys → H} (hg : Test g) (hh : Test h) :
    radialLift d α (g - h) = radialLift d α g - radialLift d α h := by
  have gh : Test (g - h) := by
    refine ⟨hg.smooth.sub hh.smooth, ?_⟩
    rw [sub_eq_add_neg]
    exact hg.compact.add (hh.compact.comp_left neg_zero)
  have : Nontrivial (MixedSobolev.PartialWaveSpace d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  refine Continuous.ext_on (dense_compl_singleton (0 : MixedSobolev.PartialWaveSpace d))
    (contDiff_radialLift d α gh).continuous
    ((contDiff_radialLift d α hg).continuous.sub (contDiff_radialLift d α hh).continuous)
    fun X hX => ?_
  have hX' : X ≠ 0 := hX
  have int {u : Phys → H} (hu : Test u) : Integrable
      (fun σ : sphere (0 : Phys) 1 => Yk ⟨d, α⟩ σ • u (‖X‖ • (σ : Phys))) sphMeasure :=
    integrable_sphere (((continuous_Yk _).comp continuous_subtype_val).smul
      (hu.smooth.continuous.comp (by fun_prop)))
  have a : angCoeff ⟨d, α⟩ (g - h) ‖X‖ =
      angCoeff ⟨d, α⟩ g ‖X‖ - angCoeff ⟨d, α⟩ h ‖X‖ := by
    unfold angCoeff
    rw [← integral_sub (int hg) (int hh)]
    simp only [Pi.sub_apply, smul_sub]
  simp only [Pi.sub_apply, radialLift_of_ne d α hX', a, smul_sub]

omit [CompleteSpace H] in
private theorem hardy_sub {n : ℕ} {U V : EuclideanSpace ℝ (Fin n) → H} (hU : Test U)
    (hV : Test V) : ∀ w, hardyCartesianDerivative (U - V) w =
      hardyCartesianDerivative U w - hardyCartesianDerivative V w
  | [] => rfl
  | j :: w => by
    funext x
    simp only [hardyCartesianDerivative, hardy_sub hU hV w, Pi.sub_apply]
    rw [fderiv_sub ((test_hardy hU w).smooth.differentiable (by simp) x)
      ((test_hardy hV w).smooth.differentiable (by simp) x), _root_.sub_apply]

theorem liftW_sub (hG : Test₂ G) (hG' : Test₂ G') (w : List (Fin (2 * d + 3))) :
    liftW d α (G - G') w = liftW d α G w - liftW d α G' w := by
  funext p
  change _ = liftW d α G w p - liftW d α G' w p
  have e : radialLift d α (fun x => (G - G') (x, p.2)) =
      radialLift d α (fun x => G (x, p.2)) - radialLift d α (fun x => G' (x, p.2)) :=
    radialLift_sub d α (hG.slice p.2) (hG'.slice p.2)
  unfold liftW
  rw [e, hardy_sub (test_radialLift d α (hG.slice p.2)) (test_radialLift d α (hG'.slice p.2))]
  rfl

/-- The constant of the energy of order `i`. -/
def liftConst (i : ℕ) : ℝ := area d * (2 + 8 * (d:ℝ) ^ 2) * 3 ^ (i / 2)

theorem liftConst_nonneg (i : ℕ) : 0 ≤ liftConst d i :=
  mul_nonneg (mul_nonneg (area_nonneg d) (by positivity)) (by positivity)

theorem liftConst_mono {i j : ℕ} (h : i ≤ j) : liftConst d i ≤ liftConst d j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right h))
    (mul_nonneg (area_nonneg d) (by positivity))

variable [TopologicalSpace.SeparableSpace H]

private theorem integrable_sq_slices (hG : Test₂ G) (u : List (Fin 3)) :
    Integrable (fun y => ∫ x, ‖dX u G (x, y)‖ ^ 2) volume ∧
      ∫ y, ∫ x, ‖dX u G (x, y)‖ ^ 2 = ∫ z, ‖dX u G z‖ ^ 2 := by
  have h : Integrable (fun z => ‖dX u G z‖ ^ 2) (volume : Measure (Phys × Phys)) :=
    (hG.dX u).memLp.integrable_norm_pow two_ne_zero
  rw [Measure.volume_eq_prod] at h
  refine ⟨h.integral_prod_right, ?_⟩
  rw [Measure.volume_eq_prod]
  exact (integral_prod_symm _ h).symm

private theorem slice_energy (hG : Test₂ G) (i : ℕ) (y : Phys) :
    (wsum i fun w => ∫ X, ‖liftW d α G w (X, y)‖ ^ 2) ≤
      liftConst d i * wsum i fun u => ∫ x, ‖dX u G (x, y)‖ ^ 2 := by
  have h := exists_radialLift_wordEnergy d α i (hG.slice y)
  rw [wordEnergy_eq_wsum, wordEnergy_eq_wsum] at h
  simp only [hardy_slice hG.smooth] at h
  exact h

/-- Each derivative of the lift is square integrable, and the energies of one order are bounded by
those of `G`. -/
theorem memLp_liftW (hG : Test₂ G) (w : List (Fin (2 * d + 3))) :
    MemLp (liftW d α G w) 2 volume := by
  have meas := (stronglyMeasurable_liftW d α hG w).aestronglyMeasurable (μ := volume)
  refine (memLp_two_iff_integrable_sq_norm meas).2 ?_
  have m2 : AEStronglyMeasurable (fun p => ‖liftW d α G w p‖ ^ 2)
      ((volume : Measure (MixedSobolev.PartialWaveSpace d)).prod (volume : Measure Phys)) := by
    rw [← Measure.volume_eq_prod]
    exact (meas.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff' m2).2 ⟨.of_forall fun y => ?_, ?_⟩
  · exact (test_liftSlice d α hG y w).memLp.integrable_norm_pow two_ne_zero
  · have dom : Integrable (fun y => liftConst d w.length *
        wsum w.length fun u => ∫ x, ‖dX u G (x, y)‖ ^ 2) volume :=
      (integrable_wsum _ fun u _ => (integrable_sq_slices hG u).1).const_mul _
    refine dom.mono' (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
      (MeasureTheory.AEStronglyMeasurable.prod_swap (MeasureTheory.AEStronglyMeasurable.norm m2)))
      (.of_forall fun y => ?_)
    have pos : 0 ≤ ∫ X, ‖‖liftW d α G w (X, y)‖ ^ 2‖ := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg pos]
    simp only [norm_pow, norm_norm]
    exact (le_wsum w (F := fun w => ∫ X, ‖liftW d α G w (X, y)‖ ^ 2)
      fun _ => integral_nonneg fun _ => sq_nonneg _).trans (slice_energy d α hG _ y)

theorem energy_liftW (hG : Test₂ G) (i : ℕ) :
    (wsum i fun w => ∫ p, ‖liftW d α G w p‖ ^ 2) ≤
      liftConst d i * wsum i fun u => ∫ z, ‖dX u G z‖ ^ 2 := by
  have int (w : List (Fin (2 * d + 3))) : Integrable (fun p => ‖liftW d α G w p‖ ^ 2)
      ((volume : Measure (MixedSobolev.PartialWaveSpace d)).prod (volume : Measure Phys)) := by
    rw [← Measure.volume_eq_prod]
    exact (memLp_liftW d α hG w).integrable_norm_pow two_ne_zero
  have fubini (w : List (Fin (2 * d + 3))) :
      ∫ p, ‖liftW d α G w p‖ ^ 2 = ∫ y, ∫ X, ‖liftW d α G w (X, y)‖ ^ 2 := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_symm _ (int w)
  have left := integral_wsum (μ := (volume : Measure Phys)) i
    (f := fun w y => ∫ X, ‖liftW d α G w (X, y)‖ ^ 2) fun w _ => (int w).integral_prod_right
  have right := integral_wsum (μ := (volume : Measure Phys)) i
    (f := fun u y => ∫ x, ‖dX u G (x, y)‖ ^ 2) fun u _ => (integrable_sq_slices hG u).1
  simp only [fubini]
  rw [← left]
  simp only [← (integrable_sq_slices hG _).2]
  rw [← right, ← integral_const_mul]
  exact integral_mono (integrable_wsum _ fun w _ => (int w).integral_prod_right)
    ((integrable_wsum _ fun u _ => (integrable_sq_slices hG u).1).const_mul _)
    fun y => slice_energy d α hG i y

/-! ## Weak derivatives of the lift of a smooth function -/

private theorem memLp_test {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) × Phys → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport hc

private theorem weak_X (hG : Test₂ G) (w : List (Fin (2 * d + 3))) (j : Fin (2 * d + 3))
    {φ : MixedSobolev.PartialWaveSpace d × Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ p, fderiv ℝ φ p (EuclideanSpace.single j 1, 0) • liftW d α G w p =
      -∫ p, φ p • liftW d α G (j :: w) p := by
  set e : MixedSobolev.PartialWaveSpace d × Phys := (EuclideanSpace.single j 1, 0) with he
  have dc : Continuous fun p => fderiv ℝ φ p e :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun p => fderiv ℝ φ p e • liftW d α G w p)
      ((volume : Measure (MixedSobolev.PartialWaveSpace d)).prod (volume : Measure Phys)) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_smul_of_memLp (memLp_test dc (hc.fderiv_apply ℝ e)) (memLp_liftW d α hG w)
  have i2 : Integrable (fun p => φ p • liftW d α G (j :: w) p)
      ((volume : Measure (MixedSobolev.PartialWaveSpace d)).prod (volume : Measure Phys)) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_smul_of_memLp (memLp_test hφ.continuous hc) (memLp_liftW d α hG (j :: w))
  rw [Measure.volume_eq_prod, integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have slice : Test fun X => φ (X, y) := by
    refine ⟨hφ.comp (contDiff_id.prodMk contDiff_const), ?_⟩
    refine HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst) fun X hX => ?_
    exact ⟨(X, y), subset_tsupport _ hX, rfl⟩
  have U := test_liftSlice d α hG y w
  have der (X : MixedSobolev.PartialWaveSpace d) :
      fderiv ℝ (fun X => φ (X, y)) X (EuclideanSpace.single j 1) = fderiv ℝ φ (X, y) e := by
    have h := ((hφ.differentiable (by simp) (X, y)).hasFDerivAt).comp X
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) X y)
    change fderiv ℝ (φ ∘ fun X => (X, y)) X _ = _
    rw [h.fderiv]
    rfl
  have next (X : MixedSobolev.PartialWaveSpace d) :
      fderiv ℝ (fun X => liftW d α G w (X, y)) X (EuclideanSpace.single j 1) =
        liftW d α G (j :: w) (X, y) := rfl
  have A : Integrable (fun X => fderiv ℝ (fun X => φ (X, y)) X (EuclideanSpace.single j 1) •
      liftW d α G w (X, y)) volume :=
    (((slice.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      U.smooth.continuous).integrable_of_hasCompactSupport U.compact.smul_left
  have B : Integrable (fun X => φ (X, y) •
      fderiv ℝ (fun X => liftW d α G w (X, y)) X (EuclideanSpace.single j 1)) volume :=
    (slice.smooth.continuous.smul (test_liftSlice d α hG y (j :: w)).smooth.continuous)
      |>.integrable_of_hasCompactSupport slice.compact.smul_right
  have C : Integrable (fun X => φ (X, y) • liftW d α G w (X, y)) volume :=
    (slice.smooth.continuous.smul U.smooth.continuous).integrable_of_hasCompactSupport
      slice.compact.smul_right
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (v := EuclideanSpace.single j (1:ℝ)) A B C
    (fun X _ => slice.smooth.differentiable (by simp) X)
    (fun X _ => U.smooth.differentiable (by simp) X)
  simp only [der, next] at h
  exact neg_eq_iff_eq_neg.1 h.symm

private theorem weak_Y_nil (hG : Test₂ G) (j : Fin 3)
    {φ : MixedSobolev.PartialWaveSpace d × Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ p, fderiv ℝ φ p (0, EuclideanSpace.single j 1) • liftW d α G [] p =
      -∫ p, φ p • liftW d α (RadialLift.dAlong (dirY j) G) [] p := by
  set e : MixedSobolev.PartialWaveSpace d × Phys := (0, EuclideanSpace.single j 1) with he
  have hG' := hG.dAlong (dirY j)
  have dc : Continuous fun p => fderiv ℝ φ p e :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun p => fderiv ℝ φ p e • liftW d α G [] p)
      ((volume : Measure (MixedSobolev.PartialWaveSpace d)).prod (volume : Measure Phys)) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_smul_of_memLp (memLp_test dc (hc.fderiv_apply ℝ e)) (memLp_liftW d α hG [])
  have i2 : Integrable (fun p => φ p • liftW d α (RadialLift.dAlong (dirY j) G) [] p)
      ((volume : Measure (MixedSobolev.PartialWaveSpace d)).prod (volume : Measure Phys)) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_smul_of_memLp (memLp_test hφ.continuous hc) (memLp_liftW d α hG' [])
  rw [Measure.volume_eq_prod, integral_prod _ i1, integral_prod _ i2, ← integral_neg]
  have : Nontrivial (MixedSobolev.PartialWaveSpace d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  refine integral_congr_ae ?_
  have nz : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), X ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [nz] with X hX
  -- one sphere direction at a time
  set r := ‖X‖ with hr
  have pc : Continuous fun y => φ (X, y) :=
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  have ps : HasCompactSupport fun y => φ (X, y) := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd) fun y hy => ?_
    exact ⟨(X, y), subset_tsupport _ hy, rfl⟩
  have der (y : Phys) :
      fderiv ℝ (fun y => φ (X, y)) y (EuclideanSpace.single j 1) = fderiv ℝ φ (X, y) e := by
    have h := ((hφ.differentiable (by simp) (X, y)).hasFDerivAt).comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) X y)
    change fderiv ℝ (φ ∘ fun y => (X, y)) y _ = _
    rw [h.fderiv]
    rfl
  have swap {ψ : Phys → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
      {F : Phys × Phys → H} (hF : Test₂ F) :
      ∫ y, ψ y • lift₀ d α F (X, y) =
        (r⁻¹ ^ d) • ∫ σ : sphere (0 : Phys) 1,
          Yk ⟨d, α⟩ σ • (∫ y, ψ y • F (r • (σ : Phys), y)) ∂sphMeasure := by
    set f : Phys → sphere (0 : Phys) 1 → H := fun y σ =>
      ψ y • (Yk ⟨d, α⟩ σ • F (r • (σ : Phys), y)) with hf
    have cont : Continuous (Function.uncurry f) := by
      refine (hψ.comp continuous_fst).smul ?_
      exact ((continuous_Yk _).comp (continuous_subtype_val.comp continuous_snd)).smul
        (hF.smooth.continuous.comp
          ((show Continuous fun q : Phys × sphere (0 : Phys) 1 => r • (q.2 : Phys) by
            fun_prop).prodMk continuous_fst))
    have int : Integrable (Function.uncurry f)
        ((volume : Measure Phys).prod (sphMeasure : Measure (sphere (0 : Phys) 1))) := by
      refine cont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (hψc.prod (isCompact_univ (X := sphere (0 : Phys) 1))) fun q hq => ?_
      refine ⟨subset_tsupport _ ?_, mem_univ _⟩
      intro h0
      exact hq (by simp [f, Function.uncurry, h0])
    have l : ∫ y, ψ y • lift₀ d α F (X, y) = (r⁻¹ ^ d) • ∫ y, ∫ σ, f y σ ∂sphMeasure := by
      rw [← integral_smul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [lift₀, angCoeff, f, integral_smul, ← hr]
      rw [smul_comm]
    rw [l, integral_integral_swap int]
    congr 1
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [f]
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact smul_comm _ _ _
  have parts (σ : sphere (0 : Phys) 1) :
      ∫ y, fderiv ℝ φ (X, y) e • G (r • (σ : Phys), y) =
        -∫ y, φ (X, y) • RadialLift.dAlong (dirY j) G (r • (σ : Phys), y) := by
    set x := r • (σ : Phys) with hx
    have sm : ContDiff ℝ ∞ fun y => G (x, y) := hG.smooth.comp (contDiff_const.prodMk contDiff_id)
    have cs : HasCompactSupport fun y => G (x, y) := by
      refine HasCompactSupport.of_support_subset_isCompact (hG.compact.image continuous_snd)
        fun y hy => ?_
      exact ⟨(x, y), subset_tsupport _ hy, rfl⟩
    have next (y : Phys) : fderiv ℝ (fun y => G (x, y)) y (EuclideanSpace.single j 1) =
        RadialLift.dAlong (dirY j) G (x, y) := by
      have h := ((hG.smooth.differentiable (by simp) (x, y)).hasFDerivAt).comp y
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
      change fderiv ℝ (G ∘ fun y => (x, y)) y _ = _
      rw [h.fderiv]
      rfl
    have ψs : ContDiff ℝ ∞ fun y => φ (X, y) := hφ.comp (contDiff_const.prodMk contDiff_id)
    have A : Integrable (fun y => fderiv ℝ (fun y => φ (X, y)) y (EuclideanSpace.single j 1) •
        G (x, y)) volume :=
      (((ψs.continuous_fderiv (by simp)).clm_apply continuous_const).smul
        sm.continuous).integrable_of_hasCompactSupport cs.smul_left
    have B : Integrable (fun y => φ (X, y) •
        fderiv ℝ (fun y => G (x, y)) y (EuclideanSpace.single j 1)) volume :=
      (pc.smul ((sm.continuous_fderiv (by simp)).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport ps.smul_right
    have C : Integrable (fun y => φ (X, y) • G (x, y)) volume :=
      (pc.smul sm.continuous).integrable_of_hasCompactSupport ps.smul_right
    have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (v := EuclideanSpace.single j (1:ℝ)) A B C
      (fun y _ => ψs.differentiable (by simp) y) (fun y _ => sm.differentiable (by simp) y)
    simp only [der, next] at h
    exact neg_eq_iff_eq_neg.1 h.symm
  have pe : Continuous fun y => fderiv ℝ φ (X, y) e :=
    dc.comp (continuous_const.prodMk continuous_id)
  have pes : HasCompactSupport fun y => fderiv ℝ φ (X, y) e := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hc.fderiv_apply ℝ e).image continuous_snd) fun y hy => ?_
    exact ⟨(X, y), subset_tsupport _ hy, rfl⟩
  have l1 : (∫ y, fderiv ℝ φ (X, y) e • liftW d α G [] (X, y)) =
      ∫ y, fderiv ℝ φ (X, y) e • lift₀ d α G (X, y) :=
    integral_congr_ae (.of_forall fun y => by
      dsimp only
      rw [liftW_nil_of_ne d α G (p := (X, y)) hX])
  have l2 : (∫ y, φ (X, y) • liftW d α (RadialLift.dAlong (dirY j) G) [] (X, y)) =
      ∫ y, φ (X, y) • lift₀ d α (RadialLift.dAlong (dirY j) G) (X, y) :=
    integral_congr_ae (.of_forall fun y => by
      dsimp only
      rw [liftW_nil_of_ne d α _ (p := (X, y)) hX])
  rw [l1, l2, swap pe pes hG, swap pc ps hG', ← smul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [parts, smul_neg]

/-- The derivative of `φ` in the direction `e`. -/
private def derivX (e : MixedSobolev.PartialWaveSpace d × Phys) (φ : MixedSobolev.PartialWaveSpace d × Phys → ℝ) :
    MixedSobolev.PartialWaveSpace d × Phys → ℝ := fun p => fderiv ℝ φ p e

/-- The iterated `X`-derivative of `φ` along a word of coordinates. -/
private def movedX : List (Fin (2 * d + 3)) → (MixedSobolev.PartialWaveSpace d × Phys → ℝ) →
    MixedSobolev.PartialWaveSpace d × Phys → ℝ
  | [], φ => φ
  | j :: w, φ => movedX w (derivX d (EuclideanSpace.single j 1, 0) φ)

private theorem test_derivX {φ : MixedSobolev.PartialWaveSpace d × Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (e : MixedSobolev.PartialWaveSpace d × Phys) :
    ContDiff ℝ ∞ (derivX d e φ) ∧ HasCompactSupport (derivX d e φ) :=
  ⟨(hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hc.fderiv_apply ℝ e⟩

private theorem test_movedX : ∀ (w : List (Fin (2 * d + 3))) {φ}, ContDiff ℝ ∞ φ →
    HasCompactSupport φ → ContDiff ℝ ∞ (movedX d w φ) ∧ HasCompactSupport (movedX d w φ)
  | [], _, hφ, hc => ⟨hφ, hc⟩
  | _ :: w, _, hφ, hc =>
    test_movedX w (test_derivX d hφ hc _).1 (test_derivX d hφ hc _).2

private theorem move (hG : Test₂ G) : ∀ (w : List (Fin (2 * d + 3))) {φ}, ContDiff ℝ ∞ φ →
    HasCompactSupport φ → ∫ p, φ p • liftW d α G w p =
      (-1 : ℝ) ^ w.length • ∫ p, movedX d w φ p • liftW d α G [] p
  | [], _, _, _ => by simp [movedX]
  | j :: w, φ, hφ, hc => by
    have h := weak_X d α hG w j hφ hc
    have next := move hG w (test_derivX d hφ hc (EuclideanSpace.single j 1, 0)).1
      (test_derivX d hφ hc (EuclideanSpace.single j 1, 0)).2
    have h' : ∫ p, φ p • liftW d α G (j :: w) p =
        -∫ p, derivX d (EuclideanSpace.single j 1, 0) φ p • liftW d α G w p :=
      neg_eq_iff_eq_neg.1 h.symm
    rw [h', next, movedX, List.length_cons, pow_succ, mul_neg_one, neg_smul]

private theorem derivX_comm {φ : MixedSobolev.PartialWaveSpace d × Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a b : MixedSobolev.PartialWaveSpace d × Phys) : derivX d a (derivX d b φ) = derivX d b (derivX d a φ) := by
  funext p
  have key (u v : MixedSobolev.PartialWaveSpace d × Phys) :
      derivX d u (derivX d v φ) p = fderiv ℝ (fderiv ℝ φ) p u v := by
    have diff : DifferentiableAt ℝ (fderiv ℝ φ) p :=
      ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
    change fderiv ℝ (fun q => fderiv ℝ φ q v) p u = _
    rw [fderiv_clm_apply diff (differentiableAt_const v)]
    simp
  rw [key, key]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq a b

private theorem movedX_comm (e : MixedSobolev.PartialWaveSpace d × Phys) :
    ∀ (w : List (Fin (2 * d + 3))) {φ}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      movedX d w (derivX d e φ) = derivX d e (movedX d w φ)
  | [], _, _, _ => rfl
  | j :: w, φ, hφ, hc => by
    have t := test_derivX d hφ hc (EuclideanSpace.single j 1, 0)
    change movedX d w (derivX d _ (derivX d e φ)) = derivX d e (movedX d w (derivX d _ φ))
    rw [derivX_comm d hφ, movedX_comm e w t.1 t.2]

private theorem weak_Y (hG : Test₂ G) (w : List (Fin (2 * d + 3))) (j : Fin 3)
    {φ : MixedSobolev.PartialWaveSpace d × Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ p, fderiv ℝ φ p (0, EuclideanSpace.single j 1) • liftW d α G w p =
      -∫ p, φ p • liftW d α (RadialLift.dAlong (dirY j) G) w p := by
  set e : MixedSobolev.PartialWaveSpace d × Phys := (0, EuclideanSpace.single j 1) with he
  have t := test_derivX d hφ hc e
  have m := test_movedX d w hφ hc
  change ∫ p, derivX d e φ p • liftW d α G w p = _
  rw [move d α hG w t.1 t.2, movedX_comm d e w hφ hc, move d α (hG.dAlong _) w hφ hc, ← smul_neg]
  congr 1
  exact weak_Y_nil d α hG j m.1 m.2

/-! ## The lift of a square integrable function -/

omit [TopologicalSpace.SeparableSpace H] in
private theorem lift₀_congr {J F : Phys × Phys → H} (h : J =ᵐ[volume] F) :
    lift₀ d α J =ᵐ[volume] lift₀ d α F := by
  obtain ⟨N, sub, meas, null⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  set S : Set ((MixedSobolev.PartialWaveSpace d × Phys) × sphere (0 : Phys) 1) :=
    {q | (‖q.1.1‖ • (q.2 : Phys), q.1.2) ∈ N} with hS
  have mS : MeasurableSet S :=
    (((measurable_norm.comp (measurable_fst.comp measurable_fst)).smul
      (measurable_subtype_coe.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)) meas
  set E : Set (MixedSobolev.PartialWaveSpace d × Phys) := {p | sphMeasure (Prod.mk p ⁻¹' S) = 0} with hE
  have mE : MeasurableSet E := measurable_measure_prodMk_left mS (measurableSet_singleton 0)
  have full : ∀ᵐ p ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), p ∈ E := by
    have swapped : ∀ᵐ q ∂((volume : Measure Phys).prod (volume : Measure (MixedSobolev.PartialWaveSpace d))),
        (q.2, q.1) ∈ E := by
      refine (Measure.ae_prod_iff_ae_ae (measurable_swap mE)).2 ?_
      have nN : ∀ᵐ q ∂((volume : Measure Phys).prod (volume : Measure Phys)), (q.2, q.1) ∉ N := by
        have : ∀ᵐ z ∂((volume : Measure Phys).prod (volume : Measure Phys)), z ∉ N := by
          rw [← Measure.volume_eq_prod]
          exact measure_eq_zero_iff_ae_notMem.1 null
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae this
      filter_upwards [Measure.ae_ae_of_ae_prod nN] with y hy
      refine LiftRegularity.ae_norm_of_ae_radius d (P := fun r => sphMeasure {σ : sphere (0 : Phys) 1 |
        (r • (σ : Phys), y) ∈ N} = 0) ?_
      filter_upwards [ae_sphere_of_ae hy] with r hr
      exact measure_eq_zero_iff_ae_notMem.2 hr
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure (MixedSobolev.PartialWaveSpace d)))
      (ν := (volume : Measure Phys))).quasiMeasurePreserving.ae swapped
  filter_upwards [full] with p hp
  unfold lift₀ angCoeff
  congr 1
  have out : ∀ᵐ σ ∂sphMeasure, (‖p.1‖ • ((σ : sphere (0 : Phys) 1) : Phys), p.2) ∉ N :=
    measure_eq_zero_iff_ae_notMem.1 hp
  refine integral_congr_ae (out.mono fun σ hω => ?_)
  have eq : J (‖p.1‖ • (σ : Phys), p.2) = F (‖p.1‖ • (σ : Phys), p.2) :=
    by_contra fun ne => hω (sub ne)
  simp only [eq]

omit [TopologicalSpace.SeparableSpace H] in
/-- The lift is a bounded operator on `L²`, one slice at a time. -/
private theorem lintegral_lift₀_sub_le {F : Phys × Phys → H} (hG : StronglyMeasurable G)
    (hF : StronglyMeasurable F) (y : Phys) (finG : ∫⁻ x, ‖G (x, y)‖ₑ ^ 2 < (⊤ : ℝ≥0∞))
    (fin : ∫⁻ x, ‖F (x, y)‖ₑ ^ 2 < (⊤ : ℝ≥0∞)) :
    ∫⁻ X, ‖lift₀ d α G (X, y) - lift₀ d α F (X, y)‖ₑ ^ 2 ≤
      partialWaveArea d * ∫⁻ x, ‖G (x, y) - F (x, y)‖ₑ ^ 2 := by
  have Fm : StronglyMeasurable fun x => F (x, y) := hF.comp_measurable measurable_prodMk_right
  have Gm : StronglyMeasurable fun x => G (x, y) := hG.comp_measurable measurable_prodMk_right
  set h : Phys → H := fun x => G (x, y) - F (x, y) with hh
  have hm : StronglyMeasurable h := Gm.sub Fm
  have hfin : ∫⁻ x, ‖h x‖ₑ ^ 2 < (⊤ : ℝ≥0∞) := by
    have F2 : MemLp (fun x => F (x, y)) 2 volume :=
      (memLp_two_iff_lintegral Fm.aestronglyMeasurable).2 fin
    have G2 : MemLp (fun x => G (x, y)) 2 volume :=
      (memLp_two_iff_lintegral Gm.aestronglyMeasurable).2 finG
    exact (memLp_two_iff_lintegral hm.aestronglyMeasurable).1 (G2.sub F2)
  set D : ℝ → ℝ≥0∞ := fun r => ‖(r⁻¹ ^ d) • (angCoeff ⟨d, α⟩ (fun x => G (x, y)) r -
    angCoeff ⟨d, α⟩ (fun x => F (x, y)) r)‖ₑ ^ 2 with hD
  have Dm : Measurable D :=
    ((measurable_id.inv.pow_const d).stronglyMeasurable.smul
      ((stronglyMeasurable_angCoeff _ Gm).sub (stronglyMeasurable_angCoeff _ Fm))).eNorm.pow_const 2
  have e : (∫⁻ X, ‖lift₀ d α G (X, y) - lift₀ d α F (X, y)‖ₑ ^ 2) =
      ∫⁻ X : MixedSobolev.PartialWaveSpace d, D ‖X‖ := by
    refine lintegral_congr fun X => ?_
    simp only [lift₀, hD, smul_sub]
  have polar : (∫⁻ x, ‖h x‖ₑ ^ 2) = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
      ∫⁻ σ : sphere (0 : Phys) 1, ‖h (r • (σ : Phys))‖ₑ ^ 2 ∂sphMeasure :=
    lintegral_polar_radial (hm.eNorm.pow_const 2)
  change _ ≤ partialWaveArea d * ∫⁻ x, ‖h x‖ₑ ^ 2
  rw [e, partialWave_lintegral_radial d Dm, polar]
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  have Fs := ae_memLp_sphereSlice Fm fin
  have hs := ae_memLp_sphereSlice hm hfin
  have Gs := ae_memLp_sphereSlice Gm finG
  filter_upwards [Fs, Gs, hs, ae_restrict_mem measurableSet_Ioi] with r hF2 hG2 hh2 hr
  have r0 : 0 < r := hr
  have intF : Integrable (fun σ : sphere (0 : Phys) 1 => F (r • (σ : Phys), y)) sphMeasure :=
    hF2.integrable one_le_two
  have intG : Integrable (fun σ : sphere (0 : Phys) 1 => G (r • (σ : Phys), y)) sphMeasure :=
    hG2.integrable one_le_two
  have diff : angCoeff ⟨d, α⟩ (fun x => G (x, y)) r - angCoeff ⟨d, α⟩ (fun x => F (x, y)) r =
      ∫ σ, Yk ⟨d, α⟩ σ • h (r • (σ : Phys)) ∂sphMeasure := by
    unfold angCoeff
    rw [← integral_sub (integrable_Yk_smul _ intG) (integrable_Yk_smul _ intF)]
    simp only [hh, smul_sub]
  have bessel : ‖∫ σ, Yk ⟨d, α⟩ σ • h (r • (σ : Phys)) ∂sphMeasure‖ₑ ^ 2 ≤
      ∫⁻ σ : sphere (0 : Phys) 1, ‖h (r • (σ : Phys))‖ₑ ^ 2 ∂sphMeasure := by
    have b := bessel_sphere {⟨d, α⟩} hh2
    rw [Finset.sum_singleton, norm_toLp_sq] at b
    have conv : (∫⁻ σ : sphere (0 : Phys) 1, ‖h (r • (σ : Phys))‖ₑ ^ 2 ∂sphMeasure) =
        ENNReal.ofReal (∫ σ : sphere (0 : Phys) 1, ‖h (r • (σ : Phys))‖ ^ 2 ∂sphMeasure) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hh2.integrable_norm_pow two_ne_zero)
        (.of_forall fun _ => sq_nonneg _)]
      exact lintegral_congr fun σ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [conv, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal b
  have weight : ENNReal.ofReal (r ^ (2 * d + 2)) * ‖(r⁻¹ ^ d : ℝ)‖ₑ ^ 2 =
      ENNReal.ofReal (r ^ 2) := by
    rw [Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [inv_pow, inv_pow, ← pow_mul, pow_add, mul_comm d 2]
    field_simp
  change ENNReal.ofReal (r ^ (2 * d + 2)) * D r ≤ _
  simp only [hD, diff, eNorm_smul, mul_pow]
  rw [← mul_assoc, weight]
  exact mul_le_mul_right bessel _

omit [TopologicalSpace.SeparableSpace H] in
theorem eLpNorm_two_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → H}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [TopologicalSpace.SeparableSpace H] in
private theorem eLpNorm_lift₀_sub_le {F : Phys × Phys → H} (hG : StronglyMeasurable G)
    (G2 : MemLp G 2 volume) (hF : StronglyMeasurable F) (F2 : MemLp F 2 volume) :
    eLpNorm (lift₀ d α G - lift₀ d α F) 2 volume ^ 2 ≤
      partialWaveArea d * eLpNorm (G - F) 2 volume ^ 2 := by
  have m := (stronglyMeasurable_lift₀ d α hG).sub (stronglyMeasurable_lift₀ d α hF)
  have mGF : StronglyMeasurable (G - F) := hG.sub hF
  rw [eLpNorm_two_pow m.aestronglyMeasurable, eLpNorm_two_pow mGF.aestronglyMeasurable,
    Measure.volume_eq_prod, Measure.volume_eq_prod,
    lintegral_prod_symm (f := fun p => ‖(lift₀ d α G - lift₀ d α F) p‖ₑ ^ 2)
      (m.eNorm.pow_const 2).aemeasurable,
    lintegral_prod_symm (f := fun p => ‖(G - F) p‖ₑ ^ 2) (mGF.eNorm.pow_const 2).aemeasurable,
    ← lintegral_const_mul' _ _ (partialWaveArea_ne_top d)]
  refine lintegral_mono_ae ?_
  have slices {K : Phys × Phys → H} (hK : StronglyMeasurable K) (K2 : MemLp K 2 volume) :
      ∀ᵐ y ∂(volume : Measure Phys), ∫⁻ x, ‖K (x, y)‖ₑ ^ 2 < (⊤ : ℝ≥0∞) := by
    have total := (memLp_two_iff_lintegral K2.aestronglyMeasurable).1 K2
    rw [Measure.volume_eq_prod,
      lintegral_prod_symm (f := fun z => ‖K z‖ₑ ^ 2) (hK.eNorm.pow_const 2).aemeasurable]
      at total
    exact ae_lt_top (hK.eNorm.pow_const 2).lintegral_prod_left' total.ne
  filter_upwards [slices hG G2, slices hF F2] with y hyG hy
  exact lintegral_lift₀_sub_le d α hG hF y hyG hy

omit [TopologicalSpace.SeparableSpace H] in
private theorem memLp_lift₀ {f : Phys × Phys → H} (f2 : MemLp f 2 volume) :
    MemLp (lift₀ d α f) 2 volume := by
  set F := f2.aestronglyMeasurable.mk f with hF
  have Fm : StronglyMeasurable F := f2.aestronglyMeasurable.stronglyMeasurable_mk
  have fF : f =ᵐ[volume] F := f2.aestronglyMeasurable.ae_eq_mk
  have F2 : MemLp F 2 volume := f2.ae_eq fF
  refine MemLp.ae_eq (lift₀_congr d α fF).symm ?_
  have h := eLpNorm_lift₀_sub_le d α (G := 0) stronglyMeasurable_const MemLp.zero Fm F2
  have z : lift₀ d α (0 : Phys × Phys → H) = 0 := by
    funext p
    simp [lift₀, angCoeff]
  rw [z, zero_sub, zero_sub, eLpNorm_neg, eLpNorm_neg] at h
  change eLpNorm (lift₀ d α F) 2 volume < (⊤ : ℝ≥0∞)
  have fin : partialWaveArea d * eLpNorm F 2 volume ^ 2 < (⊤ : ℝ≥0∞) :=
    ENNReal.mul_lt_top (partialWaveArea_ne_top d).lt_top (ENNReal.pow_lt_top F2.eLpNorm_lt_top)
  exact (ENNReal.pow_lt_top_iff.1 (h.trans_lt fin)).resolve_right two_ne_zero

/-- The lift is continuous on `L²`. -/
private theorem tendsto_lift₀ {f : Phys × Phys → H} (f2 : MemLp f 2 volume)
    {g : ℕ → Phys × Phys → H} (g2 : ∀ k, MemLp (g k) 2 volume)
    (h : Tendsto (fun k => eLpNorm (g k - f) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (lift₀ d α (g k) - lift₀ d α f) 2 volume) atTop (𝓝 0) := by
  set F := f2.aestronglyMeasurable.mk f with hF
  have Fm : StronglyMeasurable F := f2.aestronglyMeasurable.stronglyMeasurable_mk
  have fF : f =ᵐ[volume] F := f2.aestronglyMeasurable.ae_eq_mk
  have F2 : MemLp F 2 volume := f2.ae_eq fF
  have toF : Tendsto (fun k => eLpNorm (g k - f) 2 volume) atTop (𝓝 0) := h
  have sqlim : Tendsto (fun k => partialWaveArea d * eLpNorm (g k - f) 2 volume ^ 2)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := partialWaveArea d)
      ((ENNReal.continuous_pow 2).tendsto 0 |>.comp toF) (Or.inr (partialWaveArea_ne_top d))
    simpa using h
  have sq : Tendsto (fun k => eLpNorm (lift₀ d α (g k) - lift₀ d α f) 2 volume ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds sqlim
      (fun _ => zero_le) fun k => ?_
    set G := (g2 k).aestronglyMeasurable.mk (g k) with hG
    have Gm : StronglyMeasurable G := (g2 k).aestronglyMeasurable.stronglyMeasurable_mk
    have gG : g k =ᵐ[volume] G := (g2 k).aestronglyMeasurable.ae_eq_mk
    have G2 : MemLp G 2 volume := (g2 k).ae_eq gG
    rw [eLpNorm_congr_ae ((lift₀_congr d α gG).sub (lift₀_congr d α fF)),
      eLpNorm_congr_ae (gG.sub fF)]
    exact eLpNorm_lift₀_sub_le d α Gm G2 Fm F2
  have root := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto 0 |>.comp sq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at root
  refine root.congr fun k => ?_
  rw [Function.comp_apply, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-! ## The lift of a jet -/

omit [TopologicalSpace.SeparableSpace H] in
private theorem test_approx {f : Phys × Phys → H} (hf : MemLp f 2 volume) (k : ℕ) :
    Test₂ (approx k f) := ⟨contDiff_approx k hf, compact_approx k f⟩

omit [TopologicalSpace.SeparableSpace H] in
private theorem tendsto_integral_sq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → H} (hf : ∀ k, MemLp (f k) 2 μ)
    (h : Tendsto (fun k => eLpNorm (f k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖f k x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_sq_of_eLpNorm (g := 0) hf MemLp.zero (by simpa using h)
  simpa using this

omit [TopologicalSpace.SeparableSpace H] in
private theorem coordinate_identity {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (D : (Fin n → ℝ) → Ω → ℝ) (φ : Ω → ℝ) (f : Ω → H) (g : Fin n → Ω → H) (v : Fin n → ℝ)
    (D1 : Fin n → Ω → ℝ) (lin : ∀ x, D v x = ∑ j, v j * D1 j x)
    (intf : ∀ j, Integrable (fun x => D1 j x • f x) μ)
    (intg : ∀ j, Integrable (fun x => φ x • g j x) μ)
    (h : ∀ j, ∫ x, D1 j x • f x ∂μ = -∫ x, φ x • g j x ∂μ) :
    ∫ x, D v x • f x ∂μ = -∫ x, φ x • ∑ j, v j • g j x ∂μ := by
  have l (x : Ω) : D v x • f x = ∑ j, v j • (D1 j x • f x) := by
    simp only [lin, Finset.sum_smul, smul_smul]
  have r (x : Ω) : φ x • ∑ j, v j • g j x = ∑ j, v j • (φ x • g j x) := by
    simp only [Finset.smul_sum, smul_comm (φ x)]
  simp only [l, r]
  rw [integral_finsetSum _ fun j _ => ?_, integral_finsetSum _ fun j _ => ?_,
    ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun j _ => by rw [integral_smul, integral_smul, h j, smul_neg]
  · exact (intg j).smul (v j)
  · exact (intf j).smul (v j)

/-! ## The derivatives of the lift of a smooth function -/

omit [TopologicalSpace.SeparableSpace H] in
/-- The lift takes `∂_r - d / r` to the radial derivative. -/
private theorem radial_liftW (hG : Test₂ G) {p : MixedSobolev.PartialWaveSpace d × Phys} (hp : p.1 ≠ 0) :
    ∑ j, (p.1 j / ‖p.1‖) • liftW d α G [j] p =
      lift₀ d α (fun z => ∑ k, (z.1 k / ‖z.1‖) • RadialLift.dAlong (dirX k) G z) p -
        (d / ‖p.1‖) • lift₀ d α G p := by
  obtain ⟨X, y⟩ := p
  replace hp : X ≠ 0 := hp
  set g : Phys → H := fun x => G (x, y) with hg'
  have hg : Test g := hG.slice y
  set r : ℝ := ‖X‖ with hr'
  have hr : 0 < r := norm_pos_iff.2 hp
  set u : MixedSobolev.PartialWaveSpace d := r⁻¹ • X with hu'
  have hu : ‖u‖ = 1 := by
    rw [hu', norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← hr', inv_mul_cancel₀ hr.ne']
  have ru : r • u = X := by rw [hu', smul_inv_smul₀ hr.ne']
  set f : MixedSobolev.PartialWaveSpace d → H := radialLift d α g with hf'
  have hf : Differentiable ℝ f := (test_radialLift d α hg).smooth.differentiable (by simp)
  have lhs : ∑ j, (X j / r) • liftW d α G [j] (X, y) = fderiv ℝ f X u := by
    have expand : u = ∑ j, (X j / r) • EuclideanSpace.single j (1:ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (2 * d + 3)) ℝ).sum_repr u]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
      congr 1
      rw [hu', PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [expand, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  have line : HasDerivAt (fun t : ℝ => f (t • u)) (fderiv ℝ f X u) r := by
    have inner : HasDerivAt (fun t : ℝ => t • u) u r := by
      simpa using (hasDerivAt_id r).smul_const u
    have outer : HasFDerivAt f (fderiv ℝ f X) (r • u) := by
      rw [ru]
      exact (hf X).hasFDerivAt
    exact outer.comp_hasDerivAt r inner
  have coeff : HasDerivAt (angCoeff ⟨d, α⟩ g) (coeffDeriv ⟨d, α⟩ g 1 r) r := by
    have h := hasDerivAt_coeffDeriv ⟨d, α⟩ hg 0 r
    rwa [coeffDeriv_zero] at h
  have power : HasDerivAt (fun t : ℝ => t⁻¹ ^ d) (-(d / r) * r⁻¹ ^ d) r := by
    refine ((hasDerivAt_inv hr.ne').pow d).congr_deriv ?_
    cases d with
    | zero => simp
    | succ n =>
      have e : (r ^ 2)⁻¹ = r⁻¹ * r⁻¹ := by rw [pow_two, mul_inv]
      rw [Nat.add_sub_cancel, e, pow_succ, div_eq_mul_inv]
      ring
  have other : HasDerivAt (fun t : ℝ => f (t • u))
      (r⁻¹ ^ d • coeffDeriv ⟨d, α⟩ g 1 r + (-(d / r) * r⁻¹ ^ d) • angCoeff ⟨d, α⟩ g r) r := by
    refine (power.smul coeff).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with t ht
    have nt : ‖t • u‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.le]
    have ne : t • u ≠ 0 := by
      rw [← norm_ne_zero_iff, nt]
      exact ht.ne'
    change radialLift d α g (t • u) = t⁻¹ ^ d • angCoeff ⟨d, α⟩ g t
    rw [radialLift_of_ne d α ne, nt]
  have deriv1 : angCoeff ⟨d, α⟩ (fun x => ∑ k, (x k / ‖x‖) •
      RadialLift.dAlong (dirX k) G (x, y)) r = coeffDeriv ⟨d, α⟩ g 1 r := by
    unfold angCoeff coeffDeriv
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have nσ : ‖r • (σ : Phys)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere σ, mul_one, Real.norm_of_nonneg hr.le]
    have comp (k : Fin 3) : (r • (σ : Phys)) k / r = (σ : Phys) k := by
      rw [PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hr.ne']
    have partials (k : Fin 3) (x : Phys) :
        RadialLift.dAlong (dirX k) G (x, y) = partialD k g x :=
      (congrFun (hardy_slice hG.smooth y [k]) x).symm
    have expand : fderiv ℝ g (r • (σ : Phys)) (σ : Phys) =
        ∑ k : Fin 3, (σ : Phys) k • partialD k g (r • (σ : Phys)) := by
      conv_lhs => arg 2; rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (σ : Phys)]
      simp [partialD, map_sum, map_smul]
    simp only [iteratedFDeriv_one_apply, nσ, comp, partials, expand]
  change _ = (r⁻¹ ^ d) • angCoeff ⟨d, α⟩ (fun x => ∑ k, (x k / ‖x‖) •
    RadialLift.dAlong (dirX k) G (x, y)) r - (d / r) • (r⁻¹ ^ d) • angCoeff ⟨d, α⟩ g r
  rw [lhs, line.unique other, deriv1, smul_smul, neg_mul, neg_smul, ← sub_eq_add_neg]

omit [TopologicalSpace.SeparableSpace H] in
/-- The lift commutes with the Laplacian. -/
private theorem lap_liftW (hG : Test₂ G) {p : MixedSobolev.PartialWaveSpace d × Phys} (hp : p.1 ≠ 0) :
    ∑ j, liftW d α G [j, j] p =
      lift₀ d α (fun z => ∑ k, dX [k, k] G z) p := by
  have hg := hG.slice p.2
  have e : lap (fun x => G (x, p.2)) = fun x => ∑ k, dX [k, k] G (x, p.2) := by
    funext x
    exact Finset.sum_congr rfl fun k _ => congrFun (hardy_slice hG.smooth p.2 [k, k]) x
  change lap (radialLift d α fun x => G (x, p.2)) p.1 = _
  rw [lap_radialLift d α hg, e, radialLift_of_ne d α hp]
  rfl

omit [TopologicalSpace.SeparableSpace H] in
private theorem ae_fst_ne : ∀ᵐ p ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), p.1 ≠ 0 := by
  have : Nontrivial (MixedSobolev.PartialWaveSpace d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [Measure.volume_eq_prod]
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun X => X ≠ 0) ?_
  rw [ae_iff]
  simp

omit [TopologicalSpace.SeparableSpace H] in
/-- On the sphere of radius `r` the factor `d / |x|` is the constant `d / r`. -/
private theorem lift₀_sub_radial {A B : Phys × Phys → H} (hA : MemLp A 2 volume)
    (hB : MemLp B 2 volume) : ∀ᵐ p ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      lift₀ d α (fun z => A z - (d / ‖z.1‖) • B z) p =
        lift₀ d α A p - (d / ‖p.1‖) • lift₀ d α B p := by
  obtain ⟨A', Am, AA⟩ : ∃ A' : Phys × Phys → H, StronglyMeasurable A' ∧ A =ᵐ[volume] A' :=
    ⟨_, hA.aestronglyMeasurable.stronglyMeasurable_mk, hA.aestronglyMeasurable.ae_eq_mk⟩
  obtain ⟨B', Bm, BB⟩ : ∃ B' : Phys × Phys → H, StronglyMeasurable B' ∧ B =ᵐ[volume] B' :=
    ⟨_, hB.aestronglyMeasurable.stronglyMeasurable_mk, hB.aestronglyMeasurable.ae_eq_mk⟩
  have slices {K : Phys × Phys → H} (hK : StronglyMeasurable K) (K2 : MemLp K 2 volume) :
      ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        Integrable (fun σ : sphere (0 : Phys) 1 => K (r • (σ : Phys), y)) sphMeasure := by
    have total := (memLp_two_iff_lintegral K2.aestronglyMeasurable).1 K2
    rw [Measure.volume_eq_prod,
      lintegral_prod_symm (f := fun z => ‖K z‖ₑ ^ 2) (hK.eNorm.pow_const 2).aemeasurable]
      at total
    filter_upwards [ae_lt_top (hK.eNorm.pow_const 2).lintegral_prod_left' total.ne] with y hy
    have Ks : StronglyMeasurable fun x => K (x, y) := hK.comp_measurable measurable_prodMk_right
    exact (ae_memLp_sphereSlice Ks hy).mono fun r hr => hr.integrable one_le_two
  have good : ∀ᵐ p ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      Integrable (fun σ : sphere (0 : Phys) 1 => A' (‖p.1‖ • (σ : Phys), p.2)) sphMeasure ∧
        Integrable (fun σ : sphere (0 : Phys) 1 => B' (‖p.1‖ • (σ : Phys), p.2)) sphMeasure := by
    have meas {K : Phys × Phys → H} (hK : StronglyMeasurable K) :
        MeasurableSet {p : MixedSobolev.PartialWaveSpace d × Phys |
          Integrable (fun σ : sphere (0 : Phys) 1 => K (‖p.1‖ • (σ : Phys), p.2)) sphMeasure} := by
      refine measurableSet_integrable (f := fun (p : MixedSobolev.PartialWaveSpace d × Phys)
        (σ : sphere (0 : Phys) 1) => K (‖p.1‖ • (σ : Phys), p.2)) ?_
      exact hK.comp_measurable
        (((measurable_norm.comp (measurable_fst.comp measurable_fst)).smul
          (measurable_subtype_coe.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst))
    have both := (meas Am).inter (meas Bm)
    have swapped : ∀ᵐ q ∂((volume : Measure Phys).prod (volume : Measure (MixedSobolev.PartialWaveSpace d))),
        Integrable (fun σ : sphere (0 : Phys) 1 => A' (‖q.2‖ • (σ : Phys), q.1)) sphMeasure ∧
          Integrable (fun σ : sphere (0 : Phys) 1 => B' (‖q.2‖ • (σ : Phys), q.1)) sphMeasure := by
      refine (Measure.ae_prod_iff_ae_ae (measurable_swap both)).2 ?_
      filter_upwards [slices Am (hA.ae_eq AA), slices Bm (hB.ae_eq BB)] with y h1 h2
      exact LiftRegularity.ae_norm_of_ae_radius d (P := fun r =>
        Integrable (fun σ : sphere (0 : Phys) 1 => A' (r • (σ : Phys), y)) sphMeasure ∧
          Integrable (fun σ : sphere (0 : Phys) 1 => B' (r • (σ : Phys), y)) sphMeasure)
        (h1.and h2)
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure (MixedSobolev.PartialWaveSpace d)))
      (ν := (volume : Measure Phys))).quasiMeasurePreserving.ae swapped
  have diff : (fun z => A z - (d / ‖z.1‖) • B z) =ᵐ[volume]
      fun z => A' z - (d / ‖z.1‖) • B' z := by
    filter_upwards [AA, BB] with z h1 h2
    rw [h1, h2]
  filter_upwards [lift₀_congr d α diff, lift₀_congr d α AA, lift₀_congr d α BB, good,
    ae_fst_ne d] with p h1 h2 h3 h4 hp
  rw [h1, h2, h3]
  have r0 : 0 < ‖p.1‖ := norm_pos_iff.2 hp
  have split : angCoeff ⟨d, α⟩ (fun x => A' (x, p.2) - (d / ‖x‖) • B' (x, p.2)) ‖p.1‖ =
      angCoeff ⟨d, α⟩ (fun x => A' (x, p.2)) ‖p.1‖ -
        (d / ‖p.1‖) • angCoeff ⟨d, α⟩ (fun x => B' (x, p.2)) ‖p.1‖ := by
    have iA : Integrable (fun σ : sphere (0 : Phys) 1 =>
        Yk ⟨d, α⟩ σ • A' (‖p.1‖ • (σ : Phys), p.2)) sphMeasure := integrable_Yk_smul _ h4.1
    have iB : Integrable (fun σ : sphere (0 : Phys) 1 =>
        (d / ‖p.1‖ : ℝ) • Yk ⟨d, α⟩ σ • B' (‖p.1‖ • (σ : Phys), p.2)) sphMeasure :=
      Integrable.smul (d / ‖p.1‖ : ℝ) (integrable_Yk_smul ⟨d, α⟩ h4.2)
    unfold angCoeff
    rw [← integral_smul, ← integral_sub iA iB]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have nσ : ‖‖p.1‖ • (σ : Phys)‖ = ‖p.1‖ := by
      rw [norm_smul, norm_eq_of_mem_sphere σ, mul_one, norm_norm]
    simp only [nσ, smul_sub, smul_comm (Yk ⟨d, α⟩ (σ : Phys)) ((d:ℝ) / ‖p.1‖)]
  simp only [lift₀, split, smul_sub, smul_comm (‖p.1‖⁻¹ ^ d : ℝ) ((d:ℝ) / ‖p.1‖)]

omit [TopologicalSpace.SeparableSpace H] in
private theorem liftW_nil_ae (G : Phys × Phys → H) : liftW d α G [] =ᵐ[volume] lift₀ d α G :=
  (ae_fst_ne d).mono fun _ hp => liftW_nil_of_ne d α G hp

/-! ## Limits in `L²` -/

section Limits
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem ae_eq_of_two_limits {f : ℕ → Ω → H} {g h : Ω → H}
    (toG : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0))
    (toH : Tendsto (fun k => eLpNorm (f k - h) 2 μ) atTop (𝓝 0)) : g =ᵐ[μ] h := by
  have le (k : ℕ) : eLpNorm (g - h) 2 μ ≤ eLpNorm (f k - g) 2 μ + eLpNorm (f k - h) 2 μ := by
    have e : g - h = (f k - h) - (f k - g) := by abel
    rw [e, add_comm]
    exact eLpNorm_sub_le one_le_two
  have zero : eLpNorm (g - h) 2 μ = 0 := by
    have lim := toG.add toH
    rw [add_zero] at lim
    exact le_antisymm (ge_of_tendsto' lim le) zero_le
  have ae := (eLpNorm_eq_zero_iff two_ne_zero).1 zero
  filter_upwards [ae] with x hx
  exact sub_eq_zero.1 hx

variable [NormedSpace ℝ H] {ι : Type*} [Fintype ι] {c : ι → Ω → ℝ}

omit [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι] in
private theorem memLp_bounded_smul (cm : ∀ i, AEStronglyMeasurable (c i) μ)
    (bd : ∀ i x, ‖c i x‖ ≤ 1) {f : Ω → H} (hf : MemLp f 2 μ) (i : ι) :
    MemLp (fun x => c i x • f x) 2 μ :=
  hf.of_le ((cm i).smul hf.aestronglyMeasurable) (.of_forall fun x => by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bd i x))

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem tendsto_sum_smul (cm : ∀ i, AEStronglyMeasurable (c i) μ)
    (bd : ∀ i x, ‖c i x‖ ≤ 1) {f : ι → ℕ → Ω → H} {g : ι → Ω → H}
    (hf : ∀ i k, MemLp (f i k) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (h : ∀ i, Tendsto (fun k => eLpNorm (f i k - g i) 2 μ) atTop (𝓝 0)) :
    MemLp (fun x => ∑ i, c i x • g i x) 2 μ ∧
      (∀ k, MemLp (fun x => ∑ i, c i x • f i k x) 2 μ) ∧
      Tendsto (fun k => eLpNorm ((fun x => ∑ i, c i x • f i k x) - fun x => ∑ i, c i x • g i x)
        2 μ) atTop (𝓝 0) := by
  refine ⟨memLp_finsetSum _ fun i _ => memLp_bounded_smul cm bd (hg i) i,
    fun k => memLp_finsetSum _ fun i _ => memLp_bounded_smul cm bd (hf i k) i, ?_⟩
  have le (k : ℕ) : eLpNorm ((fun x => ∑ i, c i x • f i k x) - fun x => ∑ i, c i x • g i x) 2 μ
      ≤ ∑ i, eLpNorm (f i k - g i) 2 μ := by
    have e : ((fun x => ∑ i, c i x • f i k x) - fun x => ∑ i, c i x • g i x) =
        ∑ i, fun x => c i x • (f i k - g i) x := by
      funext x
      simp only [Pi.sub_apply, Finset.sum_apply, smul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine Finset.sum_le_sum fun i _ => eLpNorm_mono_ae
      (memLp_bounded_smul cm bd ((hf i k).sub (hg i)) i).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bd i x)
  have lim : Tendsto (fun k => ∑ i, eLpNorm (f i k - g i) 2 μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => h i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) le

end Limits

private theorem exists_subseq_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → H} {g : Ω → H}
    (h : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h).exists_seq_tendsto_ae

/-! ## The lifted jet -/

/-- The entries of the lifted jet: the lift itself, and the `L²` limits of the derivatives of the
lifts of the approximants. -/
private def liftJet (J : List (Fin 3) → List (Fin 3) → Phys × Phys → H)
    (w : List (Fin (2 * d + 3))) (v : List (Fin 3)) : MixedSobolev.PartialWaveSpace d × Phys → H :=
  if w = [] ∧ v = [] then lift₀ d α (J [] [])
  else l2lim volume fun k => liftW d α (approx k (J [] v)) w

private theorem tendsto_liftJet {J : List (Fin 3) → List (Fin 3) → Phys × Phys → H} {a b : ℕ}
    (hJ : IsMixedSobolevJet a b J) (w : List (Fin (2 * d + 3))) (v : List (Fin 3))
    (hw : w.length ≤ a) (hv : v.length ≤ b) : MemLp (liftJet d α J w v) 2 volume ∧
      Tendsto (fun k => eLpNorm (liftW d α (approx k (J [] v)) w - liftJet d α J w v) 2 volume)
        atTop (𝓝 0) := by
  have base (v : List (Fin 3)) (hv : v.length ≤ b) : MemLp (J [] v) 2 volume :=
    hJ.memLp [] v (Nat.zero_le _) hv
  have tG (v : List (Fin 3)) (hv : v.length ≤ b) (k : ℕ) := test_approx (base v hv) k
  have mem (k : ℕ) : MemLp (liftW d α (approx k (J [] v)) w) 2 volume :=
    memLp_liftW d α (tG v hv k) w
  by_cases h0 : w = [] ∧ v = []
  · obtain ⟨rfl, rfl⟩ := h0
    have Lq : liftJet d α J [] [] = lift₀ d α (J [] []) := by simp [liftJet]
    have J2 := base [] hv
    rw [Lq]
    refine ⟨memLp_lift₀ d α J2, ?_⟩
    have limF := tendsto_lift₀ d α J2 (fun k => (tG [] hv k).memLp)
      (tendsto_approx hJ (w := []) (v := []) (Nat.zero_le _) hv)
    exact limF.congr fun k => eLpNorm_congr_ae
      ((liftW_nil_ae d α (approx k (J [] []))).sub EventuallyEq.rfl).symm
  · set S : List (Fin (2 * d + 3)) → List (Fin 3) → ℕ → MixedSobolev.PartialWaveSpace d × Phys → H :=
      fun w v k => liftW d α (approx k (J [] v)) w with hS
    have Lq : liftJet d α J w v = l2lim volume (S w v) := ite_eq_right h0
    rw [Lq]
    -- the energies of the errors of the approximants
    set err : List (Fin 3) → List (Fin 3) → ℕ → ℝ :=
      fun u v k => ∫ z, ‖(dX u (approx k (J [] v)) - J u v) z‖ ^ 2 with herr
    have err0 (u v : List (Fin 3)) (hu : u.length ≤ a) (hv : v.length ≤ b) :
        Tendsto (err u v) atTop (𝓝 0) :=
      tendsto_integral_sq_zero (fun k => (memLp_dX_approx hJ k hv).sub (hJ.memLp u v hu hv))
        (tendsto_approx hJ hu hv)
    set b' : ℕ → ℝ := fun k => liftConst d w.length * (2 * wsum w.length fun u => err u v k)
      with hb'
    have b0 : Tendsto b' atTop (𝓝 0) := by
      have h : Tendsto (fun k => wsum w.length fun u => err u v k) atTop
          (𝓝 (wsum w.length fun _ : List (Fin 3) => (0:ℝ))) :=
        wsum_tendsto _ fun u hu => err0 u v (hu.le.trans hw) hv
      have z : (wsum w.length fun _ : List (Fin 3) => (0:ℝ)) = 0 := by
        have := wsum_const_mul (n := 3) 0 w.length fun _ => 0
        simpa using this
      rw [z] at h
      simpa [hb'] using (h.const_mul 2).const_mul (liftConst d w.length)
    refine l2lim_spec mem b0 fun m n => ?_
    have diff : S w v m - S w v n = liftW d α (approx m (J [] v) - approx n (J [] v)) w :=
      (liftW_sub d α (tG v hv m) (tG v hv n) w).symm
    rw [diff]
    have t := (tG v hv m).sub (tG v hv n)
    have one := (le_wsum w (F := fun w => ∫ p, ‖liftW d α
      (approx m (J [] v) - approx n (J [] v)) w p‖ ^ 2)
      fun _ => integral_nonneg fun _ => sq_nonneg _).trans (energy_liftW d α t w.length)
    refine one.trans ?_
    have split : b' m + b' n = liftConst d w.length *
        wsum w.length fun u => 2 * err u v m + 2 * err u v n := by
      simp only [hb', wsum_add, wsum_const_mul]
      ring
    rw [split]
    refine mul_le_mul_of_nonneg_left (wsum_mono _ fun u hu => ?_) (liftConst_nonneg d _)
    have ua : u.length ≤ a := hu.le.trans hw
    have em := (memLp_dX_approx hJ m (w := u) hv).sub (hJ.memLp u v ua hv)
    have en := (memLp_dX_approx hJ n (w := u) hv).sub (hJ.memLp u v ua hv)
    have dsub : dX u (approx m (J [] v) - approx n (J [] v)) =
        dX u (approx m (J [] v)) - dX u (approx n (J [] v)) := by
      have h := dX_add t.smooth (tG v hv n).smooth u
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    have im := (em.integrable_norm_pow two_ne_zero).const_mul 2
    have inn := (en.integrable_norm_pow two_ne_zero).const_mul 2
    simp only [herr, ← integral_const_mul]
    rw [← integral_add im inn]
    refine integral_mono ((t.dX u).memLp.integrable_norm_pow two_ne_zero) (im.add inn) fun z => ?_
    change ‖dX u (approx m (J [] v) - approx n (J [] v)) z‖ ^ 2 ≤
      2 * ‖(dX u (approx m (J [] v)) - J u v) z‖ ^ 2 +
        2 * ‖(dX u (approx n (J [] v)) - J u v) z‖ ^ 2
    have e : dX u (approx m (J [] v) - approx n (J [] v)) z =
        (dX u (approx m (J [] v)) - J u v) z - (dX u (approx n (J [] v)) - J u v) z := by
      rw [dsub]
      simp only [Pi.sub_apply]
      abel
    rw [e]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖(dX u (approx m (J [] v)) - J u v) z‖ -
      ‖(dX u (approx n (J [] v)) - J u v) z‖)]

end ThermalCrystals.Ground.RadialLift

namespace ThermalCrystals.Ground

open RadialLift

attribute [local instance] InnerProductSpace.complexToReal

/-- **The radial lift** of one angular coefficient of a mixed jet. It commutes with the
derivatives in the second tag and with the Laplacian, and it takes `∂_r - d / r` to the radial
derivative. -/
theorem exists_radial_lift (d : ℕ) (α : Fin (2 * d + 1)) :
    ∃ C : ℕ → ℕ → ℝ, (∀ a b, 0 ≤ C a b) ∧ ∀ {H : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      (J : List (Fin 3) → List (Fin 3) → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → H),
      ∃ L : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H,
        (∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), L [] [] z =
          (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ (fun x => J [] [] (x, z.2)) ‖z.1‖) ∧
        (∀ a b, IsMixedSobolevJet a b J → IsMixedSobolevJet a b L ∧
          mixedJetNormSq L a b ≤ C a b * mixedJetNormSq J a b) ∧
        (∀ b v, IsMixedSobolevJet 0 b J → v.length ≤ b →
          ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), L [] v z =
            (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ (fun x => J [] v (x, z.2)) ‖z.1‖) ∧
        (IsMixedSobolevJet 1 0 J → ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
          ∑ j, (z.1 j / ‖z.1‖) • L [j] [] z = (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩
            (fun x => ∑ k, (x k / ‖x‖) • J [k] [] (x, z.2) - (d / ‖x‖) • J [] [] (x, z.2)) ‖z.1‖) ∧
        (IsMixedSobolevJet 2 0 J → ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
          ∑ j, L [j, j] [] z = (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩
            (fun x => ∑ k, J [k, k] [] (x, z.2)) ‖z.1‖) := by
  refine ⟨fun a _ => liftConst d a, fun a _ => liftConst_nonneg d a, ?_⟩
  intro H _ _ _ _ J
  classical
  set L : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H :=
    liftJet d α J with hL
  refine ⟨L, .of_forall fun z => by simp [hL, liftJet, lift₀], fun a b hJ => ?_,
    fun b v hJ hv => ?_, fun hJ => ?_, fun hJ => ?_⟩
  rotate_left
  · have J2 : MemLp (J [] v) 2 volume := hJ.memLp [] v le_rfl hv
    have conv := tendsto_liftJet d α hJ [] v le_rfl hv
    have tG (k : ℕ) := test_approx J2 k
    have limF := tendsto_lift₀ d α J2 (fun k => (tG k).memLp)
      (tendsto_approx hJ (w := []) (v := v) le_rfl hv)
    have other : Tendsto (fun k => eLpNorm (liftW d α (approx k (J [] v)) [] -
        lift₀ d α (J [] v)) 2 volume) atTop (𝓝 0) :=
      limF.congr fun k => eLpNorm_congr_ae
        ((liftW_nil_ae d α (approx k (J [] v))).sub EventuallyEq.rfl).symm
    exact ae_eq_of_two_limits conv.2 other
  · have J00 : MemLp (J [] []) 2 volume := hJ.memLp [] [] (Nat.zero_le _) le_rfl
    have J1 (k : Fin 3) : MemLp (J [k] []) 2 volume := hJ.memLp [k] [] le_rfl le_rfl
    have tG (n : ℕ) := test_approx J00 n
    set G : ℕ → Phys × Phys → H := fun n => approx n (J [] []) with hG
    -- the unit direction in the first variable
    have cm (j : Fin (2 * d + 3)) : AEStronglyMeasurable
        (fun p : MixedSobolev.PartialWaveSpace d × Phys => p.1 j / ‖p.1‖) volume :=
      ((show Measurable fun p : MixedSobolev.PartialWaveSpace d × Phys => p.1 j by fun_prop).div
        measurable_fst.norm).aestronglyMeasurable
    have bd (j : Fin (2 * d + 3)) (p : MixedSobolev.PartialWaveSpace d × Phys) : ‖p.1 j / ‖p.1‖‖ ≤ 1 := by
      rw [norm_div, norm_norm]
      exact div_le_one_of_le₀ (PiLp.norm_apply_le p.1 j) (norm_nonneg _)
    have cm3 (k : Fin 3) : AEStronglyMeasurable
        (fun z : Phys × Phys => z.1 k / ‖z.1‖) volume :=
      ((show Measurable fun z : Phys × Phys => z.1 k by fun_prop).div
        measurable_fst.norm).aestronglyMeasurable
    have bd3 (k : Fin 3) (z : Phys × Phys) : ‖z.1 k / ‖z.1‖‖ ≤ 1 := by
      rw [norm_div, norm_norm]
      exact div_le_one_of_le₀ (PiLp.norm_apply_le z.1 k) (norm_nonneg _)
    obtain ⟨Lm, Sm, Sto⟩ := tendsto_sum_smul cm bd
      (f := fun j n => liftW d α (G n) [j]) (g := fun j => L [j] [])
      (fun j n => memLp_liftW d α (tG n) [j])
      (fun j => (tendsto_liftJet d α hJ [j] [] le_rfl le_rfl).1)
      (fun j => (tendsto_liftJet d α hJ [j] [] le_rfl le_rfl).2)
    obtain ⟨Rm, RGm, Rto⟩ := tendsto_sum_smul cm3 bd3
      (f := fun k n => RadialLift.dAlong (dirX k) (G n)) (g := fun k => J [k] [])
      (fun k n => ((tG n).dAlong (dirX k)).memLp) J1
      (fun k => tendsto_approx hJ (w := [k]) (v := []) le_rfl le_rfl)
    set R : Phys × Phys → H := fun z => ∑ k, (z.1 k / ‖z.1‖) • J [k] [] z with hR
    set RG : ℕ → Phys × Phys → H := fun n z =>
      ∑ k, (z.1 k / ‖z.1‖) • RadialLift.dAlong (dirX k) (G n) z with hRG
    have Rlift := tendsto_lift₀ d α Rm RGm Rto
    have zlift := tendsto_lift₀ d α J00 (fun n => (tG n).memLp)
      (tendsto_approx hJ (w := []) (v := []) (Nat.zero_le _) le_rfl)
    -- the difference of the radial derivative and the lift of the radial derivative
    set U : ℕ → MixedSobolev.PartialWaveSpace d × Phys → H := fun n p =>
      (∑ j, (p.1 j / ‖p.1‖) • liftW d α (G n) [j] p) - lift₀ d α (RG n) p with hU
    have Um (n : ℕ) : MemLp (U n) 2 volume := (Sm n).sub (memLp_lift₀ d α (RGm n))
    set V : MixedSobolev.PartialWaveSpace d × Phys → H := fun p =>
      (∑ j, (p.1 j / ‖p.1‖) • L [j] [] p) - lift₀ d α R p with hV
    have Vm : MemLp V 2 volume := Lm.sub (memLp_lift₀ d α Rm)
    have Uto : Tendsto (fun n => eLpNorm (U n - V) 2 volume) atTop (𝓝 0) := by
      have lim := Sto.add Rlift
      rw [add_zero] at lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
        (fun _ => zero_le) fun n => ?_
      have e : U n - V = ((fun p => ∑ j, (p.1 j / ‖p.1‖) • liftW d α (G n) [j] p) -
          fun p => ∑ j, (p.1 j / ‖p.1‖) • L [j] [] p) -
          (lift₀ d α (RG n) - lift₀ d α R) := by
        funext p
        simp only [hU, hV, Pi.sub_apply]
        abel
      rw [e]
      exact eLpNorm_sub_le one_le_two
    obtain ⟨ns, mono, hns⟩ := exists_subseq_ae zlift
    obtain ⟨ms, mono', hms⟩ := exists_subseq_ae (Uto.comp mono.tendsto_atTop)
    have point : ∀ᵐ p ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), ∀ n,
        U n p = -((d / ‖p.1‖) • lift₀ d α (G n) p) := by
      filter_upwards [ae_fst_ne d] with p hp n
      have h := radial_liftW d α (G := G n) (tG n) hp
      have e : (fun z => ∑ k, (z.1 k / ‖z.1‖) • RadialLift.dAlong (dirX k) (G n) z) = RG n := rfl
      rw [e] at h
      simp only [hU, h]
      abel
    have value : ∀ᵐ p ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
        V p = -((d / ‖p.1‖) • lift₀ d α (J [] []) p) := by
      filter_upwards [point, hns, hms] with p hp h1 h2
      have right := ((h1.comp mono'.tendsto_atTop).const_smul ((d:ℝ) / ‖p.1‖)).neg
      exact tendsto_nhds_unique h2 (right.congr fun i => (hp _).symm)
    -- assemble the right-hand side
    have split : ∀ᵐ p ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
        lift₀ d α (fun z => R z - (d / ‖z.1‖) • J [] [] z) p =
          lift₀ d α R p - (d / ‖p.1‖) • lift₀ d α (J [] []) p :=
      lift₀_sub_radial d α Rm J00
    filter_upwards [value, split] with p hv hs
    change _ = lift₀ d α (fun z => R z - (d / ‖z.1‖) • J [] [] z) p
    have e : (∑ j, (p.1 j / ‖p.1‖) • L [j] [] p) - lift₀ d α R p =
        -((d / ‖p.1‖) • lift₀ d α (J [] []) p) := hv
    rw [hs, sub_eq_add_neg (lift₀ d α R p), ← e]
    exact (add_sub_cancel _ _).symm
  · have J00 : MemLp (J [] []) 2 volume := hJ.memLp [] [] (Nat.zero_le _) le_rfl
    have J2 (k : Fin 3) : MemLp (J [k, k] []) 2 volume := hJ.memLp [k, k] [] le_rfl le_rfl
    have tG (n : ℕ) := test_approx J00 n
    set G : ℕ → Phys × Phys → H := fun n => approx n (J [] []) with hG
    have one {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) :
        AEStronglyMeasurable (fun _ : Ω => (1:ℝ)) μ := aestronglyMeasurable_const
    obtain ⟨Lm, Sm, Sto⟩ := tendsto_sum_smul (c := fun _ (_ : MixedSobolev.PartialWaveSpace d × Phys) => (1:ℝ))
      (μ := volume) (fun _ => aestronglyMeasurable_const) (fun _ _ => norm_one.le)
      (f := fun j n => liftW d α (G n) [j, j]) (g := fun j => L [j, j] [])
      (fun j n => memLp_liftW d α (tG n) [j, j])
      (fun j => (tendsto_liftJet d α hJ [j, j] [] le_rfl le_rfl).1)
      (fun j => (tendsto_liftJet d α hJ [j, j] [] le_rfl le_rfl).2)
    obtain ⟨Rm, RGm, Rto⟩ := tendsto_sum_smul (c := fun _ (_ : Phys × Phys) => (1:ℝ))
      (μ := volume) (fun _ => aestronglyMeasurable_const) (fun _ _ => norm_one.le)
      (f := fun k n => dX [k, k] (G n)) (g := fun k => J [k, k] [])
      (fun k n => ((tG n).dX [k, k]).memLp) J2
      (fun k => tendsto_approx hJ (w := [k, k]) (v := []) le_rfl le_rfl)
    simp only [one_smul] at Lm Sm Sto Rm RGm Rto
    have Rlift := tendsto_lift₀ d α Rm RGm Rto
    have other : Tendsto (fun n => eLpNorm ((fun p => ∑ j, liftW d α (G n) [j, j] p) -
        lift₀ d α fun z => ∑ k, J [k, k] [] z) 2 volume) atTop (𝓝 0) := by
      refine Rlift.congr fun n => eLpNorm_congr_ae (EventuallyEq.sub ?_ EventuallyEq.rfl)
      filter_upwards [ae_fst_ne d] with p hp
      exact (lap_liftW d α (tG n) hp).symm
    exact ae_eq_of_two_limits (μ := volume) (f := fun n p => ∑ j, liftW d α (G n) [j, j] p)
      (g := fun p => ∑ j, L [j, j] [] p) (h := lift₀ d α fun z => ∑ k, J [k, k] [] z)
      Sto other
  have base (v : List (Fin 3)) (hv : v.length ≤ b) : MemLp (J [] v) 2 volume :=
    hJ.memLp [] v (Nat.zero_le _) hv
  have tG (v : List (Fin 3)) (hv : v.length ≤ b) (k : ℕ) := test_approx (base v hv) k
  have energy0 (v : List (Fin 3)) (hv : v.length ≤ b) (u : List (Fin 3)) (hu : u.length ≤ a) :
      Tendsto (fun k => ∫ z, ‖dX u (approx k (J [] v)) z‖ ^ 2) atTop
        (𝓝 (∫ z, ‖J u v z‖ ^ 2)) :=
    tendsto_integral_sq_of_eLpNorm (fun k => memLp_dX_approx hJ k hv) (hJ.memLp u v hu hv)
      (tendsto_approx hJ hu hv)
  set S : List (Fin (2 * d + 3)) → List (Fin 3) → ℕ → MixedSobolev.PartialWaveSpace d × Phys → H :=
    fun w v k => liftW d α (approx k (J [] v)) w with hS
  have conv (w : List (Fin (2 * d + 3))) (v : List (Fin 3)) (hw : w.length ≤ a)
      (hv : v.length ≤ b) : MemLp (L w v) 2 volume ∧
        Tendsto (fun k => eLpNorm (S w v k - L w v) 2 volume) atTop (𝓝 0) :=
    tendsto_liftJet d α hJ w v hw hv
  have testL2 {ψ : MixedSobolev.PartialWaveSpace d × Phys → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
      MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport hc
  refine ⟨⟨fun w v hw hv => (conv w v hw hv).1, fun w v hw hv => ?_, fun w v hw hv => ?_⟩, ?_⟩
  · intro φ hφ hc e
    have next (j : Fin (2 * d + 3)) : (j :: w).length ≤ a := by simpa using hw
    have dc (e' : MixedSobolev.PartialWaveSpace d × Phys) : MemLp (fun p => fderiv ℝ φ p e') 2 volume :=
      testL2 ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ e')
    have coord (j : Fin (2 * d + 3)) :
        ∫ p, fderiv ℝ φ p (EuclideanSpace.single j 1, 0) • L w v p =
          -∫ p, φ p • L (j :: w) v p := by
      have c1 := conv w v hw.le hv
      have c2 := conv (j :: w) v (next j) hv
      have l := tendsto_integral_smul_of_eLpNorm (dc (EuclideanSpace.single j 1, 0))
        (fun k => memLp_liftW d α (tG v hv k) w) c1.1 c1.2
      have r := (tendsto_integral_smul_of_eLpNorm (testL2 hφ.continuous hc)
        (fun k => memLp_liftW d α (tG v hv k) (j :: w)) c2.1 c2.2).neg
      exact tendsto_nhds_unique l
        (r.congr fun k => (weak_X d α (tG v hv k) w j hφ hc).symm)
    refine coordinate_identity (n := 2 * d + 3)
      (fun c p => fderiv ℝ φ p (WithLp.toLp 2 c, 0)) φ (L w v) (fun j => L (j :: w) v)
      (fun j => e j) (fun j p => fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) (fun p => ?_)
      (fun j => integrable_smul_of_memLp (dc _) (conv w v hw.le hv).1)
      (fun j => integrable_smul_of_memLp (testL2 hφ.continuous hc) (conv (j :: w) v (next j) hv).1)
      coord
    have sum : ((WithLp.toLp 2 fun j => e j, 0) : MixedSobolev.PartialWaveSpace d × Phys) =
        ∑ j, e j • ((EuclideanSpace.single j 1, 0) : MixedSobolev.PartialWaveSpace d × Phys) := by
      refine Prod.ext ?_ (by simp [Prod.snd_sum])
      rw [Prod.fst_sum]
      ext i
      simp [Pi.single_apply]
    rw [sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  · intro φ hφ hc e
    have next (j : Fin 3) : (j :: v).length ≤ b := by simpa using hv
    have dc (e' : MixedSobolev.PartialWaveSpace d × Phys) : MemLp (fun p => fderiv ℝ φ p e') 2 volume :=
      testL2 ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ e')
    have coord (j : Fin 3) :
        ∫ p, fderiv ℝ φ p (0, EuclideanSpace.single j 1) • L w v p =
          -∫ p, φ p • L w (j :: v) p := by
      have c1 := conv w v hw hv.le
      have c2 := conv w (j :: v) hw (next j)
      set E : ℕ → Phys × Phys → H := fun k z =>
        dAlong (dirY j) (cut k) z • mol k (J [] v) z with hE
      have split (k : ℕ) : dAlong (dirY j) (approx k (J [] v)) =
          approx k (J [] (j :: v)) + E k := by
        funext z
        have m := contDiff_mol k (base v hv.le)
        have der := congrFun (dAlong_mol_jet hJ k hv j) z
        simp only [dAlong] at der
        change fderiv ℝ (fun z => cut k z • mol k (J [] v) z) z (dirY j) = _
        rw [fderiv_fun_smul ((contDiff_cut k).differentiable (by simp) z)
          (m.differentiable (by simp) z)]
        simp [der, approx, hE, dAlong]
      have tE (k : ℕ) : Test₂ (E k) := by
        have t := ((tG v hv.le k).dAlong (dirY j)).sub (tG (j :: v) (next j) k)
        rw [split, add_sub_cancel_left] at t
        exact t
      have E0 (u : List (Fin 3)) (hu : u.length ≤ a) :
          Tendsto (fun k => ∫ z, ‖dX u (E k) z‖ ^ 2) atTop (𝓝 0) := by
        refine tendsto_integral_sq_zero (fun k => ((tE k).dX u).memLp) ?_
        exact tendsto_vanishing_mol hJ hu hv.le (θ := fun k => dAlong (dirY j) (cut k))
          (fun k => contDiff_dAlong (contDiff_cut k) _) (exists_dAlong_cut_bound j _)
          (dAlong_cut_eq_zero j)
      have V0 : Tendsto (fun k => ∫ p, ‖liftW d α (E k) w p‖ ^ 2) atTop (𝓝 0) := by
        have h : Tendsto (fun k => wsum w.length fun u => ∫ z, ‖dX u (E k) z‖ ^ 2) atTop
            (𝓝 (wsum w.length fun _ : List (Fin 3) => (0:ℝ))) :=
          wsum_tendsto _ fun u hu => E0 u (hu.le.trans hw)
        have z : (wsum w.length fun _ : List (Fin 3) => (0:ℝ)) = 0 := by
          have := wsum_const_mul (n := 3) 0 w.length fun _ => 0
          simpa using this
        rw [z] at h
        have h' := h.const_mul (liftConst d w.length)
        rw [mul_zero] at h'
        refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) h'
        exact (le_wsum w (F := fun w => ∫ p, ‖liftW d α (E k) w p‖ ^ 2)
          fun _ => integral_nonneg fun _ => sq_nonneg _).trans (energy_liftW d α (tE k) _)
      have Vlim : Tendsto (fun k => eLpNorm (liftW d α (E k) w - 0) 2 volume) atTop (𝓝 0) := by
        have mem (k : ℕ) := memLp_liftW d α (tE k) w
        have h := (ENNReal.continuous_ofReal.tendsto _).comp V0.sqrt
        rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h
        refine h.congr fun k => ?_
        rw [sub_zero, Function.comp_apply, ← norm_toLp_sq (mem k), Real.sqrt_sq (norm_nonneg _),
          Lp.norm_toLp, ENNReal.ofReal_toReal (mem k).eLpNorm_ne_top]
      have l := tendsto_integral_smul_of_eLpNorm (dc (0, EuclideanSpace.single j 1))
        (fun k => memLp_liftW d α (tG v hv.le k) w) c1.1 c1.2
      have r1 := tendsto_integral_smul_of_eLpNorm (testL2 hφ.continuous hc)
        (fun k => memLp_liftW d α (tG (j :: v) (next j) k) w) c2.1 c2.2
      have r2 := tendsto_integral_smul_of_eLpNorm (testL2 hφ.continuous hc)
        (fun k => memLp_liftW d α (tE k) w) MemLp.zero Vlim
      have r := (r1.add r2).neg
      simp only [Pi.zero_apply, smul_zero, integral_zero, add_zero] at r
      refine tendsto_nhds_unique l (r.congr fun k => ?_)
      rw [weak_Y d α (tG v hv.le k) w j hφ hc]
      congr 1
      have sum : liftW d α (dAlong (dirY j) (approx k (J [] v))) w =
          S w (j :: v) k + liftW d α (E k) w := by
        have h := liftW_sub d α ((tG v hv.le k).dAlong (dirY j)) (tG (j :: v) (next j) k) w
        rw [split, add_sub_cancel_left] at h
        rw [split, hS]
        exact (eq_add_of_sub_eq h.symm).trans (add_comm _ _)
      rw [sum]
      have i1 := integrable_smul_of_memLp (testL2 hφ.continuous hc)
        (memLp_liftW d α (tG (j :: v) (next j) k) w)
      have i2 := integrable_smul_of_memLp (testL2 hφ.continuous hc) (memLp_liftW d α (tE k) w)
      refine (integral_add i1 i2).symm.trans ?_
      refine integral_congr_ae (.of_forall fun p => ?_)
      exact (smul_add _ _ _).symm
    refine coordinate_identity (n := 3)
      (fun c p => fderiv ℝ φ p (0, WithLp.toLp 2 c)) φ (L w v) (fun j => L w (j :: v))
      (fun j => e j) (fun j p => fderiv ℝ φ p (0, EuclideanSpace.single j 1)) (fun p => ?_)
      (fun j => integrable_smul_of_memLp (dc _) (conv w v hw hv.le).1)
      (fun j => integrable_smul_of_memLp (testL2 hφ.continuous hc) (conv w (j :: v) hw (next j)).1)
      coord
    have sum : ((0, WithLp.toLp 2 fun j => e j) : MixedSobolev.PartialWaveSpace d × Phys) =
        ∑ j, e j • ((0, EuclideanSpace.single j 1) : MixedSobolev.PartialWaveSpace d × Phys) := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      rw [Prod.snd_sum]
      ext i
      simp [Pi.single_apply]
    rw [sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  · have bound (i l : ℕ) (hi : i ≤ a) (hl : l ≤ b) :
        mixedJetIntegral L i l [] [] ≤ liftConst d a * mixedJetIntegral J i l [] [] := by
      rw [mixedJetIntegral_eq_wsum, mixedJetIntegral_eq_wsum]
      simp only [List.append_nil]
      rw [wsum_comm l i fun z t => ∫ p, ‖L z t p‖ ^ 2,
        wsum_comm l i fun z t => ∫ p, ‖J z t p‖ ^ 2, ← wsum_const_mul]
      refine wsum_mono _ fun t ht => ?_
      have tb : t.length ≤ b := ht.le.trans hl
      have left : Tendsto (fun k => wsum i fun w => ∫ p, ‖S w t k p‖ ^ 2) atTop
          (𝓝 (wsum i fun w => ∫ p, ‖L w t p‖ ^ 2)) :=
        wsum_tendsto _ fun w hw =>
          have c := conv w t (hw.le.trans hi) tb
          tendsto_integral_sq_of_eLpNorm (fun k => memLp_liftW d α (tG t tb k) w) c.1 c.2
      have right : Tendsto (fun k => liftConst d i *
          wsum i fun u => ∫ z, ‖dX u (approx k (J [] t)) z‖ ^ 2) atTop
          (𝓝 (liftConst d i * wsum i fun u => ∫ z, ‖J u t z‖ ^ 2)) :=
        (wsum_tendsto _ fun u hu => energy0 t tb u (hu.le.trans hi)).const_mul _
      refine (le_of_tendsto_of_tendsto' left right fun k =>
        energy_liftW d α (tG t tb k) i).trans ?_
      exact mul_le_mul_of_nonneg_right (liftConst_mono d hi)
        (wsum_nonneg _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    change mixedJetNormSq L a b ≤ liftConst d a * mixedJetNormSq J a b
    unfold mixedJetNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl => bound i l
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))

end ThermalCrystals.Ground
