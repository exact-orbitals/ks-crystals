import ThermalCrystals.Ground.SobolevTraceEmbedding
import ThermalCrystals.Ground.SobolevTraceMixed

/-!
# Traces of mixed weak jets

For a mixed jet `IsMixedSobolevJet a b J` on `ℝⁿ × ℝᵐ` with values in a complex Hilbert space `K`
(whose real structure is the restriction of the complex one), `mixedTrace J v X₀` is the
representative at `X₀` of the curried slices `X ↦ mixedSlice (J [] v) X` in `L²(ℝᵐ; K)`, and
`mixedPointValue J X y` is the representative in `y` of the trace `mixedTrace J [] X`.

* `mixed_trace` (D3, `n < 2a`): every trace `X ↦ mixedTrace J v X` with `|v| ≤ b` is continuous,
  and at every `X₀` the traces `v ↦ mixedTrace J v X₀` form a jet of order `b` on `ℝᵐ` with
  values in `K`, with `hilbertJetNormSq (trace) b ≤ C mixedJetNormSq J a b`.
* `mixed_pointValue` (D4, `n < 2a`, `m < 2b`): the point value is jointly continuous, equals
  `J [] []` almost everywhere, and `‖mixedPointValue J X y‖² ≤ C mixedJetNormSq J a b`.
* `mixed_even_trace` (D5, `n + 2 < 2a`): if `J [] []` is even in `X`, the traces at `X = 0` of the
  first `X`-levels `J [j] v` vanish.
* `laplacian_trace_isJet`: the `y`-jet of the trace at `X = 0` of `Δ_X U` from
  `H_X^{d+4} H_y^2(K)` in dimension `2d + 3`.

The continuity and the bound of the traces are A1 (`jet_embedding`) for the curried jets of D2
(`mixed_curry`). The `y`-identity of the traces at `X₀` is tested against one smooth function
`φ` and one vector `κ` at a time: the resulting real function of `X` is continuous, and it vanishes
almost everywhere by the `y`-identity of the mixed jet tested against `χ(X) φ(y)`; hence it
vanishes at `X₀`. The joint continuity of the point value comes from A1 applied to the difference
of the trace jets at two points.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

universe u v

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

open private sobolevMixed_test sobolevMixed_pairing sobolevMixed_hasCompactSupport_prod
  sobolevMixed_fderiv_prod sobolevMixed_coeFn_sum sobolevMixedReflect sobolevMixedReflect_apply
  sobolevMixedReflect_measurePreserving sobolevMixed_even_levels
  from ThermalCrystals.Ground.SobolevTraceMixed

/-! ## Definitions -/

section Defs

variable {n m : ℕ}

section Mixed
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The trace at `X₀` of the level `v` of a mixed jet, as an element of `L²(ℝᵐ; K)`. -/
def mixedTrace (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) (v : List (Fin m))
    (X₀ : Euc n) : Lp K 2 (volume : Measure (Euc m)) :=
  hilbertRep (mixedSlice (J [] v)) X₀

/-- The iterated trace: the representative in `y` of the trace at `X` of the base level. -/
def mixedPointValue (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) (X : Euc n)
    (y : Euc m) : K :=
  hilbertRep (⇑(mixedTrace J [] X)) y

end Mixed

end Defs

/-! ## Slices and `L²` norms -/

section Slices

variable {n m : ℕ}

/-- The squared `L²` norm is the integral of the squared pointwise norm. -/
private theorem sobolevTrace_norm_sq_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] (u : Lp K 2 (volume : Measure (Euc m))) :
    ‖u‖ ^ 2 = ∫ y, ‖u y‖ ^ 2 ∂(volume : Measure (Euc m)) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The slice of the negative is the negative of the slice. -/
private theorem sobolevTrace_mixedSlice_neg {K : Type*} [NormedAddCommGroup K]
    (f : Euc n × Euc m → K) (X : Euc n) :
    mixedSlice (fun z => -f z) X = -mixedSlice f X := by
  by_cases h : MemLp (fun y => f (X, y)) 2 (volume : Measure (Euc m))
  · rw [mixedSlice_of_memLp (f := fun z => -f z) h.neg, mixedSlice_of_memLp h]
    exact MemLp.toLp_neg h
  · have h' : ¬ MemLp (fun y => -f (X, y)) 2 (volume : Measure (Euc m)) := fun h' =>
      h ((memLp_neg_iff (f := fun y => f (X, y))).1 h')
    rw [mixedSlice_of_not_memLp (f := fun z => -f z) h', mixedSlice_of_not_memLp h, neg_zero]

end Slices

/-! ## The `y`-identity of the traces -/

section TraceWeak

variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Pairing a weighted integral of slices with a test vector `t` of `ψ ⊗ κ` is the integral on the
product against `c(X) ψ(y)`. -/
private theorem sobolevTrace_pairing {F : Euc n × Euc m → K}
    (hF : MemLp F 2 (volume : Measure (Euc n × Euc m))) {c : Euc n → ℝ} (hc : Continuous c)
    (hcc : HasCompactSupport c) {ψ : Euc m → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (κ : K) {t : Lp K 2 (volume : Measure (Euc m))}
    (ht : ∀ u : Lp K 2 (volume : Measure (Euc m)),
      inner ℝ t u = ∫ y, ψ y * inner ℝ κ (u y) ∂(volume : Measure (Euc m))) :
    ∫ X, c X * inner ℝ t (mixedSlice F X) ∂(volume : Measure (Euc n)) =
      inner ℝ κ (∫ z, (c z.1 * ψ z.2) • F z ∂(volume : Measure (Euc n × Euc m))) := by
  have hS : Integrable (fun X => c X • mixedSlice F X) (volume : Measure (Euc n)) :=
    ((memLp_mixedSlice hF).locallyIntegrable
      (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hcc
  rw [← sobolevMixed_pairing hF hc hcc hψ hψc κ, ← ht, ← integral_inner (𝕜 := ℝ) hS t]
  simp only [real_inner_smul_right]

omit [CompleteSpace K] in
/-- `X ↦ c(X) ⟪t, f(X, ·)⟫` is integrable for a compactly supported continuous `c`. -/
private theorem sobolevTrace_integrable_inner {F : Euc n × Euc m → K}
    (hF : MemLp F 2 (volume : Measure (Euc n × Euc m))) {c : Euc n → ℝ} (hc : Continuous c)
    (hcc : HasCompactSupport c) (t : Lp K 2 (volume : Measure (Euc m))) :
    Integrable (fun X => c X * inner ℝ t (mixedSlice F X)) (volume : Measure (Euc n)) := by
  have hm : MemLp (fun X => inner ℝ t (mixedSlice F X)) 2 (volume : Measure (Euc n)) :=
    (memLp_mixedSlice hF).const_inner t
  have hi : Integrable (fun X => c X • inner ℝ t (mixedSlice F X)) (volume : Measure (Euc n)) :=
    (hm.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hcc
  simpa only [smul_eq_mul] using hi

/-- The `y`-identity passes to continuous versions of the slices at every point: if `T` and `S k`
are continuous and agree almost everywhere with the slices of `f` and of its weak `y`-gradient,
then `T X₀` has the weak gradient `S · X₀` at every `X₀`. -/
private theorem sobolevTrace_weak {f : Euc n × Euc m → K} {g : Fin m → Euc n × Euc m → K}
    (hw : HasMixedWeakGradientY f g) (hf : MemLp f 2 (volume : Measure (Euc n × Euc m)))
    (hg : ∀ k, MemLp (g k) 2 (volume : Measure (Euc n × Euc m)))
    {T : Euc n → Lp K 2 (volume : Measure (Euc m))}
    {S : Fin m → Euc n → Lp K 2 (volume : Measure (Euc m))}
    (hT : Continuous T) (hS : ∀ k, Continuous (S k))
    (hTf : T =ᵐ[(volume : Measure (Euc n))] mixedSlice f)
    (hSg : ∀ k, S k =ᵐ[(volume : Measure (Euc n))] mixedSlice (g k)) (X₀ : Euc n) :
    HasHilbertWeakGradientN (⇑(T X₀)) (fun k => ⇑(S k X₀)) := by
  intro φ hφ hcφ e
  have hψ : Continuous (fun y => fderiv ℝ φ y e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc : HasCompactSupport (fun y => fderiv ℝ φ y e) := hcφ.fderiv_apply ℝ e
  refine ext_inner_left ℝ fun κ => ?_
  obtain ⟨t₁, ht₁⟩ := sobolevMixed_test hψ hψc κ
  obtain ⟨t₀, ht₀⟩ := sobolevMixed_test hφ.continuous hcφ κ
  set G : Euc n × Euc m → K := fun z => ∑ k, e k • g k z with hG
  have hGm : MemLp G 2 (volume : Measure (Euc n × Euc m)) :=
    memLp_finsetSum _ fun k _ => (hg k).const_smul (e k)
  set F : Euc n → ℝ := fun X => inner ℝ t₁ (T X) + inner ℝ t₀ (∑ k, e k • S k X) with hF
  have hFc : Continuous F := (continuous_const.inner hT).add
    (continuous_const.inner (continuous_finsetSum _ fun k _ => (hS k).const_smul (e k)))
  have hFae : ∀ᵐ X ∂(volume : Measure (Euc n)),
      F X = inner ℝ t₁ (mixedSlice f X) + inner ℝ t₀ (mixedSlice G X) := by
    have hSall : ∀ᵐ X ∂(volume : Measure (Euc n)), ∀ k, S k X = mixedSlice (g k) X :=
      ae_all_iff.2 hSg
    filter_upwards [hTf, hSall, mixedSlice_sum_smul (fun k => e k) hg] with X h1 h2 h3
    simp only [hF, h1, h2, h3, hG]
  have hF0 : F = 0 := by
    refine (hFc.ae_eq_iff_eq (volume : Measure (Euc n)) continuous_const).1 ?_
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hFc.locallyIntegrable
      fun χ hχ hcχ => ?_
    have hΦ := hw (fun z => χ z.1 * φ z.2) ((hχ.comp contDiff_fst).mul (hφ.comp contDiff_snd))
      (sobolevMixed_hasCompactSupport_prod hcχ hcφ) e
    simp only [sobolevMixed_fderiv_prod (hχ.differentiable (by simp))
      (hφ.differentiable (by simp)), map_zero, zero_mul, zero_add] at hΦ
    calc ∫ X, χ X • F X ∂(volume : Measure (Euc n))
        = ∫ X, (χ X * inner ℝ t₁ (mixedSlice f X) + χ X * inner ℝ t₀ (mixedSlice G X))
            ∂(volume : Measure (Euc n)) :=
          integral_congr_ae (hFae.mono fun X hX => by simp only [smul_eq_mul, hX, mul_add])
      _ = ∫ X, χ X * inner ℝ t₁ (mixedSlice f X) ∂(volume : Measure (Euc n)) +
            ∫ X, χ X * inner ℝ t₀ (mixedSlice G X) ∂(volume : Measure (Euc n)) :=
          integral_add (sobolevTrace_integrable_inner hf hχ.continuous hcχ t₁)
            (sobolevTrace_integrable_inner hGm hχ.continuous hcχ t₀)
      _ = 0 := by
        rw [sobolevTrace_pairing hf hχ.continuous hcχ hψ hψc κ ht₁,
          sobolevTrace_pairing hGm hχ.continuous hcχ hφ.continuous hcφ κ ht₀,
          ← inner_add_right, hΦ, neg_add_cancel, inner_zero_right]
  have hX₀ : F X₀ = 0 := congrFun hF0 X₀
  have hl : LocallyIntegrable (⇑(T X₀)) (volume : Measure (Euc m)) :=
    (Lp.memLp (T X₀)).locallyIntegrable (by norm_num)
  have hsum : ∀ᵐ y ∂(volume : Measure (Euc m)),
      (∑ k, e k • S k X₀ : Lp K 2 (volume : Measure (Euc m))) y = ∑ k, e k • (S k X₀) y := by
    have hk : ∀ᵐ y ∂(volume : Measure (Euc m)), ∀ k, (e k • S k X₀) y = e k • (S k X₀) y :=
      ae_all_iff.2 fun k => Lp.coeFn_smul (e k) (S k X₀)
    filter_upwards [sobolevMixed_coeFn_sum Finset.univ (fun k => e k • S k X₀), hk] with y h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => h2 k
  have hl' : LocallyIntegrable (fun y => ∑ k, e k • (S k X₀) y) (volume : Measure (Euc m)) :=
    ((Lp.memLp (∑ k, e k • S k X₀)).locallyIntegrable (by norm_num)).congr hsum
  have e1 : inner ℝ κ (∫ y, fderiv ℝ φ y e • (T X₀) y ∂(volume : Measure (Euc m))) =
      inner ℝ t₁ (T X₀) := by
    rw [← integral_inner (𝕜 := ℝ) (hl.integrable_smul_left_of_hasCompactSupport hψ hψc), ht₁]
    simp only [real_inner_smul_right]
  have e0 : inner ℝ κ (∫ y, φ y • ∑ k, e k • (S k X₀) y ∂(volume : Measure (Euc m))) =
      inner ℝ t₀ (∑ k, e k • S k X₀) := by
    rw [← integral_inner (𝕜 := ℝ) (hl'.integrable_smul_left_of_hasCompactSupport hφ.continuous
      hcφ), ht₀]
    refine integral_congr_ae (hsum.mono fun y hy => ?_)
    simp only [real_inner_smul_right, hy]
  rw [inner_neg_right, e1, e0]
  simp only [hF] at hX₀
  linarith

end TraceWeak

/-! ## The traces (D3) -/

section Trace

variable {n m a b : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
  {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K}

/-- For `n < 2a` the trace of a level `|v| ≤ b` is continuous in `X`. -/
theorem continuous_mixedTrace (hna : n < 2 * a) (hJ : IsMixedSobolevJet a b J)
    {v : List (Fin m)} (hv : v.length ≤ b) : Continuous (mixedTrace J v) :=
  (sobolevEmbed_continuous_ae (mixed_curry J hJ v hv).1 hna).1

/-- For `n < 2a` the trace of a level `|v| ≤ b` agrees with the slices for almost every `X`. -/
theorem mixedTrace_ae_eq_mixedSlice (hna : n < 2 * a) (hJ : IsMixedSobolevJet a b J)
    {v : List (Fin m)} (hv : v.length ≤ b) :
    mixedTrace J v =ᵐ[(volume : Measure (Euc n))] mixedSlice (J [] v) :=
  (sobolevEmbed_continuous_ae (mixed_curry J hJ v hv).1 hna).2

/-- For `n < 2a` the traces at every `X₀` form a jet of order `b` on `ℝᵐ` with values in `K`. -/
theorem mixedTrace_isHilbertSobolevJet (hna : n < 2 * a) (hJ : IsMixedSobolevJet a b J)
    (X₀ : Euc n) : IsHilbertSobolevJet b (fun v => ⇑(mixedTrace J v X₀)) where
  memLp v _ := Lp.memLp _
  weak v hv := by
    have hk : ∀ k : Fin m, (k :: v).length ≤ b := fun k => by
      simp only [List.length_cons]
      omega
    exact sobolevTrace_weak (hJ.weakY [] v (Nat.zero_le a) hv) (hJ.memLp [] v (Nat.zero_le a) hv.le)
      (fun k => hJ.memLp [] (k :: v) (Nat.zero_le a) (hk k)) (continuous_mixedTrace hna hJ hv.le)
      (fun k => continuous_mixedTrace hna hJ (hk k)) (mixedTrace_ae_eq_mixedSlice hna hJ hv.le)
      (fun k => mixedTrace_ae_eq_mixedSlice hna hJ (hk k)) X₀

omit [InnerProductSpace ℂ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K] in
/-- The ordered seminorms of the trace jet, from a bound on each level. -/
private theorem sobolevTrace_hardy_le {C : ℝ} (X₀ : Euc n)
    (h : ∀ v : List (Fin m), v.length ≤ b →
      ‖mixedTrace J v X₀‖ ^ 2 ≤ C * (mixedJetIntegral J 0 0 [] v + mixedJetIntegral J a 0 [] v)) :
    ∀ (l : ℕ) (w : List (Fin m)), l + w.length ≤ b →
      hardyJetIntegral (fun v => ⇑(mixedTrace J v X₀)) l w ≤
        C * (mixedJetIntegral J 0 l [] w + mixedJetIntegral J a l [] w)
  | 0, w, hw => by
    rw [hardyJetIntegral, ← sobolevTrace_norm_sq_eq]
    exact h w (by omega)
  | l + 1, w, hw => by
    rw [hardyJetIntegral, mixedJetIntegral_succ_right, mixedJetIntegral_succ_right,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      sobolevTrace_hardy_le X₀ h l (k :: w) (by simp only [List.length_cons]; omega)

end Trace

/-- D3. Traces: for `n < 2a` the traces of the levels are continuous in `X`, and at every `X₀`
they form a `y`-jet of order `b` (the `y`-derivatives of the trace are the traces of the
`y`-derivatives), bounded by the mixed norm. -/
theorem mixed_trace (n m a b : ℕ) (hna : n < 2 * a) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K] (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K),
      IsMixedSobolevJet a b J →
        (∀ v : List (Fin m), v.length ≤ b → Continuous (mixedTrace J v)) ∧
        ∀ X₀ : Euc n, IsHilbertSobolevJet b (fun v => ⇑(mixedTrace J v X₀)) ∧
          hilbertJetNormSq (fun v => ⇑(mixedTrace J v X₀)) b ≤ C * mixedJetNormSq J a b := by
  obtain ⟨C, hC0, hA⟩ := jet_embedding.{u} n a hna
  refine ⟨2 * C, by positivity, fun K _ _ _ _ _ J hJ =>
    ⟨fun v hv => continuous_mixedTrace hna hJ hv, fun X₀ =>
      ⟨mixedTrace_isHilbertSobolevJet hna hJ X₀, ?_⟩⟩⟩
  have hlev : ∀ v : List (Fin m), v.length ≤ b → ‖mixedTrace J v X₀‖ ^ 2 ≤
      C * (mixedJetIntegral J 0 0 [] v + mixedJetIntegral J a 0 [] v) := by
    intro v hv
    have hj := mixed_curry J hJ v hv
    have h := (hA (Lp K 2 (volume : Measure (Euc m))) _ hj.1).2.2 1 one_pos X₀
    rw [one_pow, one_pow, one_mul, div_one, hj.2 0 (Nat.zero_le _), hj.2 a le_rfl] at h
    exact h
  have hsum : ∀ i ≤ a, ∑ l ∈ Finset.range (b + 1), mixedJetIntegral J i l [] [] ≤
      mixedJetNormSq J a b := fun i hi =>
    Finset.single_le_sum
      (f := fun i' => ∑ l ∈ Finset.range (b + 1), mixedJetIntegral J i' l [] [])
      (fun i' _ => Finset.sum_nonneg fun l _ => mixedJetIntegral_nonneg J i' l [] [])
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  calc hilbertJetNormSq (fun v => ⇑(mixedTrace J v X₀)) b
      ≤ ∑ l ∈ Finset.range (b + 1),
          C * (mixedJetIntegral J 0 l [] [] + mixedJetIntegral J a l [] []) :=
        Finset.sum_le_sum fun l hl => sobolevTrace_hardy_le X₀ hlev l []
          (by simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
    _ = C * (∑ l ∈ Finset.range (b + 1), mixedJetIntegral J 0 l [] [] +
          ∑ l ∈ Finset.range (b + 1), mixedJetIntegral J a l [] []) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ C * (mixedJetNormSq J a b + mixedJetNormSq J a b) :=
        mul_le_mul_of_nonneg_left (add_le_add (hsum 0 (Nat.zero_le a)) (hsum a le_rfl)) hC0
    _ = 2 * C * mixedJetNormSq J a b := by ring

/-! ## The point value (D4) -/

section PointValue

variable {n m a b : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K}

/-- The ordered seminorms of the difference of the trace jets at `X'` and at `X` tend to `0` as
`X' → X`, inside the order `b` of the jets. -/
private theorem sobolevTrace_tendsto_diff
    (hcont : ∀ v : List (Fin m), v.length ≤ b → Continuous (mixedTrace J v)) (X : Euc n) :
    ∀ (l : ℕ) (w : List (Fin m)), l + w.length ≤ b →
      Tendsto (fun X' => hardyJetIntegral
        (fun v y => (mixedTrace J v X') y - (mixedTrace J v X) y) l w) (𝓝 X) (𝓝 0)
  | 0, w, hw => by
    have h : ∀ X', ‖mixedTrace J w X' - mixedTrace J w X‖ ^ 2 =
        hardyJetIntegral (fun v y => (mixedTrace J v X') y - (mixedTrace J v X) y) 0 w := by
      intro X'
      rw [hardyJetIntegral, sobolevTrace_norm_sq_eq]
      refine integral_congr_ae ((Lp.coeFn_sub (mixedTrace J w X') (mixedTrace J w X)).mono
        fun y hy => ?_)
      simp only [hy, Pi.sub_apply]
    have hc : Continuous fun X' => ‖mixedTrace J w X' - mixedTrace J w X‖ ^ 2 :=
      (((hcont w (by omega)).sub continuous_const).norm).pow 2
    have ht := hc.tendsto X
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at ht
    exact ht.congr h
  | l + 1, w, hw => by
    have h : ∀ X', ∑ j, hardyJetIntegral
        (fun v y => (mixedTrace J v X') y - (mixedTrace J v X) y) l (j :: w) =
        hardyJetIntegral (fun v y => (mixedTrace J v X') y - (mixedTrace J v X) y) (l + 1) w :=
      fun X' => by rw [hardyJetIntegral]
    have ht := tendsto_finsetSum Finset.univ fun j _ =>
      sobolevTrace_tendsto_diff hcont X l (j :: w) (by simp only [List.length_cons]; omega)
    simp only [Finset.sum_const_zero] at ht
    exact ht.congr h

end PointValue

section PointValueJoint

variable {n m a b : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
  {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K}

/-- For `n < 2a` and `m < 2b` the point value at `X` is a continuous version of the trace at
`X`. -/
theorem mixedPointValue_continuous_ae (hna : n < 2 * a) (hmb : m < 2 * b)
    (hJ : IsMixedSobolevJet a b J) (X : Euc n) :
    Continuous (mixedPointValue J X) ∧
      mixedPointValue J X =ᵐ[(volume : Measure (Euc m))] ⇑(mixedTrace J [] X) := by
  have h := sobolevEmbed_continuous_ae (mixedTrace_isHilbertSobolevJet hna hJ X) hmb
  beta_reduce at h
  have e : mixedPointValue J X = hilbertRep (⇑(mixedTrace J [] X)) := rfl
  rw [e]
  exact h

/-- The point values at `X'` and at `X` differ by the representative of the difference of the
trace jets, so A1 bounds their distance uniformly in `y`. -/
private theorem sobolevTrace_pointValue_diff (hna : n < 2 * a) (hmb : m < 2 * b)
    (hJ : IsMixedSobolevJet a b J) {C : ℝ}
    (hA1 : ∀ D : List (Fin m) → Euc m → K, IsHilbertSobolevJet b D → ∀ y,
      ‖hilbertRep (D []) y‖ ^ 2 ≤ C * (hardyJetIntegral D 0 [] + hardyJetIntegral D b []))
    (X X' : Euc n) (y : Euc m) :
    ‖mixedPointValue J X' y - mixedPointValue J X y‖ ^ 2 ≤
      C * (hardyJetIntegral (fun v y => (mixedTrace J v X') y - (mixedTrace J v X) y) 0 [] +
        hardyJetIntegral (fun v y => (mixedTrace J v X') y - (mixedTrace J v X) y) b []) := by
  have hDj : IsHilbertSobolevJet b (fun v y => (mixedTrace J v X') y - (mixedTrace J v X) y) :=
    (mixedTrace_isHilbertSobolevJet hna hJ X').sub (mixedTrace_isHilbertSobolevJet hna hJ X)
  have h1 := mixedPointValue_continuous_ae hna hmb hJ X'
  have h2 := mixedPointValue_continuous_ae hna hmb hJ X
  have hc : Continuous fun y => mixedPointValue J X' y - mixedPointValue J X y := h1.1.sub h2.1
  have hae : (fun y => (mixedTrace J [] X') y - (mixedTrace J [] X) y)
      =ᵐ[(volume : Measure (Euc m))] fun y => mixedPointValue J X' y - mixedPointValue J X y := by
    filter_upwards [h1.2, h2.2] with y k1 k2
    rw [k1, k2]
  have hrep := hilbertRep_eq_of_continuous _ _ hc hae
  have h := hA1 _ hDj y
  rwa [hrep] at h

/-- For `n < 2a` and `m < 2b` the point value is jointly continuous, given the A1 bound in `y`. -/
private theorem sobolevTrace_pointValue_continuous (hna : n < 2 * a) (hmb : m < 2 * b)
    (hJ : IsMixedSobolevJet a b J) {C : ℝ}
    (hA1 : ∀ D : List (Fin m) → Euc m → K, IsHilbertSobolevJet b D → ∀ y,
      ‖hilbertRep (D []) y‖ ^ 2 ≤ C * (hardyJetIntegral D 0 [] + hardyJetIntegral D b [])) :
    Continuous (fun z : Euc n × Euc m => mixedPointValue J z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨X, y⟩
  have hcont : ∀ v : List (Fin m), v.length ≤ b → Continuous (mixedTrace J v) :=
    fun v hv => continuous_mixedTrace hna hJ hv
  have hB : Tendsto (fun X' => Real.sqrt (C *
      (hardyJetIntegral (fun v y => (mixedTrace J v X') y - (mixedTrace J v X) y) 0 [] +
        hardyJetIntegral (fun v y => (mixedTrace J v X') y - (mixedTrace J v X) y) b [])))
      (𝓝 X) (𝓝 0) := by
    have h := ((sobolevTrace_tendsto_diff hcont X 0 [] (by simp)).add
      (sobolevTrace_tendsto_diff hcont X b [] (by simp))).const_mul C |>.sqrt
    rwa [add_zero, mul_zero, Real.sqrt_zero] at h
  have h1 : Tendsto (fun z : Euc n × Euc m => mixedPointValue J z.1 z.2 - mixedPointValue J X z.2)
      (𝓝 (X, y)) (𝓝 0) := by
    refine squeeze_zero_norm (fun z => ?_) (hB.comp (continuous_fst.tendsto (X, y)))
    have h := Real.abs_le_sqrt (sobolevTrace_pointValue_diff hna hmb hJ hA1 X z.1 z.2)
    rw [abs_norm] at h
    exact h
  have h2 : Tendsto (fun z : Euc n × Euc m => mixedPointValue J X z.2) (𝓝 (X, y))
      (𝓝 (mixedPointValue J X y)) :=
    ((mixedPointValue_continuous_ae hna hmb hJ X).1.tendsto y).comp
      (continuous_snd.tendsto (X, y))
  have h := h1.add h2
  simp only [sub_add_cancel, zero_add] at h
  exact h

/-- For `n < 2a` and `m < 2b` a jointly continuous point value equals the base almost
everywhere. -/
private theorem sobolevTrace_pointValue_ae (hna : n < 2 * a) (hmb : m < 2 * b)
    (hJ : IsMixedSobolevJet a b J)
    (hjoint : Continuous (fun z : Euc n × Euc m => mixedPointValue J z.1 z.2)) :
    (fun z : Euc n × Euc m => mixedPointValue J z.1 z.2)
      =ᵐ[(volume : Measure (Euc n × Euc m))] J [] [] := by
  have hJm := hJ.memLp [] [] (Nat.zero_le a) (Nat.zero_le b)
  obtain ⟨g, hgm, hJg⟩ := hJm.aestronglyMeasurable
  have hmeas : MeasurableSet {z : Euc n × Euc m | mixedPointValue J z.1 z.2 = g z} :=
    hjoint.stronglyMeasurable.measurableSet_eq_fun hgm
  have hJg' : ∀ᵐ z ∂((volume : Measure (Euc n)).prod (volume : Measure (Euc m))),
      J [] [] z = g z := hJg
  have hprod : ∀ᵐ z ∂((volume : Measure (Euc n)).prod (volume : Measure (Euc m))),
      mixedPointValue J z.1 z.2 = g z := by
    refine (Measure.ae_prod_iff_ae_ae hmeas).2 ?_
    filter_upwards [mixedTrace_ae_eq_mixedSlice (v := []) hna hJ (Nat.zero_le b),
      ae_memLp_mixedSlice hJm, Measure.ae_ae_of_ae_prod hJg'] with X h1 h2 h3
    filter_upwards [(mixedPointValue_continuous_ae hna hmb hJ X).2, coeFn_mixedSlice h2, h3]
      with y k1 k2 k3
    rw [k1, h1, k2, k3]
  have hprod' : (fun z : Euc n × Euc m => mixedPointValue J z.1 z.2)
      =ᵐ[(volume : Measure (Euc n × Euc m))] g := hprod
  exact hprod'.trans hJg.symm

end PointValueJoint

/-- D4. Iterated trace: for `n < 2a` and `m < 2b` the point value is a jointly continuous version
of the base, bounded by the mixed norm. -/
theorem mixed_pointValue (n m a b : ℕ) (hna : n < 2 * a) (hmb : m < 2 * b) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K] (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K),
      IsMixedSobolevJet a b J →
        Continuous (fun z : Euc n × Euc m => mixedPointValue J z.1 z.2) ∧
        (fun z : Euc n × Euc m => mixedPointValue J z.1 z.2)
          =ᵐ[(volume : Measure (Euc n × Euc m))] J [] [] ∧
        ∀ X y, ‖mixedPointValue J X y‖ ^ 2 ≤ C * mixedJetNormSq J a b := by
  obtain ⟨C₁, hC₁, hD3⟩ := mixed_trace.{u} n m a b hna
  obtain ⟨C₂, hC₂, hA⟩ := jet_embedding.{u} m b hmb
  refine ⟨2 * C₂ * C₁, by positivity, ?_⟩
  intro K _ _ _ _ _ J hJ
  have hA1 : ∀ D : List (Fin m) → Euc m → K, IsHilbertSobolevJet b D → ∀ y,
      ‖hilbertRep (D []) y‖ ^ 2 ≤ C₂ * (hardyJetIntegral D 0 [] + hardyJetIntegral D b []) := by
    intro D hD y
    have h := (hA K D hD).2.2 1 one_pos y
    rwa [one_pow, one_mul, one_pow, div_one] at h
  have hjoint := sobolevTrace_pointValue_continuous hna hmb hJ hA1
  refine ⟨hjoint, sobolevTrace_pointValue_ae hna hmb hJ hjoint, fun X y => ?_⟩
  have hT := mixedTrace_isHilbertSobolevJet hna hJ X
  have hn := ((hD3 K J hJ).2 X).2
  have h0 := hardyJetIntegral_le_hilbertJetNormSq (fun v => ⇑(mixedTrace J v X)) (Nat.zero_le b)
  have hb := hardyJetIntegral_le_hilbertJetNormSq (fun v => ⇑(mixedTrace J v X)) (le_refl b)
  calc ‖mixedPointValue J X y‖ ^ 2
      ≤ C₂ * (hardyJetIntegral (fun v => ⇑(mixedTrace J v X)) 0 [] +
          hardyJetIntegral (fun v => ⇑(mixedTrace J v X)) b []) := hA1 _ hT y
    _ ≤ C₂ * (2 * (C₁ * mixedJetNormSq J a b)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₂
    _ = 2 * C₂ * C₁ * mixedJetNormSq J a b := by ring

/-! ## Even mixed jets (D5) -/

section Even

variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

/-- If `f` is even in `X` and `g` is its weak `X`-gradient, then every `g j` is odd in `X`. -/
private theorem sobolevTrace_odd_gradX {f : Euc n × Euc m → K} {g : Fin n → Euc n × Euc m → K}
    (hw : HasMixedWeakGradientX f g) (hg : ∀ j, MemLp (g j) 2 (volume : Measure (Euc n × Euc m)))
    (he : ∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), f (-z.1, z.2) = f z) (j : Fin n) :
    ∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), g j (-z.1, z.2) = -g j z := by
  set R := sobolevMixedReflect n m
  have hR : MeasurePreserving R (volume : Measure (Euc n × Euc m))
      (volume : Measure (Euc n × Euc m)) := sobolevMixedReflect_measurePreserving
  have hRe : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have hRR : ∀ z, R (R z) = z := fun z => by
    simp only [R, sobolevMixedReflect_apply, neg_neg]
  have hgR : LocallyIntegrable (fun z => g j (R z)) (volume : Measure (Euc n × Euc m)) :=
    ((hg j).comp_measurePreserving hR).locallyIntegrable (by norm_num)
  have hgl : LocallyIntegrable (fun z => -g j z) (volume : Measure (Euc n × Euc m)) :=
    (hg j).neg.locallyIntegrable (by norm_num)
  refine ae_eq_of_integral_contDiff_smul_eq hgR hgl fun Φ hΦ hcΦ => ?_
  set e : Euc n := EuclideanSpace.single j 1
  have hsum : ∀ G : Fin n → K, ∑ i, e i • G i = G j := by
    intro G
    simp [e, EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq']
  have hd : ∀ z, fderiv ℝ (fun z => Φ (R z)) z (e, 0) = -fderiv ℝ Φ (R z) (e, 0) := by
    intro z
    have h := R.comp_right_fderiv (f := Φ) (x := z)
    rw [show (fun z => Φ (R z)) = Φ ∘ R from rfl, h]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, R,
      sobolevMixedReflect_apply]
    rw [← map_neg, Prod.neg_mk, neg_zero]
  have h1 := hw (fun z => Φ (R z)) (hΦ.comp R.contDiff) (hcΦ.comp_homeomorph R.toHomeomorph) e
  have h2 := hw Φ hΦ hcΦ e
  simp only [hd, hsum, neg_smul, integral_neg] at h1 h2
  have c1 : ∫ z, fderiv ℝ Φ (R z) (e, 0) • f z ∂(volume : Measure (Euc n × Euc m)) =
      ∫ z, fderiv ℝ Φ z (e, 0) • f (R z) ∂(volume : Measure (Euc n × Euc m)) := by
    rw [← hR.integral_comp hRe (fun z => fderiv ℝ Φ z (e, 0) • f (R z))]
    simp only [hRR]
  have c2 : ∫ z, fderiv ℝ Φ z (e, 0) • f (R z) ∂(volume : Measure (Euc n × Euc m)) =
      ∫ z, fderiv ℝ Φ z (e, 0) • f z ∂(volume : Measure (Euc n × Euc m)) :=
    integral_congr_ae (he.mono fun z hz => by simp only [R, sobolevMixedReflect_apply, hz])
  have c3 : ∫ z, Φ (R z) • g j z ∂(volume : Measure (Euc n × Euc m)) =
      ∫ z, Φ z • g j (R z) ∂(volume : Measure (Euc n × Euc m)) := by
    rw [← hR.integral_comp hRe (fun z => Φ z • g j (R z))]
    simp only [hRR]
  rw [c1, c2, h2, c3, neg_neg] at h1
  simp only [smul_neg, integral_neg]
  rw [h1, neg_neg]
  rfl

omit [CompleteSpace K] in
/-- A continuous function that agrees almost everywhere with an odd function vanishes at `0`. -/
private theorem sobolevTrace_odd_zero {T s : Euc n → K} (hT : Continuous T)
    (hTs : T =ᵐ[(volume : Measure (Euc n))] s)
    (hodd : ∀ᵐ X ∂(volume : Measure (Euc n)), s (-X) = -s X) : T 0 = 0 := by
  have hneg : MeasurePreserving (fun X : Euc n => -X) (volume : Measure (Euc n))
      (volume : Measure (Euc n)) := (LinearIsometryEquiv.neg ℝ (E := Euc n)).measurePreserving
  have h1 : (fun X => T (-X)) =ᵐ[(volume : Measure (Euc n))] fun X => s (-X) :=
    hneg.quasiMeasurePreserving.ae_eq_comp hTs
  have hc1 : Continuous fun X => T (-X) := hT.comp continuous_neg
  have hc2 : Continuous fun X => -T X := hT.neg
  have h2 : (fun X => T (-X)) = fun X => -T X := by
    refine (hc1.ae_eq_iff_eq (volume : Measure (Euc n)) hc2).1 ?_
    filter_upwards [h1, hodd, hTs] with X k1 k2 k3
    rw [k1, k2, k3]
  have h0 : T 0 = -T 0 := by simpa using congrFun h2 0
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h0
  exact (smul_eq_zero.1 h0).resolve_left two_ne_zero

end Even

/-- D5. `X`-even mixed jets: at every `y`-level the trace at `X = 0` of the first `X`-level
vanishes (this is `∂_r U(0, ·) = 0` of (C2)). Evenness is assumed of the base `J [] []` only; the
levels inherit it. The shifted jet has `X`-order `a - 1`, hence `n < 2(a - 1)`. -/
theorem mixed_even_trace (n m a b : ℕ) (hna : n + 2 < 2 * a) (K : Type u) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) (hJ : IsMixedSobolevJet a b J)
    (he : ∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), J [] [] (-z.1, z.2) = J [] [] z)
    (j : Fin n) (v : List (Fin m)) (hv : v.length ≤ b) :
    mixedTrace (fun w u => J (w ++ [j]) u) v 0 = 0 := by
  have ha : 0 < a := by omega
  have hna' : n < 2 * (a - 1) := by omega
  have hJ' : IsMixedSobolevJet (a - 1) b (fun w u => J (w ++ [j]) u) :=
    hJ.shiftX [j] (a - 1) (by simp only [List.length_singleton]; omega)
  have hodd : ∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), J [j] v (-z.1, z.2) = -J [j] v z :=
    sobolevTrace_odd_gradX (hJ.weakX [] v ha hv)
      (fun i => hJ.memLp [i] v (by simp only [List.length_singleton]; omega) hv)
      (sobolevMixed_even_levels hJ he v hv) j
  have hsodd : ∀ᵐ X ∂(volume : Measure (Euc n)),
      mixedSlice (J [j] v) (-X) = -mixedSlice (J [j] v) X := by
    filter_upwards [mixedSlice_ae_eq (f := fun z => J [j] v (-z.1, z.2))
      (g := fun z => -J [j] v z) hodd] with X hX
    rw [← mixedSlice_comp_neg, hX, sobolevTrace_mixedSlice_neg]
  exact sobolevTrace_odd_zero (continuous_mixedTrace hna' hJ' hv)
    (mixedTrace_ae_eq_mixedSlice hna' hJ' hv) hsodd

/-! ## The `Δ_X` trace -/

/-- The (C2) trace of `Δ_X U` at `X = 0` from `H_X^{d+4} H_y^2(K)` is a `y`-jet of order two:
each shifted jet at `[j, j]` has `X`-order `d + 2`, above half the dimension `2d + 3`, and jets
add. It is proved from `mixed_trace` (D3) and
`jet_add_smul` (C2) instead of taking them as hypotheses. -/
theorem laplacian_trace_isJet (d : ℕ) (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    (J : List (Fin (2 * d + 3)) → List (Fin 3) → Euc (2 * d + 3) × Euc 3 → K)
    (hJ : IsMixedSobolevJet (d + 4) 2 J) :
    IsHilbertSobolevJet 2 (fun v y =>
      ∑ j, (mixedTrace (fun w u => J (w ++ [j, j]) u) v 0 : Euc 3 → K) y) := by
  obtain ⟨_, -, h⟩ := mixed_trace.{u} (2 * d + 3) 3 (d + 2) 2 (by omega)
  have hj : ∀ j : Fin (2 * d + 3),
      IsHilbertSobolevJet 2 (fun v => ⇑(mixedTrace (fun w u => J (w ++ [j, j]) u) v 0)) :=
    fun j => ((h K _ (hJ.shiftX [j, j] (d + 2) (by simp))).2 0).1
  suffices hs : ∀ s : Finset (Fin (2 * d + 3)), IsHilbertSobolevJet 2 (fun v y =>
      ∑ j ∈ s, (mixedTrace (fun w u => J (w ++ [j, j]) u) v 0 : Euc 3 → K) y) from hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isHilbertSobolevJet_zero 2
  | insert j s hjs ih =>
    simp only [Finset.sum_insert hjs]
    exact (jet_add_smul _ _ 1 (hj j) ih).1

end ThermalCrystals.Ground
