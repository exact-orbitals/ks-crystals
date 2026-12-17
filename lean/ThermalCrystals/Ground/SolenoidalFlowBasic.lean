import ThermalCrystals.Defs

/-!
# Global flows of vector fields with bounded derivative: existence, uniqueness, group law

This file is the first part of the general ODE layer. It works on a real Banach
space `E`; every statement applies to `Phys = EuclideanSpace ℝ (Fin 3)`.

* `IsFlowOf v φ` says that `φ : ℝ → E → E` is the global autonomous flow of `v : E → E`.
* `FlowField v K K₂` is the regularity class: `v` is `C²`, `‖Dv‖ ≤ K` and `‖D²v‖ ≤ K₂`.
* `exists_forall_hasDerivAt_of_lipschitzWith`: a time-dependent field that is globally Lipschitz
  in space with one constant, and continuous in time, has a global solution through every point.
  The proof extends Mathlib's local Picard–Lindelöf solution by time steps of fixed length and
  glues the pieces.
* `exists_isFlowOf`, `IsFlowOf.eq_of_curve`, `IsFlowOf.unique`, `IsFlowOf.add_apply`,
  `IsFlowOf.neg_apply`, `IsFlowOf.bijective`, `IsFlowOf.norm_sub_le`,
  `IsFlowOf.continuous_uncurry`: existence, uniqueness, group law, Lipschitz dependence on the
  initial point, joint continuity.
* `IsFlowOf.apply_of_eq_zero`, `IsFlowOf.apply_add_of_periodic`, `IsFlowOf.norm_apply_sub_le`,
  `IsFlowOf.mapsTo_closedBall`: fixed points, equivariance under translations that leave `v`
  invariant, displacement bound, invariance of a ball outside which `v` vanishes.
* `FlowField.neg`, `IsFlowOf.neg`: time reversal.
* `IsFlowOf.homeomorph`: the time-`t` map as a homeomorphism with inverse the time-`-t` map.
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace ThermalCrystals.Ground

/-! ## Definitions -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `φ` is the global autonomous flow of `v`: `φ 0` is the identity and every curve
`s ↦ φ s x` is an integral curve of `v`. -/
structure IsFlowOf (v : E → E) (φ : ℝ → E → E) : Prop where
  zero : ∀ x, φ 0 x = x
  hasDerivAt : ∀ t x, HasDerivAt (fun s => φ s x) (v (φ t x)) t

/-- The regularity class of the transporting field: `C²` with first derivative bounded by `K`
and second derivative bounded by `K₂`. -/
structure FlowField (v : E → E) (K K₂ : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 v
  fderiv_le : ∀ x, ‖fderiv ℝ v x‖ ≤ K
  fderiv_fderiv_le : ∀ x, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ K₂

end Defs

/-! ## Global solutions of globally Lipschitz time-dependent equations -/

section GlobalExistence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two solutions on adjacent closed intervals that agree at the common endpoint glue to a
solution on the union of the intervals. -/
private lemma exists_glue {f : ℝ → F → F} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {α β : ℝ → F}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc b c, HasDerivWithinAt β (f t (β t)) (Icc b c) t)
    (hαβ : α b = β b) :
    ∃ γ : ℝ → F, (∀ t, t ≤ b → γ t = α t) ∧ (∀ t, b ≤ t → γ t = β t) ∧
      ∀ t ∈ Icc a c, HasDerivWithinAt γ (f t (γ t)) (Icc a c) t := by
  classical
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → F, γ = fun t => if t ≤ b then α t else β t := ⟨_, rfl⟩
  have hγα : ∀ t, t ≤ b → γ t = α t := fun t ht => by rw [hγ]; exact ite_eq_left ht
  have hγβ : ∀ t, b ≤ t → γ t = β t := by
    intro t ht
    rcases ht.eq_or_lt with rfl | h
    · rw [hγα _ le_rfl, hαβ]
    · rw [hγ]; exact ite_eq_right (not_le.mpr h)
  refine ⟨γ, hγα, hγβ, fun t ht => ?_⟩
  rcases lt_trichotomy t b with h | rfl | h
  · have h1 : HasDerivWithinAt α (f t (α t)) (Icc a c) t :=
      (hα t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, h, fun s hs => ⟨hs.2.1, hs.1.le⟩⟩)
    have h2 : γ =ᶠ[𝓝[Icc a c] t] α :=
      Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h))
        fun s hs => hγα s (le_of_lt hs)
    rw [hγα t h.le]
    exact h1.congr_of_eventuallyEq h2 (hγα t h.le)
  · rw [← Icc_union_Icc_eq_Icc hab hbc, hγα t le_rfl]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hα t ⟨hab, le_rfl⟩).congr (fun s hs => hγα s hs.2) (hγα t le_rfl)
    · rw [hαβ]
      exact (hβ t ⟨le_rfl, hbc⟩).congr (fun s hs => hγβ s hs.1) (hγβ t le_rfl)
  · have h1 : HasDerivWithinAt β (f t (β t)) (Icc a c) t :=
      (hβ t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi b, isOpen_Ioi, h, fun s hs => ⟨le_of_lt hs.1, hs.2.2⟩⟩)
    have h2 : γ =ᶠ[𝓝[Icc a c] t] β :=
      Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h))
        fun s hs => hγβ s (le_of_lt hs)
    rw [hγβ t h.le]
    exact h1.congr_of_eventuallyEq h2 (hγβ t h.le)

variable [CompleteSpace F]

/-- Local solutions on a time interval whose half-length `1 / (K + 1)` does not depend on the
initial time or the initial point. -/
private lemma exists_local {f : ℝ → F → F} {K : ℝ≥0} (hlip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous fun t => f t x) (t₀ : ℝ) (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧ ∀ t ∈ Icc (t₀ - ((K : ℝ) + 1)⁻¹) (t₀ + ((K : ℝ) + 1)⁻¹),
      HasDerivWithinAt α (f t (α t)) (Icc (t₀ - ((K : ℝ) + 1)⁻¹) (t₀ + ((K : ℝ) + 1)⁻¹)) t := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((K : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  rw [← hε]
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₀ - ε) (b := t₀ + ε)).exists_bound_of_continuousOn
    (hcont x₀).continuousOn
  have ht₀ : t₀ ∈ Icc (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ht₀)
  lift C to ℝ≥0 using hC0
  have hPL : IsPicardLindelof f (⟨t₀, ht₀⟩ : Icc (t₀ - ε) (t₀ + ε)) x₀ C 0 (C + K * C) K := by
    refine ⟨fun t _ => (hlip t).lipschitzOnWith, fun x _ => (hcont x).continuousOn,
      fun t ht x hx => ?_, ?_⟩
    · have h1 : ‖f t x - f t x₀‖ ≤ K * C := by
        have h := (hlip t).dist_le_mul x x₀
        rw [dist_eq_norm] at h
        refine h.trans ?_
        gcongr
        exact Metric.mem_closedBall.mp hx
      calc ‖f t x‖ = ‖f t x₀ + (f t x - f t x₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖f t x₀‖ + ‖f t x - f t x₀‖ := norm_add_le _ _
        _ ≤ C + K * C := add_le_add (hC t ht) h1
        _ = ((C + K * C : ℝ≥0) : ℝ) := by push_cast; rfl
    · have hmax : max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) = ε := by simp
      have hK : ((K : ℝ) + 1) * ε = 1 := by rw [hε]; exact mul_inv_cancel₀ (by positivity)
      change ((C + K * C : ℝ≥0) : ℝ) * max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) ≤ (C : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [hmax]
      push_cast
      have : ((C : ℝ) + K * C) * ε = C * (((K : ℝ) + 1) * ε) := by ring
      rw [this, hK]
      simp
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

/-- One extension step: a solution on `[t₀ - T, t₀ + T]` extends to
`[t₀ - (T + ε), t₀ + (T + ε)]` with `ε = 1 / (K + 1)`. -/
private lemma exists_extend {f : ℝ → F → F} {K : ℝ≥0} (hlip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous fun t => f t x) (t₀ : ℝ) (x₀ : F) {T : ℝ} (hT : 0 ≤ T)
    (h : ∃ α : ℝ → F, α t₀ = x₀ ∧ ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt α (f t (α t)) (Icc (t₀ - T) (t₀ + T)) t) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc (t₀ - (T + ((K : ℝ) + 1)⁻¹)) (t₀ + (T + ((K : ℝ) + 1)⁻¹)),
        HasDerivWithinAt α (f t (α t))
          (Icc (t₀ - (T + ((K : ℝ) + 1)⁻¹)) (t₀ + (T + ((K : ℝ) + 1)⁻¹))) t := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((K : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  have hloc := exists_local hlip hcont
  rw [← hε] at hloc ⊢
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨α, hα0, hα⟩ := h
  obtain ⟨β, hβ0, hβ⟩ := hloc (t₀ + T) (α (t₀ + T))
  obtain ⟨γ₁, hγ₁α, -, hγ₁⟩ := exists_glue (f := f) (a := t₀ - T) (b := t₀ + T)
    (c := t₀ + T + ε) (by linarith) (by linarith) hα
    (fun t ht => (hβ t ⟨by linarith [ht.1], ht.2⟩).mono
      (Icc_subset_Icc (by linarith) le_rfl)) hβ0.symm
  obtain ⟨β', hβ'0, hβ'⟩ := hloc (t₀ - T) (γ₁ (t₀ - T))
  obtain ⟨γ₂, -, hγ₂γ₁, hγ₂⟩ := exists_glue (f := f) (a := t₀ - T - ε) (b := t₀ - T)
    (c := t₀ + T + ε) (by linarith) (by linarith)
    (fun t ht => (hβ' t ⟨ht.1, by linarith [ht.2]⟩).mono
      (Icc_subset_Icc le_rfl (by linarith))) hγ₁ hβ'0
  have e1 : t₀ - (T + ε) = t₀ - T - ε := by ring
  have e2 : t₀ + (T + ε) = t₀ + T + ε := by ring
  rw [e1, e2]
  refine ⟨γ₂, ?_, hγ₂⟩
  rw [hγ₂γ₁ t₀ (by linarith), hγ₁α t₀ (by linarith), hα0]

private lemma exists_on_Icc {f : ℝ → F → F} {K : ℝ≥0} (hlip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous fun t => f t x) (t₀ : ℝ) (x₀ : F) (n : ℕ) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc (t₀ - n * ((K : ℝ) + 1)⁻¹) (t₀ + n * ((K : ℝ) + 1)⁻¹),
        HasDerivWithinAt α (f t (α t))
          (Icc (t₀ - n * ((K : ℝ) + 1)⁻¹) (t₀ + n * ((K : ℝ) + 1)⁻¹)) t := by
  induction n with
  | zero =>
    refine ⟨fun _ => x₀, rfl, fun t _ => ?_⟩
    have : Icc (t₀ - ((0 : ℕ) : ℝ) * ((K : ℝ) + 1)⁻¹) (t₀ + ((0 : ℕ) : ℝ) * ((K : ℝ) + 1)⁻¹)
        = {t₀} := by simp
    rw [this]
    exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
      (HasFDerivWithinAt.of_subsingleton subsingleton_singleton)
  | succ n ih =>
    have h := exists_extend hlip hcont t₀ x₀ (T := n * ((K : ℝ) + 1)⁻¹) (by positivity) ih
    have e : ((n + 1 : ℕ) : ℝ) * ((K : ℝ) + 1)⁻¹ = n * ((K : ℝ) + 1)⁻¹ + ((K : ℝ) + 1)⁻¹ := by
      push_cast; ring
    rw [e]
    exact h

/-- **Global existence.** A time-dependent vector field that is Lipschitz in space with a
constant independent of time, and continuous in time at each point, has a solution defined for
all times through every point of space-time. -/
theorem exists_forall_hasDerivAt_of_lipschitzWith {f : ℝ → F → F} {K : ℝ≥0}
    (hlip : ∀ t, LipschitzWith K (f t)) (hcont : ∀ x, Continuous fun t => f t x)
    (t₀ : ℝ) (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧ ∀ t, HasDerivAt α (f t (α t)) t := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((K : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  have hex := exists_on_Icc hlip hcont t₀ x₀
  rw [← hε] at hex
  have hε0 : 0 < ε := by rw [hε]; positivity
  choose α hα0 hα using hex
  have hder : ∀ n : ℕ, ∀ t ∈ Ioo (t₀ - n * ε) (t₀ + n * ε), HasDerivAt (α n) (f t (α n t)) t :=
    fun n t ht => (hα n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hmono : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Ioo (t₀ - n * ε) (t₀ + n * ε)) := by
    intro n m hnm t ht
    have hsub : Ioo (t₀ - n * ε) (t₀ + n * ε) ⊆ Ioo (t₀ - m * ε) (t₀ + m * ε) := by
      have hnm' : (n : ℝ) * ε ≤ m * ε := by gcongr
      exact Ioo_subset_Ioo (by linarith) (by linarith)
    have ht₀ : t₀ ∈ Ioo (t₀ - n * ε) (t₀ + n * ε) := by
      have := ht.1.trans ht.2
      constructor <;> linarith
    exact ODE_solution_unique_of_mem_Ioo (v := f) (s := fun _ => univ) (K := K)
      (fun t _ => (hlip t).lipschitzOnWith) ht₀
      (fun t ht => ⟨hder n t ht, mem_univ _⟩) (fun t ht => ⟨hder m t (hsub ht), mem_univ _⟩)
      ((hα0 n).trans (hα0 m).symm) ht
  have heq : ∀ n m : ℕ, ∀ t, t ∈ Ioo (t₀ - n * ε) (t₀ + n * ε) →
      t ∈ Ioo (t₀ - m * ε) (t₀ + m * ε) → α n t = α m t := by
    intro n m t hn hm
    rcases le_total n m with h | h
    · exact hmono n m h hn
    · exact (hmono m n h hm).symm
  have hN : ∀ t : ℝ, ∃ n : ℕ, t ∈ Ioo (t₀ - n * ε) (t₀ + n * ε) := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (|t - t₀| / ε)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hε0] at hn
    have := abs_lt.mp hn
    constructor <;> linarith
  choose N hN using hN
  refine ⟨fun t => α (N t) t, hα0 _, fun t => ?_⟩
  have hev : (fun s => α (N s) s) =ᶠ[𝓝 t] α (N t) := by
    filter_upwards [Ioo_mem_nhds (hN t).1 (hN t).2] with s hs
    exact heq _ _ s (hN s) hs
  exact (hder (N t) t (hN t)).congr_of_eventuallyEq hev

end GlobalExistence

/-- A map `ℝ × E → G` that is continuous in time at each point and Lipschitz in space, with a
constant that is uniform on bounded time intervals, is jointly continuous. -/
theorem continuous_uncurry_of_lipschitzWith {E G : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace G] {g : ℝ → E → G} (h1 : ∀ x, Continuous fun t => g t x)
    (h2 : ∀ T : ℝ, ∃ L : ℝ≥0, ∀ t, |t| ≤ T → LipschitzWith L (g t)) :
    Continuous fun p : ℝ × E => g p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨t₀, x₀⟩ := p
  obtain ⟨L, hL⟩ := h2 (|t₀| + 1)
  have hcont : ContinuousOn (fun q : ℝ × E => g q.1 q.2)
      (Icc (-(|t₀| + 1)) (|t₀| + 1) ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun q : ℝ × E => g q.1 q.2) L
      (fun t ht => (hL t (abs_le.mpr ht)).lipschitzOnWith) (fun x _ => (h1 x).continuousOn)
  exact hcont.continuousAt (prod_mem_nhds
    (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀])) univ_mem)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E} {K K₂ : ℝ}

/-! ## The regularity class -/

namespace FlowField

/-- A flow field is differentiable. -/
theorem differentiable (hv : FlowField v K K₂) : Differentiable ℝ v :=
  hv.contDiff.differentiable (by norm_num)

/-- The bound on the first derivative is nonnegative. -/
theorem nonneg (hv : FlowField v K K₂) : 0 ≤ K :=
  (norm_nonneg _).trans (hv.fderiv_le 0)

/-- The bound on the second derivative is nonnegative. -/
theorem nonneg₂ (hv : FlowField v K K₂) : 0 ≤ K₂ :=
  (norm_nonneg _).trans (hv.fderiv_fderiv_le 0)

/-- The derivative of a flow field is `C¹`. -/
theorem contDiff_fderiv (hv : FlowField v K K₂) : ContDiff ℝ 1 (fderiv ℝ v) :=
  hv.contDiff.fderiv_right (by norm_num)

/-- The derivative of a flow field is continuous. -/
theorem continuous_fderiv (hv : FlowField v K K₂) : Continuous (fderiv ℝ v) :=
  hv.contDiff_fderiv.continuous

/-- The derivative of a flow field is differentiable. -/
theorem differentiable_fderiv (hv : FlowField v K K₂) : Differentiable ℝ (fderiv ℝ v) :=
  hv.contDiff_fderiv.differentiable_one

/-- A flow field is globally Lipschitz with constant `K`. -/
theorem lipschitzWith (hv : FlowField v K K₂) : LipschitzWith K.toNNReal v :=
  lipschitzWith_of_nnNorm_fderiv_le hv.differentiable fun x => by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K hv.nonneg]
    exact hv.fderiv_le x

/-- The derivative of a flow field is globally Lipschitz with constant `K₂`. -/
theorem lipschitzWith_fderiv (hv : FlowField v K K₂) :
    LipschitzWith K₂.toNNReal (fderiv ℝ v) :=
  lipschitzWith_of_nnNorm_fderiv_le hv.differentiable_fderiv fun x => by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K₂ hv.nonneg₂]
    exact hv.fderiv_fderiv_le x

/-- Lipschitz bound for a flow field. -/
theorem norm_sub_le (hv : FlowField v K K₂) (x y : E) : ‖v x - v y‖ ≤ K * ‖x - y‖ := by
  have h := hv.lipschitzWith.dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hv.nonneg] at h

/-- Lipschitz bound for the derivative of a flow field. -/
theorem norm_fderiv_sub_le (hv : FlowField v K K₂) (x y : E) :
    ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ K₂ * ‖x - y‖ := by
  have h := hv.lipschitzWith_fderiv.dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K₂ hv.nonneg₂] at h

/-- First-order Taylor remainder of a flow field. -/
theorem norm_sub_sub_fderiv_le (hv : FlowField v K K₂) (p q : E) :
    ‖v q - v p - fderiv ℝ v p (q - p)‖ ≤ K₂ * ‖q - p‖ ^ 2 := by
  have h := (convex_closedBall p ‖q - p‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (f := v) (φ := fderiv ℝ v p) (C := K₂ * ‖q - p‖) (x := p) (y := q)
    (fun x _ => hv.differentiable x)
    (fun x hx => (hv.norm_fderiv_sub_le x p).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx)
        hv.nonneg₂))
    (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm])
  rw [pow_two, ← mul_assoc]
  exact h

/-- The reversed field is in the same regularity class. -/
protected theorem neg (hv : FlowField v K K₂) : FlowField (fun x => -v x) K K₂ := by
  have h1 : fderiv ℝ (fun x => -v x) = fun x => -fderiv ℝ v x := funext fun x => fderiv_fun_neg
  refine ⟨hv.contDiff.neg, fun x => ?_, fun x => ?_⟩
  · rw [h1, norm_neg]
    exact hv.fderiv_le x
  · rw [h1, fderiv_fun_neg, norm_neg]
    exact hv.fderiv_fderiv_le x

end FlowField

/-! ## Existence, uniqueness and the group law -/

/-- **Existence of the global flow** of a flow field. -/
theorem exists_isFlowOf [CompleteSpace E] (hv : FlowField v K K₂) : ∃ φ, IsFlowOf v φ := by
  have h := fun x : E => exists_forall_hasDerivAt_of_lipschitzWith (f := fun _ => v)
    (K := K.toNNReal) (fun _ => hv.lipschitzWith) (fun _ => continuous_const) 0 x
  choose α hα0 hα using h
  exact ⟨fun t x => α x t, hα0, fun t x => hα x t⟩

namespace IsFlowOf

variable {φ : ℝ → E → E}

/-- Each orbit `t ↦ φ t x` is continuous. -/
theorem continuous_curve (hφ : IsFlowOf v φ) (x : E) : Continuous fun t => φ t x :=
  continuous_iff_continuousAt.mpr fun t => (hφ.hasDerivAt t x).continuousAt

/-- **Time reversal.** The flow of `-v` is `t ↦ φ (-t)`. -/
protected theorem neg (hφ : IsFlowOf v φ) : IsFlowOf (fun x => -v x) (fun t => φ (-t)) := by
  refine ⟨fun x => by simp [hφ.zero], fun t x => ?_⟩
  have h := (hφ.hasDerivAt (-t) x).scomp t (hasDerivAt_neg t)
  simpa [Function.comp_def] using h

/-- **Every integral curve is a flow line.** -/
theorem eq_of_curve (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {γ : ℝ → E}
    (hγ : ∀ s, HasDerivAt γ (v (γ s)) s) (t : ℝ) : γ t = φ t (γ 0) := by
  have h := ODE_solution_unique_univ (v := fun _ => v) (s := fun _ => univ) (K := K.toNNReal)
    (t₀ := 0) (f := γ) (g := fun s => φ s (γ 0))
    (fun _ => hv.lipschitzWith.lipschitzOnWith) (fun s => ⟨hγ s, mem_univ _⟩)
    (fun s => ⟨hφ.hasDerivAt s (γ 0), mem_univ _⟩) (hφ.zero _).symm
  exact congrFun h t

/-- **Uniqueness of the flow.** -/
theorem unique (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {ψ : ℝ → E → E}
    (hψ : IsFlowOf v ψ) : φ = ψ := by
  funext t x
  have h := hφ.eq_of_curve hv (γ := fun s => ψ s x) (fun s => hψ.hasDerivAt s x) t
  rw [hψ.zero] at h
  exact h.symm

/-- **Group law.** -/
theorem add_apply (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (s t : ℝ) (x : E) :
    φ (s + t) x = φ s (φ t x) := by
  have h := hφ.eq_of_curve hv (γ := fun r => φ (r + t) x)
    (fun r => (hφ.hasDerivAt (r + t) x).comp_add_const r t) s
  simpa using h

/-- The time-`-t` map is a left inverse of the time-`t` map. -/
theorem neg_apply (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x : E) :
    φ (-t) (φ t x) = x := by
  rw [← hφ.add_apply hv, neg_add_cancel, hφ.zero]

/-- The time-`-t` map is a right inverse of the time-`t` map. -/
theorem apply_neg (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x : E) :
    φ t (φ (-t) x) = x := by
  rw [← hφ.add_apply hv, add_neg_cancel, hφ.zero]

/-- Each time-`t` map of the flow is a bijection. -/
theorem bijective (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) :
    Function.Bijective (φ t) :=
  Function.bijective_iff_has_inverse.mpr ⟨φ (-t), hφ.neg_apply hv t, hφ.apply_neg hv t⟩

/-! ## Lipschitz dependence on the initial point and joint continuity -/

private lemma norm_sub_le_of_nonneg (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {t : ℝ}
    (ht : 0 ≤ t) (x y : E) : ‖φ t x - φ t y‖ ≤ Real.exp (K * t) * ‖x - y‖ := by
  have h := dist_le_of_trajectories_ODE (v := fun _ => v) (K := K.toNNReal)
    (f := fun s => φ s x) (g := fun s => φ s y) (a := 0) (b := t) (δ := ‖x - y‖)
    (fun _ => hv.lipschitzWith) (hφ.continuous_curve x).continuousOn
    (fun s _ => (hφ.hasDerivAt s x).hasDerivWithinAt)
    (hφ.continuous_curve y).continuousOn
    (fun s _ => (hφ.hasDerivAt s y).hasDerivWithinAt)
    (by rw [hφ.zero, hφ.zero, dist_eq_norm]) t ⟨ht, le_rfl⟩
  rw [dist_eq_norm, Real.coe_toNNReal K hv.nonneg, sub_zero, mul_comm] at h
  exact h

/-- **Lipschitz dependence on the initial point.** -/
theorem norm_sub_le (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x y : E) :
    ‖φ t x - φ t y‖ ≤ Real.exp (K * |t|) * ‖x - y‖ := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hφ.norm_sub_le_of_nonneg hv ht x y
  · have h := hφ.neg.norm_sub_le_of_nonneg hv.neg (t := -t) (by linarith) x y
    rw [abs_of_nonpos ht]
    simpa using h

/-- Each time-`t` map is Lipschitz. -/
theorem lipschitzWith (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) :
    LipschitzWith (Real.exp (K * |t|)).toNNReal (φ t) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact hφ.norm_sub_le hv t x y

/-- Each time-`t` map of the flow is continuous. -/
theorem continuous (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) : Continuous (φ t) :=
  (hφ.lipschitzWith hv t).continuous

/-- The time-`t` map of the flow as a homeomorphism; its inverse is the time-`-t` map. -/
def homeomorph (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) : E ≃ₜ E where
  toFun := φ t
  invFun := φ (-t)
  left_inv := hφ.neg_apply hv t
  right_inv := hφ.apply_neg hv t
  continuous_toFun := hφ.continuous hv t
  continuous_invFun := hφ.continuous hv (-t)

@[simp]
theorem coe_homeomorph (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) :
    ⇑(hφ.homeomorph hv t) = φ t :=
  rfl

@[simp]
theorem coe_homeomorph_symm (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) :
    ⇑(hφ.homeomorph hv t).symm = φ (-t) :=
  rfl

/-- **Joint continuity** of the flow in time and initial point. -/
theorem continuous_uncurry (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) :
    Continuous fun p : ℝ × E => φ p.1 p.2 := by
  refine continuous_uncurry_of_lipschitzWith hφ.continuous_curve fun T =>
    ⟨(Real.exp (K * T)).toNNReal, fun t ht => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
  refine (hφ.norm_sub_le hv t x y).trans ?_
  have hK := hv.nonneg
  gcongr

/-! ## Fixed points, translation equivariance, displacement -/

/-- Zeros of the field are fixed by the flow. -/
theorem apply_of_eq_zero (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {x : E} (hx : v x = 0)
    (t : ℝ) : φ t x = x := by
  have h := hφ.eq_of_curve hv (γ := fun _ => x)
    (fun s => by rw [hx]; exact hasDerivAt_const s x) t
  exact h.symm

/-- The flow commutes with every translation that leaves the field invariant. -/
theorem apply_add_of_periodic (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {τ : E}
    (hτ : ∀ y, v (y + τ) = v y) (t : ℝ) (x : E) : φ t (x + τ) = φ t x + τ := by
  have h := hφ.eq_of_curve hv (γ := fun s => φ s x + τ)
    (fun s => by rw [hτ]; exact (hφ.hasDerivAt s x).add_const τ) t
  simpa [hφ.zero] using h.symm

/-- A field bounded by `V` displaces points by at most `V |t|`. -/
theorem norm_apply_sub_le (hφ : IsFlowOf v φ) {V : ℝ} (hV : ∀ y, ‖v y‖ ≤ V) (t : ℝ) (x : E) :
    ‖φ t x - x‖ ≤ V * |t| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => φ s x) (f' := fun s => v (φ s x)) (C := V) (x := 0) (y := t)
    (fun s _ => (hφ.hasDerivAt s x).hasDerivWithinAt) (fun s _ => hV _) (mem_univ _) (mem_univ _)
  simpa [hφ.zero] using h

/-- If the field vanishes outside a closed ball, the flow maps the ball into itself. -/
theorem mapsTo_closedBall (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {c : E} {R : ℝ}
    (hout : ∀ y, y ∉ Metric.closedBall c R → v y = 0) (t : ℝ) :
    MapsTo (φ t) (Metric.closedBall c R) (Metric.closedBall c R) := by
  intro x hx
  by_contra hy
  have h1 : φ (-t) (φ t x) = φ t x := hφ.apply_of_eq_zero hv (hout _ hy) (-t)
  rw [hφ.neg_apply hv] at h1
  exact hy (h1 ▸ hx)

end IsFlowOf

end ThermalCrystals.Ground
