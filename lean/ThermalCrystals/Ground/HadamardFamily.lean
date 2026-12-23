module

public import ThermalCrystals.Ground.TagCoordinates
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # A smooth family is its value at `x = 0` plus `x` times a smooth family

For a family of derivatives on a product of two balls, `m 0 (x, y)` is `m 0 (0, y)` plus
`∑ i, x i • R i 0 (x, y)`, where `R i` is the average of the derivative in the `i`-th coordinate of
the first tag along the segment from `(0, y)` to `(x, y)`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology
namespace ThermalCrystals.Ground.LiftRegularity

/-- Continuous partial derivatives give differentiability. -/
private theorem hasFDerivAt_of_line {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Euclid n)} (openU : IsOpen U) {f : Euclid n → E} {g : Fin n → Euclid n → E}
    (deriv : ∀ i, ∀ z ∈ U,
      HasDerivAt (fun t : ℝ => f (z + t • EuclideanSpace.single i (1:ℝ))) (g i z) 0)
    (cont : ∀ i, ContinuousOn (g i) U) {z : Euclid n} (hz : z ∈ U) :
    HasFDerivAt f (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g i z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set ε : ℝ := c / ((n : ℝ) + 1) with hε
  have εpos : 0 < ε := div_pos hc (Nat.cast_add_one_pos n)
  have near : ∀ᶠ w in 𝓝 z, w ∈ U ∧ ∀ i, ‖g i w - g i z‖ ≤ ε := by
    refine (openU.eventually_mem hz).and (eventually_all.mpr fun i => ?_)
    have lim := (cont i).continuousAt (openU.mem_nhds hz)
    filter_upwards [lim.tendsto.eventually (closedBall_mem_nhds (g i z) εpos)] with w hw
    rwa [dist_eq_norm] at hw
  obtain ⟨δ, δpos, ball⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [Metric.ball_mem_nhds (0 : Euclid n) δpos] with h hh
  rw [mem_ball_zero_iff] at hh
  set e : Fin n → Euclid n := fun i => EuclideanSpace.single i (1:ℝ) with he
  set p : ℕ → Euclid n := fun k => z + ∑ j : Fin n, if j.val < k then h j • e j else 0 with hp
  have coord (k : ℕ) (i : Fin n) : (p k - z) i = if i.val < k then h i else 0 := by
    have each (j : Fin n) : (if j.val < k then h j • e j else 0 : Euclid n) i =
        if i = j then (if i.val < k then h i else 0) else 0 := by
      by_cases ij : i = j
      · subst ij
        simp only [ite_true]
        split_ifs <;> simp [he]
      · split_ifs <;> simp [he, ij]
    simp only [hp, add_sub_cancel_left, WithLp.ofLp_sum, Finset.sum_apply, each,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have small (v : Euclid n) (le : ∀ i, |v i| ≤ |h i|) : ‖v‖ ≤ ‖h‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le i) 2
  have inside (k : Fin n) (t : ℝ) (ht : t ∈ uIcc (0:ℝ) (h k)) :
      dist (p k.val + t • e k) z < δ := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (small _ fun i => ?_) hh
    have value : (p k.val + t • e k - z) i = (p k.val - z) i + if i = k then t else 0 := by
      rw [add_sub_right_comm]
      simp [he, PiLp.single_apply]
    have bound : |t| ≤ |h k| := by
      simpa using abs_sub_left_of_mem_uIcc ht
    rw [value, coord]
    by_cases ik : i = k
    · subst ik
      simpa using bound
    · rw [ite_eq_right ik, add_zero]
      split_ifs
      · exact le_rfl
      · simp
  have step (k : Fin n) : ‖f (p (k.val + 1)) - f (p k.val) - h k • g k z‖ ≤ ε * ‖h‖ := by
    have next : p (k.val + 1) = p k.val + h k • e k := by
      refine eq_add_of_sub_eq' ?_
      ext i
      have l : (p (k.val + 1) - p k.val) i = (p (k.val + 1) - z) i - (p k.val - z) i := by simp
      rw [l, coord, coord]
      by_cases ik : i = k
      · subst ik
        simp [he]
      · have : i.val < k.val + 1 ↔ i.val < k.val := by
          have : i.val ≠ k.val := fun h => ik (Fin.ext h)
          omega
        simp [this, he, ik]
    have line (t : ℝ) (ht : t ∈ uIcc (0:ℝ) (h k)) :
        HasDerivAt (fun s : ℝ => f (p k.val + s • e k) - s • g k z)
          (g k (p k.val + t • e k) - g k z) t := by
      have mem := (ball (inside k t ht)).1
      have h0 : HasDerivAt (fun s : ℝ => f (p k.val + t • e k + s • e k))
          (g k (p k.val + t • e k)) (t - t) := by
        rw [sub_self]
        exact deriv k _ mem
      have shifted : HasDerivAt (fun s : ℝ => f (p k.val + s • e k))
          (g k (p k.val + t • e k)) t := by
        refine (h0.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        change f (p k.val + s • e k) = f (p k.val + t • e k + (s - t) • e k)
        rw [sub_smul]
        congr 1
        abel
      exact (shifted.sub ((hasDerivAt_id t).smul_const (g k z))).congr_deriv (by rw [one_smul])
    have mean := (convex_uIcc (0:ℝ) (h k)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => f (p k.val + s • e k) - s • g k z)
      (f' := fun t => g k (p k.val + t • e k) - g k z) (C := ε)
      (fun t ht => (line t ht).hasDerivWithinAt) (fun t ht => (ball (inside k t ht)).2 k)
      left_mem_uIcc right_mem_uIcc
    simp only [zero_smul, add_zero, sub_zero] at mean
    rw [next, sub_right_comm]
    refine mean.trans (mul_le_mul_of_nonneg_left ?_ εpos.le)
    exact PiLp.norm_apply_le h k
  have start : p 0 = z := by simp [hp]
  have stop : p n = z + h := by
    have : ∑ j : Fin n, h j • e j = h := by
      simpa [he] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h
    simp only [hp, Fin.is_lt, ite_true, this]
  have telescope : ∑ k : Fin n, (f (p (k.val + 1)) - f (p k.val)) = f (z + h) - f z := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (p (k + 1)) - f (p k)),
      Finset.sum_range_sub (fun k => f (p k)), start, stop]
  have apply : (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g i z)) h =
      ∑ i, h i • g i z := by
    simp [sum_apply]
  rw [apply, ← telescope, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => step k).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [hε, mul_div_assoc', div_le_iff₀ (Nat.cast_add_one_pos n), mul_comm c]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc.le

/-- A smooth family is its value at `x = 0` plus `x` times a smooth family with one derivative
fewer. -/
theorem SmoothFamily.hadamard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ρ σ C : ℝ} {N : ℕ} {m : Multiset (Fin 6) → Euclid 6 → E}
    (h : SmoothFamily (tagBall ρ σ) (N + 1) C m) :
    ∃ (m₀ : Multiset (Fin 6) → Euclid 6 → E) (R : Fin 3 → Multiset (Fin 6) → Euclid 6 → E),
      SmoothFamily (tagBall ρ σ) (N + 1) C m₀ ∧ (∀ i, SmoothFamily (tagBall ρ σ) N C (R i)) ∧
      (∀ c z z', tagY z = tagY z' → m₀ c z = m₀ c z') ∧
      ∀ z ∈ tagBall ρ σ, m 0 z = m₀ 0 z + ∑ i, tagX z i • R i 0 z := by
  classical
  set U := tagBall ρ σ with hU
  have openU : IsOpen U := isOpen_tagBall ρ σ
  -- the two halves of a point
  set A : Euclid 6 →L[ℝ] Euclid 6 :=
    (jointTagCoords.symm : Phys × Phys →L[ℝ] Euclid 6).comp
      ((ContinuousLinearMap.inl ℝ Phys Phys).comp tagX) with hA
  set B : Euclid 6 →L[ℝ] Euclid 6 :=
    (jointTagCoords.symm : Phys × Phys →L[ℝ] Euclid 6).comp
      ((ContinuousLinearMap.inr ℝ Phys Phys).comp tagY) with hB
  have tags (t : ℝ) (z : Euclid 6) :
      tagX (t • A z + B z) = t • tagX z ∧ tagY (t • A z + B z) = tagY z := by
    have joint : jointTagCoords (t • A z + B z) = (t • tagX z, tagY z) := by
      rw [map_add, map_smul]
      change t • jointTagCoords (jointTagCoords.symm (tagX z, 0)) +
        jointTagCoords (jointTagCoords.symm (0, tagY z)) = _
      rw [jointTagCoords.apply_symm_apply, jointTagCoords.apply_symm_apply, Prod.smul_mk, smul_zero,
        Prod.mk_add_mk, add_zero, zero_add]
    refine ⟨?_, ?_⟩
    · change (jointTagCoords (t • A z + B z)).1 = t • tagX z
      rw [joint]
    · change (jointTagCoords (t • A z + B z)).2 = tagY z
      rw [joint]
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : Euclid 6) (hz : z ∈ U) : t • A z + B z ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [(tags t z).1, norm_smul, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz.1
    · rw [(tags t z).2]
      exact hz.2
  have memB (z : Euclid 6) (hz : z ∈ U) : B z ∈ U := by
    simpa using mem 0 (left_mem_Icc.mpr zero_le_one) z hz
  have whole (z : Euclid 6) : A z + B z = z := by
    apply jointTagCoords.injective
    have := tags 1 z
    rw [one_smul, one_smul] at this
    exact Prod.ext this.1 this.2
  -- letters
  have BX (k : Fin 3) : B (EuclideanSpace.single (letterX k) (1:ℝ)) = 0 := by
    change jointTagCoords.symm (0, tagY (EuclideanSpace.single (letterX k) (1:ℝ))) = 0
    rw [tagY_single_letterX]
    exact map_zero _
  have AY (k : Fin 3) : A (EuclideanSpace.single (letterY k) (1:ℝ)) = 0 := by
    change jointTagCoords.symm (tagX (EuclideanSpace.single (letterY k) (1:ℝ)), 0) = 0
    rw [tagX_single_letterY]
    exact map_zero _
  have split (z : Euclid 6) : A z + B z = z := whole z
  have BY (k : Fin 3) : B (EuclideanSpace.single (letterY k) (1:ℝ)) =
      EuclideanSpace.single (letterY k) 1 := by
    have := split (EuclideanSpace.single (letterY k) (1:ℝ))
    rwa [AY, zero_add] at this
  have AX (k : Fin 3) : A (EuclideanSpace.single (letterX k) (1:ℝ)) =
      EuclideanSpace.single (letterX k) 1 := by
    have := split (EuclideanSpace.single (letterX k) (1:ℝ))
    rwa [BX, add_zero] at this
  set first : Fin 6 → Prop := fun i => i.val < 3 with hfirst
  have firstX (k : Fin 3) : first (letterX k) := k.isLt
  have firstY (k : Fin 3) : ¬first (letterY k) := by
    simp only [hfirst, Fin.val_natAdd]
    omega
  set m₀ : Multiset (Fin 6) → Euclid 6 → E := fun c z =>
    if c.countP first = 0 then m c (B z) else 0 with hm₀
  set R : Fin 3 → Multiset (Fin 6) → Euclid 6 → E := fun i c z =>
    ∫ t in (0:ℝ)..1, t ^ c.countP first • m (letterX i ::ₘ c) (t • A z + B z) with hR
  have Cpos (c : Multiset (Fin 6)) (hc : c.card ≤ N + 1) (z : Euclid 6) (hz : z ∈ U) : 0 ≤ C :=
    (norm_nonneg _).trans (h.bound c hc z hz)
  -- the integrand of the remainder
  have path (d : Multiset (Fin 6)) (hd : d.card ≤ N + 1) (p : ℕ) (z : Euclid 6) (hz : z ∈ U) :
      ContinuousOn (fun t : ℝ => t ^ p • m d (t • A z + B z)) (Icc 0 1) := by
    refine (continuous_pow p).continuousOn.smul ((h.cont d hd).comp ?_ fun t ht => mem t ht z hz)
    exact ((continuous_id.smul continuous_const).add continuous_const).continuousOn
  have small (d : Multiset (Fin 6)) (hd : d.card ≤ N + 1) (p : ℕ) (z : Euclid 6) (hz : z ∈ U)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖t ^ p • m d (t • A z + B z)‖ ≤ C := by
    rw [norm_smul, norm_pow, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
      (h.bound d hd _ (mem t ht z hz))
  have unit : uIoc (0:ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have meas (d : Multiset (Fin 6)) (hd : d.card ≤ N + 1) (p : ℕ) (z : Euclid 6) (hz : z ∈ U) :
      AEStronglyMeasurable (fun t : ℝ => t ^ p • m d (t • A z + B z))
        (volume.restrict (uIoc (0:ℝ) 1)) :=
    ((path d hd p z hz).mono unit).aestronglyMeasurable measurableSet_uIoc
  refine ⟨m₀, R, ⟨?_, ?_, ?_⟩, fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc
    by_cases none : c.countP first = 0
    · simp only [hm₀, none, ite_true]
      exact (h.cont c hc).comp B.continuous.continuousOn memB
    · simp only [hm₀, none, ite_false]
      exact continuousOn_const
  · intro c hc z hz
    by_cases none : c.countP first = 0
    · simp only [hm₀, none, ite_true]
      exact h.bound c hc _ (memB z hz)
    · simp only [hm₀, none, ite_false, norm_zero]
      exact Cpos c hc z hz
  · intro i c hc z hz
    rcases letter_cases i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have value : m₀ (letterX k ::ₘ c) z = 0 := by
        simp only [hm₀, Multiset.countP_cons_of_pos (s := c) (firstX k), Nat.succ_ne_zero,
          ite_false]
      have constant : (fun t : ℝ => m₀ c (z + t • EuclideanSpace.single (letterX k) (1:ℝ))) =
          fun _ => m₀ c z := by
        funext t
        simp only [hm₀, map_add, map_smul, BX, smul_zero, add_zero]
      rw [value, constant]
      exact hasDerivAt_const _ _
    · have count : (letterY k ::ₘ c).countP first = c.countP first :=
        Multiset.countP_cons_of_neg (s := c) (firstY k)
      by_cases none : c.countP first = 0
      · have moved : (fun t : ℝ => m₀ c (z + t • EuclideanSpace.single (letterY k) (1:ℝ))) =
            fun t => m c (B z + t • EuclideanSpace.single (letterY k) (1:ℝ)) := by
          funext t
          simp only [hm₀, none, ite_true, map_add, map_smul, BY]
        have value : m₀ (letterY k ::ₘ c) z = m (letterY k ::ₘ c) (B z) := by
          simp only [hm₀, count, none, ite_true]
        rw [moved, value]
        exact h.deriv _ c hc _ (memB z hz)
      · have zero : (fun t : ℝ => m₀ c (z + t • EuclideanSpace.single (letterY k) (1:ℝ))) =
            fun _ => (0:E) := by
          funext t
          simp only [hm₀, none, ite_false]
        have value : m₀ (letterY k ::ₘ c) z = 0 := by
          simp only [hm₀, count, none, ite_false]
        rw [zero, value]
        exact hasDerivAt_const _ _
  · intro c hc z hz
    have hd : (letterX i ::ₘ c).card ≤ N + 1 := by rw [Multiset.card_cons]; omega
    refine ContinuousAt.continuousWithinAt ?_
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C)
      ((openU.eventually_mem hz).mono fun w hw => meas _ hd _ w hw)
      ((openU.eventually_mem hz).mono fun w hw =>
        Eventually.of_forall fun t ht => small _ hd _ w hw t (unit ht))
      intervalIntegrable_const (Eventually.of_forall fun t ht => ?_)
    have point := (h.cont _ hd).continuousAt (openU.mem_nhds (mem t (unit ht) z hz))
    have inner : ContinuousAt (fun w => t • A w + B w) z :=
      ((A.continuous.const_smul t).add B.continuous).continuousAt
    exact (point.comp (x := z) (f := fun w => t • A w + B w) inner).const_smul (t ^ c.countP first)
  · intro c hc z hz
    have hd : (letterX i ::ₘ c).card ≤ N + 1 := by rw [Multiset.card_cons]; omega
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := C)
      (f := fun t => t ^ c.countP first • m (letterX i ::ₘ c) (t • A z + B z))
      fun t ht => small _ hd _ z hz t (unit ht)
    simpa using this
  · intro i' c hc z hz
    set d := letterX i ::ₘ c with hdd
    have hd : d.card ≤ N := by rw [hdd, Multiset.card_cons]; omega
    have hd1 : d.card ≤ N + 1 := by omega
    set e : Euclid 6 := EuclideanSpace.single i' (1:ℝ) with he
    set w : ℝ → ℝ := fun t => if first i' then t else 1 with hw
    have direction (t : ℝ) : t • A e + B e = w t • e := by
      rcases letter_cases i' with ⟨k, hk⟩ | ⟨k, hk⟩
      · simp only [hw, he, hk, AX, BX, add_zero, firstX k, ite_true]
      · simp only [hw, he, hk, AY, BY, smul_zero, zero_add, firstY k, ite_false, one_smul]
    have count : (i' ::ₘ c).countP first =
        c.countP first + if first i' then 1 else 0 := Multiset.countP_cons _ _ _
    have weight (t : ℝ) : t ^ c.countP first * w t = t ^ (i' ::ₘ c).countP first := by
      rw [count, pow_add]
      simp only [hw]
      split_ifs <;> simp
    have swap : i' ::ₘ d = letterX i ::ₘ (i' ::ₘ c) := Multiset.cons_swap _ _ _
    have hd' : (i' ::ₘ d).card ≤ N + 1 := by rw [Multiset.card_cons]; omega
    have hd'' : (letterX i ::ₘ (i' ::ₘ c)).card ≤ N + 1 := swap ▸ hd'
    obtain ⟨δ, δpos, ball⟩ := Metric.isOpen_iff.mp
      (openU.preimage (f := fun s : ℝ => z + s • e)
        (continuous_const.add (continuous_id.smul continuous_const))) 0 (by simpa using hz)
    have inside (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) δ) : z + s • e ∈ U := ball hs
    have moved (s t : ℝ) : t • A (z + s • e) + B (z + s • e) =
        (t • A z + B z) + (s * w t) • e := by
      rw [map_add, map_add, map_smul, map_smul, mul_smul, ← direction, smul_add, smul_add,
        smul_comm t s]
      abel
    have derivative (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) δ) :
        HasDerivAt (fun s : ℝ => t ^ c.countP first • m d (t • A (z + s • e) + B (z + s • e)))
          (t ^ (i' ::ₘ c).countP first •
            m (letterX i ::ₘ (i' ::ₘ c)) (t • A (z + s • e) + B (z + s • e))) s := by
      set q := t • A z + B z with hq
      have point : q + (s * w t) • e ∈ U := by
        rw [← moved]
        exact mem t ht _ (inside s hs)
      have h0 : HasDerivAt (fun τ : ℝ => m d (q + (s * w t) • e + τ • e))
          (m (i' ::ₘ d) (q + (s * w t) • e)) (s * w t - s * w t) := by
        rw [sub_self]
        exact h.deriv i' d (by omega) _ point
      have line : HasDerivAt (fun τ : ℝ => m d (q + τ • e))
          (m (i' ::ₘ d) (q + (s * w t) • e)) (s * w t) := by
        refine (h0.comp_sub_const (s * w t) (s * w t)).congr_of_eventuallyEq
          (Eventually.of_forall fun τ => ?_)
        change m d (q + τ • e) = m d (q + (s * w t) • e + (τ - s * w t) • e)
        rw [sub_smul]
        congr 1
        abel
      have scale : HasDerivAt (fun s : ℝ => s * w t) (w t) s := by
        simpa using (hasDerivAt_id s).mul_const (w t)
      have total := (line.scomp s scale).const_smul (t ^ c.countP first)
      rw [smul_smul, weight, swap, ← moved] at total
      refine total.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      change t ^ c.countP first • m d (t • A (z + x • e) + B (z + x • e)) =
        t ^ c.countP first • m d (q + (x * w t) • e)
      rw [moved]
    have nbhd : Metric.ball (0:ℝ) δ ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ δpos
    have result := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume) (a := (0:ℝ)) (b := 1) (x₀ := (0:ℝ))
      (F := fun s t => t ^ c.countP first • m d (t • A (z + s • e) + B (z + s • e)))
      (F' := fun s t => t ^ (i' ::ₘ c).countP first •
        m (letterX i ::ₘ (i' ::ₘ c)) (t • A (z + s • e) + B (z + s • e)))
      (bound := fun _ => C) nbhd
      (Filter.mem_of_superset nbhd fun s hs => meas _ hd1 _ _ (inside s hs))
      (by
        refine (intervalIntegrable_iff.mpr ?_)
        refine IntegrableOn.mono_set ?_ unit
        exact ((path d hd1 _ _ (inside 0 (Metric.mem_ball_self δpos))).integrableOn_compact
          isCompact_Icc))
      (meas _ hd'' _ _ (inside 0 (Metric.mem_ball_self δpos)))
      (Eventually.of_forall fun t ht s hs => small _ hd'' _ _ (inside s hs) t (unit ht))
      intervalIntegrable_const
      (Eventually.of_forall fun t ht s hs => derivative t (unit ht) s hs)).2
    simpa only [hR, zero_smul, add_zero] using result
  · intro c z z' same
    have : B z = B z' := by
      change jointTagCoords.symm (0, tagY z) = jointTagCoords.symm (0, tagY z')
      rw [same]
    simp only [hm₀, this]
  · intro z hz
    have differential (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun t : ℝ => m 0 (t • A z + B z))
          (∑ k, tagX z k • m (letterX k ::ₘ 0) (t • A z + B z)) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have full := hasFDerivAt_of_line openU (f := m 0)
        (g := fun i => m (i ::ₘ 0))
        (fun i w hw => h.deriv i 0 (by simp) w hw)
        (fun i => h.cont _ (by simp)) (mem t ht z hz)
      have line : HasDerivAt (fun t : ℝ => t • A z + B z) (A z) t := by
        simpa using ((hasDerivAt_id t).smul_const (A z)).add_const (B z)
      refine (full.comp_hasDerivAt t line).congr_deriv ?_
      have coordX (k : Fin 3) : (A z) (letterX k) = tagX z k := by
        have := (tags 1 z).1
        rw [one_smul, one_smul, map_add] at this
        have zero : tagX (B z) = 0 := by
          have := (tags 0 z).1
          rwa [zero_smul, zero_smul, zero_add] at this
        rw [zero, add_zero] at this
        exact congrArg (fun v : Phys => v k) this
      have coordY (k : Fin 3) : (A z) (letterY k) = 0 := by
        have zero : tagY (B z) = tagY z := by
          have := (tags 0 z).2
          rwa [zero_smul, zero_add] at this
        have total : tagY (A z + B z) = tagY z := by rw [whole]
        rw [map_add, zero] at total
        have vanish : tagY (A z) = 0 := by simpa using total
        exact congrArg (fun v : Phys => v k) vanish
      rw [sum_apply]
      change ∑ i : Fin (3 + 3), (A z) i • m (i ::ₘ 0) (t • A z + B z) = _
      rw [Fin.sum_univ_add]
      simp only [coordX, coordY, zero_smul, Finset.sum_const_zero, add_zero]
    have each (k : Fin 3) : IntervalIntegrable
        (fun t : ℝ => tagX z k • m (letterX k ::ₘ 0) (t • A z + B z)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      have := path (letterX k ::ₘ 0) (by simp) 0 z hz
      simp only [pow_zero, one_smul] at this
      exact this.const_smul _
    have total := intervalIntegral.integral_eq_sub_of_hasDerivAt differential
      (by
        have := IntervalIntegrable.sum Finset.univ fun k _ => each k
        simpa only [Finset.sum_fn] using this)
    rw [intervalIntegral.integral_finsetSum fun k _ => each k] at total
    have value (k : Fin 3) :
        (∫ t in (0:ℝ)..1, tagX z k • m (letterX k ::ₘ 0) (t • A z + B z)) =
          tagX z k • R k 0 z := by
      rw [intervalIntegral.integral_smul]
      simp only [hR, Multiset.countP_zero, pow_zero, one_smul]
    simp only [value, one_smul, zero_smul, zero_add, whole] at total
    have start : m₀ 0 z = m 0 (B z) := by
      simp only [hm₀, Multiset.countP_zero, ite_true]
    rw [start, total]
    abel

end ThermalCrystals.Ground.LiftRegularity
