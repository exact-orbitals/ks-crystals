import ThermalCrystals.Ground.LogShellInterval
import ThermalCrystals.Ground.LogShellRadialNorm

/-! # Shell rates: L² rates on logarithmic windows -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

namespace ThermalCrystals.Ground.ShellRates

variable {H : Type*} [NormedAddCommGroup H]

/-- The log window of the physical shell `t/2 ≤ r ≤ 2t`. -/
def win (t : ℝ) : Set ℝ := Icc (Real.log t - Real.log 2) (Real.log t + Real.log 2)

/-- `F` lies in L² on every window `win t` with `0 < t ≤ T`, with squared norm `≤ (A t^α)²`. -/
def WinRate (F : ℝ → H) (T A α : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ T →
    MemLp F 2 (volume.restrict (win t)) ∧ ∫ s in win t, ‖F s‖ ^ 2 ≤ (A * t ^ α) ^ 2

private lemma sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  pow_le_pow_left₀ ha hab 2

private lemma int_sq {F : ℝ → H} {μ : Measure ℝ} (h : MemLp F 2 μ) :
    Integrable (fun x => ‖F x‖ ^ 2) μ :=
  h.integrable_norm_pow two_ne_zero

variable [NormedSpace ℝ H] in
private lemma mul_win {F : ℝ → H} {E : ℝ → ℝ} {t K : ℝ} (hE : Continuous E)
    (hb : ∀ s ∈ win t, |E s| ≤ K) (m : MemLp F 2 (volume.restrict (win t))) :
    MemLp (fun s => E s • F s) 2 (volume.restrict (win t)) ∧
      ∫ s in win t, ‖E s • F s‖ ^ 2 ≤ K ^ 2 * ∫ s in win t, ‖F s‖ ^ 2 := by
  have hae : ∀ᵐ s ∂(volume.restrict (win t)), ‖E s • F s‖ ≤ K * ‖F s‖ := by
    refine (ae_restrict_iff' (measurableSet_Icc : MeasurableSet (win t))).2
      (Eventually.of_forall fun s hs => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb s hs) (norm_nonneg _)
  refine ⟨m.of_le_mul (hE.aestronglyMeasurable.smul m.aestronglyMeasurable) hae, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity)
    ((int_sq m).const_mul _) (hae.mono fun s hs => ?_)
  dsimp only
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hs 2

private lemma memLp_chain {F : ℝ → H} {T A α : ℝ} (hF : WinRate F T A α) (n : ℕ) :
    ∀ t, 0 < t → t ≤ T → MemLp F 2 (volume.restrict
      (Icc (Real.log t - (n + 1) * Real.log 2) (Real.log t + Real.log 2))) := by
  have hl := Real.log_pos one_lt_two
  induction n with
  | zero =>
    intro t ht htT
    simpa [win] using (hF t ht htT).1
  | succ n ih =>
    intro t ht htT
    have h2 := ih (t / 2) (by positivity) (by linarith)
    rw [Real.log_div ht.ne' two_ne_zero] at h2
    have hsub : Icc (Real.log t - ((n + 1 : ℕ) + 1) * Real.log 2) (Real.log t + Real.log 2) ⊆
        Icc (Real.log t - Real.log 2 - (n + 1) * Real.log 2)
          (Real.log t - Real.log 2 + Real.log 2) ∪ win t := by
      rintro s ⟨h1, h3⟩
      push_cast at h1
      by_cases hs : s ≤ Real.log t - Real.log 2 + Real.log 2
      · exact Or.inl ⟨by linarith, hs⟩
      · exact Or.inr ⟨by linarith, h3⟩
    exact (h2.add_measure (hF t ht htT).1).mono_measure
      ((Measure.restrict_mono hsub le_rfl).trans (Measure.restrict_union_le _ _))

private lemma memLp_Ioo_aux {F : ℝ → H} {T A α : ℝ} (hT : 0 < T) (hF : WinRate F T A α) (a : ℝ) :
    MemLp F 2 (volume.restrict (Ioo (Real.log a) (Real.log (2 * T)))) := by
  have hl := Real.log_pos one_lt_two
  obtain ⟨n, hn⟩ := exists_nat_gt ((Real.log T - Real.log a) / Real.log 2)
  rw [div_lt_iff₀ hl] at hn
  refine (memLp_chain hF n T hT le_rfl).mono_measure (Measure.restrict_mono ?_ le_rfl)
  rw [Real.log_mul two_ne_zero hT.ne']
  exact Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith))

/-- Restricting the range of windows. -/
theorem WinRate.mono {F : ℝ → H} {T T' A A' α : ℝ} (h : WinRate F T A α) (hT : T' ≤ T)
    (hA : A ≤ A') (hA0 : 0 ≤ A) : WinRate F T' A' α := by
  intro t ht htT
  obtain ⟨h1, h2⟩ := h t ht (htT.trans hT)
  exact ⟨h1, h2.trans (sq_mono (mul_nonneg hA0 (Real.rpow_nonneg ht.le _))
    (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg ht.le _)))⟩

/-- Extend a rate from windows up to `T₀` to windows up to `T`, using a cruder rate `β` there.
The constant is chosen before the space. -/
theorem WinRate.extend {T₀ T α β : ℝ} (hT₀ : 0 < T₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (F : ℝ → H)
      (A : ℝ), 0 ≤ A → WinRate F T₀ A α → WinRate F T A β → WinRate F T (C * A) α := by
  set K := max (T₀ ^ (β - α)) (T ^ (β - α))
  refine ⟨max 1 K, le_max_left _ _, fun H _ _ F A hA h₀ h₁ t ht htT => ?_⟩
  have hp : 0 ≤ A * t ^ α := mul_nonneg hA (Real.rpow_nonneg ht.le _)
  rcases le_or_gt t T₀ with htT₀ | htT₀
  · obtain ⟨m, b⟩ := h₀ t ht htT₀
    refine ⟨m, b.trans (sq_mono hp ?_)⟩
    rw [mul_assoc]
    exact le_mul_of_one_le_left hp (le_max_left _ _)
  · obtain ⟨m, b⟩ := h₁ t ht htT
    refine ⟨m, b.trans (sq_mono (mul_nonneg hA (Real.rpow_nonneg ht.le _)) ?_)⟩
    have hk : t ^ (β - α) ≤ K := by
      rcases le_total 0 (β - α) with h | h
      · exact (Real.rpow_le_rpow ht.le htT h).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hT₀ htT₀.le h).trans (le_max_left _ _)
    have : t ^ β = t ^ (β - α) * t ^ α := by rw [← Real.rpow_add ht, sub_add_cancel]
    rw [this]
    calc A * (t ^ (β - α) * t ^ α) = t ^ (β - α) * (A * t ^ α) := by ring
      _ ≤ max 1 K * (A * t ^ α) :=
          mul_le_mul_of_nonneg_right (hk.trans (le_max_right _ _)) hp
      _ = _ := by ring

/-- A rate `α` gives every weaker rate `α' ≤ α`. The constant is chosen before the space. -/
theorem WinRate.weaken {T α α' : ℝ} (hα : α' ≤ α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (F : ℝ → H)
      (A : ℝ), 0 ≤ A → WinRate F T A α → WinRate F T (C * A) α' := by
  refine ⟨max 1 (T ^ (α - α')), le_max_left _ _, fun H _ _ F A hA h t ht htT => ?_⟩
  obtain ⟨m, b⟩ := h t ht htT
  have hp : 0 ≤ A * t ^ α' := mul_nonneg hA (Real.rpow_nonneg ht.le _)
  refine ⟨m, b.trans (sq_mono (mul_nonneg hA (Real.rpow_nonneg ht.le _)) ?_)⟩
  have hk : t ^ (α - α') ≤ T ^ (α - α') := Real.rpow_le_rpow ht.le htT (by linarith)
  have : t ^ α = t ^ (α - α') * t ^ α' := by rw [← Real.rpow_add ht, sub_add_cancel]
  rw [this]
  calc A * (t ^ (α - α') * t ^ α') = t ^ (α - α') * (A * t ^ α') := by ring
    _ ≤ max 1 (T ^ (α - α')) * (A * t ^ α') :=
        mul_le_mul_of_nonneg_right (hk.trans (le_max_right _ _)) hp
    _ = _ := by ring

theorem WinRate.add {F G : ℝ → H} {T A A' α : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hF : WinRate F T A α) (hG : WinRate G T A' α) : WinRate (F + G) T (2 * (A + A')) α := by
  intro t ht htT
  obtain ⟨mF, bF⟩ := hF t ht htT
  obtain ⟨mG, bG⟩ := hG t ht htT
  refine ⟨mF.add mG, ?_⟩
  have hp : 0 ≤ t ^ α := Real.rpow_nonneg ht.le _
  have hi := ((int_sq mF).const_mul 2).add ((int_sq mG).const_mul 2)
  calc ∫ s in win t, ‖(F + G) s‖ ^ 2 ≤ ∫ s in win t, (2 * ‖F s‖ ^ 2 + 2 * ‖G s‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity) hi
          (Eventually.of_forall fun s => ?_)
        have := norm_add_le (F s) (G s)
        simp only [Pi.add_apply]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) this 2, sq_nonneg (‖F s‖ - ‖G s‖)]
    _ = 2 * (∫ s in win t, ‖F s‖ ^ 2) + 2 * ∫ s in win t, ‖G s‖ ^ 2 := by
        rw [integral_add ((int_sq mF).const_mul 2) ((int_sq mG).const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (A * t ^ α) ^ 2 + 2 * (A' * t ^ α) ^ 2 := by linarith
    _ ≤ (2 * (A + A') * t ^ α) ^ 2 := by
        nlinarith [mul_nonneg hA hp, mul_nonneg hA' hp, mul_nonneg (mul_nonneg hA hp) (mul_nonneg hA' hp)]

theorem WinRate.finset_sum {ι : Type*} (S : Finset ι) {F : ι → ℝ → H} {T α : ℝ} {A : ι → ℝ}
    (hA : ∀ i ∈ S, 0 ≤ A i) (hF : ∀ i ∈ S, WinRate (F i) T (A i) α) :
    WinRate (fun s => ∑ i ∈ S, F i s) T (2 ^ S.card * ∑ i ∈ S, A i) α := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro t ht htT
    refine ⟨?_, by simp⟩
    simp
  | insert a S haS ih =>
    have hA' : ∀ i ∈ S, 0 ≤ A i := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hrest := ih hA' fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ S, A i := Finset.sum_nonneg hA'
    have ha0 := hA a (Finset.mem_insert_self a S)
    have hpow : (1 : ℝ) ≤ 2 ^ S.card := one_le_pow₀ (by norm_num)
    have h2 := WinRate.add ha0 (mul_nonneg (by positivity) hsum0)
      (hF a (Finset.mem_insert_self a S)) hrest
    have heq : (fun s => ∑ i ∈ insert a S, F i s) = F a + fun s => ∑ i ∈ S, F i s := by
      funext s; simp [Finset.sum_insert haS]
    rw [heq, Finset.card_insert_of_notMem haS, Finset.sum_insert haS]
    refine h2.mono le_rfl ?_ (by nlinarith)
    rw [pow_succ]
    nlinarith [mul_nonneg ha0 (sub_nonneg.2 hpow)]

variable [NormedSpace ℝ H] in
theorem WinRate.clm {F : ℝ → H} {T A α : ℝ} (L : H →L[ℝ] H) (hF : WinRate F T A α) :
    WinRate (fun s => L (F s)) T (‖L‖ * A) α := by
  intro t ht htT
  obtain ⟨m, b⟩ := hF t ht htT
  refine ⟨L.comp_memLp' m, ?_⟩
  calc ∫ s in win t, ‖L (F s)‖ ^ 2 ≤ ∫ s in win t, ‖L‖ ^ 2 * ‖F s‖ ^ 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity)
          ((int_sq m).const_mul _) (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (F s)) 2
    _ = ‖L‖ ^ 2 * ∫ s in win t, ‖F s‖ ^ 2 := integral_const_mul _ _
    _ ≤ ‖L‖ ^ 2 * (A * t ^ α) ^ 2 := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

variable [NormedSpace ℝ H] in
/-- A continuous bounded multiplier. -/
theorem WinRate.smul_bounded {F : ℝ → H} {E : ℝ → ℝ} {T A α M : ℝ} (hE : Continuous E)
    (hEM : ∀ s, s ≤ Real.log T + Real.log 2 → |E s| ≤ M)
    (hF : WinRate F T A α) : WinRate (fun s => E s • F s) T (M * A) α := by
  intro t ht htT
  obtain ⟨m, b⟩ := hF t ht htT
  have hb : ∀ s ∈ win t, |E s| ≤ M := fun s hs =>
    hEM s (hs.2.trans (by linarith [Real.log_le_log ht htT]))
  obtain ⟨m', b'⟩ := mul_win hE hb m
  refine ⟨m', b'.trans ?_⟩
  calc M ^ 2 * ∫ s in win t, ‖F s‖ ^ 2 ≤ M ^ 2 * (A * t ^ α) ^ 2 :=
        mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

variable [NormedSpace ℝ H] in
/-- A continuous multiplier of size `M e^s` gains one power of `t`. -/
theorem WinRate.smul_exp {F : ℝ → H} {E : ℝ → ℝ} {T A α M : ℝ} (hE : Continuous E)
    (hM : 0 ≤ M) (hEM : ∀ s, s ≤ Real.log T + Real.log 2 → |E s| ≤ M * Real.exp s)
    (hF : WinRate F T A α) : WinRate (fun s => E s • F s) T (2 * M * A) (α + 1) := by
  intro t ht htT
  obtain ⟨m, b⟩ := hF t ht htT
  have hb : ∀ s ∈ win t, |E s| ≤ 2 * M * t := fun s hs => by
    have h1 := hEM s (hs.2.trans (by linarith [Real.log_le_log ht htT]))
    have h2 : Real.exp s ≤ 2 * t := by
      rw [← Real.le_log_iff_exp_le (by positivity), Real.log_mul two_ne_zero ht.ne']
      linarith [hs.2]
    nlinarith
  obtain ⟨m', b'⟩ := mul_win hE hb m
  refine ⟨m', b'.trans ?_⟩
  calc (2 * M * t) ^ 2 * ∫ s in win t, ‖F s‖ ^ 2 ≤ (2 * M * t) ^ 2 * (A * t ^ α) ^ 2 :=
        mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by rw [Real.rpow_add_one ht.ne']; ring

/-- The windows cover `(-∞, log (2T)]`; L² on each window gives local integrability below. -/
theorem WinRate.locallyIntegrableOn {F : ℝ → H} {T A α : ℝ} (hT : 0 < T) (hF : WinRate F T A α) :
    LocallyIntegrableOn F (Iio (Real.log (2 * T))) := by
  intro x hx
  refine ⟨Ioo (x - 1) (Real.log (2 * T)), ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) hx)
  · have h := memLp_Ioo_aux hT hF (Real.exp (x - 1))
    rw [Real.log_exp] at h
    have : IsFiniteMeasure (volume.restrict (Ioo (x - 1) (Real.log (2 * T)))) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    exact h.integrable one_le_two

/-- L² on every bounded interval `Ioo (log a) (log (2T))`, `0 < a`. -/
theorem WinRate.memLp_Ioo {F : ℝ → H} {T A α : ℝ} (hT : 0 < T) (hF : WinRate F T A α) (a : ℝ) :
    MemLp F 2 (volume.restrict (Ioo (Real.log a) (Real.log (2 * T)))) := by
  exact memLp_Ioo_aux hT hF a

/-- The half window `Icc (log t - log 2) (log t)` sits inside `win (t/2)`; rate on half windows
up to `2T`. This is the form used by dyadic assembly. -/
theorem WinRate.half {F : ℝ → H} {T A α : ℝ} (hA : 0 ≤ A) (hF : WinRate F T A α) :
    ∀ t : ℝ, 0 < t → t ≤ 2 * T →
      MemLp F 2 (volume.restrict (Icc (Real.log t - Real.log 2) (Real.log t))) ∧
      ∫ s in Icc (Real.log t - Real.log 2) (Real.log t), ‖F s‖ ^ 2 ≤
        ((2 : ℝ) ^ |α| * A * t ^ α) ^ 2 := by
  intro t ht htT
  have hl := Real.log_pos one_lt_two
  obtain ⟨m, b⟩ := hF (t / 2) (by positivity) (by linarith)
  have hlog : Real.log (t / 2) = Real.log t - Real.log 2 := Real.log_div ht.ne' two_ne_zero
  have hsub : Icc (Real.log t - Real.log 2) (Real.log t) ⊆ win (t / 2) := by
    unfold win; rw [hlog]
    exact Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨m.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  refine (setIntegral_mono_set (int_sq m) (ae_of_all _ fun s => by positivity)
    (ae_of_all _ hsub)).trans (b.trans (sq_mono ?_ ?_))
  · exact mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  · have hp : 0 ≤ A * t ^ α := mul_nonneg hA (Real.rpow_nonneg ht.le _)
    have h2 : (2 : ℝ) ^ (-α) ≤ 2 ^ |α| := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_abs α)
    rw [Real.div_rpow ht.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    calc A * (t ^ α * 2 ^ (-α)) = 2 ^ (-α) * (A * t ^ α) := by ring
      _ ≤ 2 ^ |α| * (A * t ^ α) := mul_le_mul_of_nonneg_right h2 hp
      _ = _ := by ring

end ThermalCrystals.Ground.ShellRates
