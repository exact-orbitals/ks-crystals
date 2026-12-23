module

public import ThermalCrystals.Ground.TwoTagLiftedForms
public import ThermalCrystals.Ground.SecondTagCuspGaugeSobolev

/-!
# The right side of the equation on the axis

On the axis `X = 0` the drift term of `traceForcing` is zero, so the right side of the equation of
the trace is a sum of three traces in the second variable: of the second derivatives in the first
variable of the lifted mode, of the mode, and of its source. Each has two derivatives in `L²`,
bounded through the trace theorem, and the weight `exp (-ζ ‖y‖)` preserves such functions on a
ball about the second tag.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground

attribute [local instance] InnerProductSpace.complexToReal

section Sums

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A finite sum of jets is a jet. -/
private theorem isJet_sum {ι : Type*} (s : Finset ι)
    (A : ι → List (Fin n) → EuclideanSpace ℝ (Fin n) → H) (p : ℕ)
    (h : ∀ i ∈ s, IsHilbertSobolevJet p (A i)) :
    IsHilbertSobolevJet p (fun w x => ∑ i ∈ s, A i w x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isHilbertSobolevJet_zero p
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (jet_add_smul _ _ 1 (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

/-- A pointwise square bound on every word passes to the jet integrals. -/
private theorem hardyJetIntegral_le_sum {ι : Type*} [Fintype ι]
    {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    {A : ι → List (Fin n) → EuclideanSpace ℝ (Fin n) → H} (c : ι → ℝ) {p : ℕ}
    (h : ∀ w : List (Fin n), w.length ≤ p →
      ∫ x, ‖J w x‖ ^ 2 ≤ ∑ i, c i * ∫ x, ‖A i w x‖ ^ 2) :
    ∀ (k : ℕ) (w : List (Fin n)), k + w.length ≤ p →
      hardyJetIntegral J k w ≤ ∑ i, c i * hardyJetIntegral (A i) k w := by
  intro k
  induction k with
  | zero =>
    intro w hw
    exact h w (by omega)
  | succ k ih =>
    intro w hw
    have step : ∑ j, hardyJetIntegral J k (j :: w) ≤
        ∑ j, ∑ i, c i * hardyJetIntegral (A i) k (j :: w) :=
      Finset.sum_le_sum fun j _ => ih (j :: w) (by simp only [List.length_cons]; omega)
    refine step.trans_eq ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

private theorem hilbertJetNormSq_le_sum {ι : Type*} [Fintype ι]
    {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    {A : ι → List (Fin n) → EuclideanSpace ℝ (Fin n) → H} (c : ι → ℝ) {p : ℕ}
    (h : ∀ w : List (Fin n), w.length ≤ p →
      ∫ x, ‖J w x‖ ^ 2 ≤ ∑ i, c i * ∫ x, ‖A i w x‖ ^ 2) :
    hilbertJetNormSq J p ≤ ∑ i, c i * hilbertJetNormSq (A i) p := by
  unfold hilbertJetNormSq
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k hk => ?_
  exact hardyJetIntegral_le_sum c h k [] (by
    have := Finset.mem_range.1 hk
    simp only [List.length_nil]; omega)

/-- The square of a sum of finitely many vectors. -/
private theorem norm_sum_sq_le {ι : Type*} [Fintype ι] (a : ι → H) :
    ‖∑ i, a i‖ ^ 2 ≤ Fintype.card ι * ∑ i, ‖a i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  exact sq_sum_le_card_mul_sum_sq

private theorem norm_three_sq_le (a b c : H) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := a) (b := b) (c := c)) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

/-- A jet on the whole space restricts to a jet on any set, with no larger norm. -/
private theorem isJetOn_of_isJet {p : ℕ} {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    (hJ : IsHilbertSobolevJet p J) (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsHilbertSobolevJetOn U p J ∧ localJetNormSq U J p ≤ hilbertJetNormSq J p := by
  refine ⟨⟨fun w hw => (hJ.memLp w hw).restrict U,
    fun w hw φ hφ hc _ v => hJ.weak w hw φ hφ hc v⟩, ?_⟩
  have le : ∀ (k : ℕ) (w : List (Fin n)), k + w.length ≤ p →
      localJetIntegral U J k w ≤ hardyJetIntegral J k w := by
    intro k
    induction k with
    | zero =>
      intro w hw
      exact setIntegral_le_integral ((hJ.memLp w (by omega)).integrable_norm_pow two_ne_zero)
        (.of_forall fun _ => sq_nonneg _)
    | succ k ih =>
      intro w hw
      exact Finset.sum_le_sum fun j _ => ih (j :: w) (by simp only [List.length_cons]; omega)
  exact Finset.sum_le_sum fun k hk => le k [] (by
    have := Finset.mem_range.1 hk
    simp only [List.length_nil]; omega)

end Sums

section Shift

variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K]

private theorem mixedJetIntegral_shift
    (J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K)
    (w₀ : List (Fin n)) (i l : ℕ) (w : List (Fin n)) (v : List (Fin m)) :
    mixedJetIntegral (fun w v => J (w ++ w₀) v) i l w v =
      mixedJetIntegral J i l (w ++ w₀) v := by
  induction i generalizing w l v with
  | zero =>
    induction l generalizing v with
    | zero => simp only [mixedJetIntegral]
    | succ l ih =>
      simp only [mixedJetIntegral]
      exact Finset.sum_congr rfl fun k _ => ih _
  | succ i ih =>
    simp only [mixedJetIntegral]
    exact Finset.sum_congr rfl fun j _ => ih l (j :: w) v

/-- Two letters prescribed in the first variable cost two derivatives of the norm. -/
private theorem mixedJetNormSq_shift_two_le
    (J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K)
    (j : Fin n) (a b : ℕ) :
    mixedJetNormSq (fun w v => J (w ++ [j, j]) v) a b ≤ mixedJetNormSq J (a + 2) b := by
  have level (i : ℕ) : ∑ l ∈ Finset.range (b + 1),
      mixedJetIntegral (fun w v => J (w ++ [j, j]) v) i l [] [] ≤
      ∑ l ∈ Finset.range (b + 1), mixedJetIntegral J (i + 2) l [] [] := by
    refine Finset.sum_le_sum fun l _ => ?_
    rw [mixedJetIntegral_shift, List.nil_append]
    have expand : mixedJetIntegral J (i + 2) l [] [] =
        ∑ a : Fin n, ∑ c : Fin n, mixedJetIntegral J i l [c, a] [] := by
      simp only [mixedJetIntegral]
    rw [expand]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun a : Fin n => ∑ c : Fin n, mixedJetIntegral J i l [c, a] [])
      (fun _ _ => Finset.sum_nonneg fun _ _ => mixedJetIntegral_nonneg J i l _ _)
      (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun c : Fin n => mixedJetIntegral J i l [c, j] [])
      (fun _ _ => mixedJetIntegral_nonneg J i l _ _) (Finset.mem_univ j)
  unfold mixedJetNormSq
  refine (Finset.sum_le_sum fun i _ => level i).trans ?_
  have split := Finset.sum_range_add
    (fun i => ∑ l ∈ Finset.range (b + 1), mixedJetIntegral J i l [] []) 2 (a + 1)
  have len : a + 2 + 1 = 2 + (a + 1) := by omega
  rw [len, split]
  simp only [Nat.add_comm 2]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mixedJetIntegral_nonneg J _ _ _ _)

end Shift

/-- **The right side of the equation on the axis is bounded in `H²` of the second variable.** -/
theorem exists_forcing_bound (d : ℕ) (ζ μ : ℝ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H) (B : ℝ),
      0 ≤ B → IsMixedSobolevJet (d + 4) 2 mode → mixedJetNormSq mode (d + 4) 2 ≤ B ^ 2 →
      IsMixedSobolevJet (d + 2) 2 source → mixedJetNormSq source (d + 2) 2 ≤ B ^ 2 →
      ∃ J : List (Fin 3) → Phys → H, IsHilbertSobolevJetOn (ball (0 : Phys) r) 2 J ∧
        (∀ y ∈ ball (0 : Phys) r,
          J [] y = Real.exp (-ζ * ‖y‖) • traceForcing μ mode source (0, y)) ∧
        localJetNormSq (ball (0 : Phys) r) J 2 ≤ (C * B) ^ 2 := by
  obtain ⟨C₁, C₁0, low⟩ := mixed_trace.{0} (2 * d + 3) 3 (d + 2) 2 (by omega)
  obtain ⟨C₂, C₂0, high⟩ := mixed_trace.{0} (2 * d + 3) 3 (d + 4) 2 (by omega)
  obtain ⟨C₃, C₃0, gauge, -⟩ := logShellTrace_yCuspGauge_sobolevEquiv.{0} (-ζ) r hr
  set N : ℝ := ((2 * d + 3 : ℕ) : ℝ) with hN
  set A : ℝ := 3 * (N ^ 2 / 4 * C₁ + μ ^ 4 / 4 * C₂ + C₁) with hA
  have A0 : 0 ≤ A := by positivity
  refine ⟨Real.sqrt (C₃ * A), Real.sqrt_nonneg _, ?_⟩
  intro H _ _ _ mode source B B0 hmode hmodeB hsource hsourceB
  let T : Fin (2 * d + 3) → List (Fin 3) → Phys → H := fun j v y =>
    (mixedTrace (fun w u => mode (w ++ [j, j]) u) v 0 : Phys → H) y
  let M : List (Fin 3) → Phys → H := fun v y => (mixedTrace mode v 0 : Phys → H) y
  let S : List (Fin 3) → Phys → H := fun v y => (mixedTrace source v 0 : Phys → H) y
  have hT (j : Fin (2 * d + 3)) : IsHilbertSobolevJet 2 (T j) ∧
      hilbertJetNormSq (T j) 2 ≤ C₁ * B ^ 2 := by
    have h := low H _ (hmode.shiftX [j, j] (d + 2) (by simp)) 0
    refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left ?_ C₁0)⟩
    exact (mixedJetNormSq_shift_two_le mode j (d + 2) 2).trans hmodeB
  have hM : IsHilbertSobolevJet 2 M ∧ hilbertJetNormSq M 2 ≤ C₂ * B ^ 2 := by
    have h := high H mode hmode 0
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hmodeB C₂0)⟩
  have hS : IsHilbertSobolevJet 2 S ∧ hilbertJetNormSq S 2 ≤ C₁ * B ^ 2 := by
    have h := low H source hsource 0
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hsourceB C₁0)⟩
  let F : List (Fin 3) → Phys → H := fun v y =>
    (1 / 2 : ℝ) • ∑ j, T j v y + (μ ^ 2 / 2) • M v y + S v y
  have Fjet : IsHilbertSobolevJet 2 F := by
    have sum := isJet_sum Finset.univ T 2 fun j _ => (hT j).1
    have half := (jet_add_smul _ _ (1 / 2 : ℝ) sum sum).2
    have scaled := (jet_add_smul _ _ (μ ^ 2 / 2) hM.1 hM.1).2
    exact (jet_add_smul _ _ 1 (jet_add_smul _ _ 1 half scaled).1 hS.1).1
  -- the three parts, indexed so that one bound covers them
  let P : Fin (2 * d + 3) ⊕ Fin 2 → List (Fin 3) → Phys → H :=
    Sum.elim T (fun i => if i = 0 then M else S)
  let c : Fin (2 * d + 3) ⊕ Fin 2 → ℝ :=
    Sum.elim (fun _ => 3 * (N / 4)) (fun i => if i = 0 then 3 * (μ ^ 4 / 4) else 3)
  have Pmem (i : Fin (2 * d + 3) ⊕ Fin 2) (w : List (Fin 3)) (hw : w.length ≤ 2) :
      Integrable (fun y => ‖P i w y‖ ^ 2) := by
    have jet : IsHilbertSobolevJet 2 (P i) := by
      rcases i with j | i
      · exact (hT j).1
      · simp only [P, Sum.elim_inr]
        split
        exacts [hM.1, hS.1]
    exact (jet.memLp w hw).integrable_norm_pow two_ne_zero
  have word (w : List (Fin 3)) (hw : w.length ≤ 2) :
      ∫ y, ‖F w y‖ ^ 2 ≤ ∑ i, c i * ∫ y, ‖P i w y‖ ^ 2 := by
    have right : Integrable (fun y => ∑ i, c i * ‖P i w y‖ ^ 2) :=
      integrable_finsetSum _ fun i _ => (Pmem i w hw).const_mul _
    have eq : ∫ y, ∑ i, c i * ‖P i w y‖ ^ 2 = ∑ i, c i * ∫ y, ‖P i w y‖ ^ 2 := by
      rw [integral_finsetSum _ fun i _ => (Pmem i w hw).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [← eq]
    refine integral_mono ((Fjet.memLp w hw).integrable_norm_pow two_ne_zero) right fun y => ?_
    have total : ∑ i, c i * ‖P i w y‖ ^ 2 =
        3 * (N / 4) * ∑ j, ‖T j w y‖ ^ 2 + 3 * (μ ^ 4 / 4) * ‖M w y‖ ^ 2 +
          3 * ‖S w y‖ ^ 2 := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.mul_sum]
      simp only [c, P, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, one_ne_zero]
      ring
    have first : ‖(1 / 2 : ℝ) • ∑ j, T j w y‖ ^ 2 ≤ N / 4 * ∑ j, ‖T j w y‖ ^ 2 := by
      have h := norm_sum_sq_le (fun j => T j w y)
      rw [Fintype.card_fin, ← hN] at h
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith
    have second : ‖(μ ^ 2 / 2) • M w y‖ ^ 2 = μ ^ 4 / 4 * ‖M w y‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have three := norm_three_sq_le ((1 / 2 : ℝ) • ∑ j, T j w y) ((μ ^ 2 / 2) • M w y) (S w y)
    change ‖F w y‖ ^ 2 ≤ ∑ i, c i * ‖P i w y‖ ^ 2
    rw [total]
    refine three.trans ?_
    rw [second]
    linarith
  have Fnorm : hilbertJetNormSq F 2 ≤ A * B ^ 2 := by
    refine (hilbertJetNormSq_le_sum c word).trans ?_
    have expand : ∑ i, c i * hilbertJetNormSq (P i) 2 =
        3 * (N / 4) * ∑ j, hilbertJetNormSq (T j) 2 +
          3 * (μ ^ 4 / 4) * hilbertJetNormSq M 2 + 3 * hilbertJetNormSq S 2 := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.mul_sum]
      simp only [c, P, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, one_ne_zero]
      ring
    have sumT : ∑ j, hilbertJetNormSq (T j) 2 ≤ N * (C₁ * B ^ 2) := by
      refine (Finset.sum_le_sum fun j _ => (hT j).2).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hN]
    rw [expand, hA]
    have N0 : 0 ≤ N := by positivity
    have a := mul_le_mul_of_nonneg_left sumT (show 0 ≤ 3 * (N / 4) by positivity)
    have b := mul_le_mul_of_nonneg_left hM.2 (show 0 ≤ 3 * (μ ^ 4 / 4) by positivity)
    nlinarith [hS.2]
  have onBall := isJetOn_of_isJet Fjet (ball (0 : Phys) r)
  obtain ⟨J, value, jet, bound⟩ := gauge H F onBall.1
  refine ⟨J, jet, fun y hy => ?_, ?_⟩
  · rw [value y hy]
    refine congrArg (Real.exp (-ζ * ‖y‖) • ·) ?_
    have drift : ∑ j, ((0 : MixedSobolev.PartialWaveSpace d) j / ‖(0 : MixedSobolev.PartialWaveSpace d)‖) •
        traceJet mode [j] [] ((0 : MixedSobolev.PartialWaveSpace d), y) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    unfold traceForcing
    rw [drift, smul_zero, sub_zero]
    simp only [F, T, M, S, traceJet, List.append_nil]
  · refine bound.trans ((mul_le_mul_of_nonneg_left (onBall.2.trans Fnorm) C₃0).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg C₃0 A0), hA]
    ring

end ThermalCrystals.Ground
