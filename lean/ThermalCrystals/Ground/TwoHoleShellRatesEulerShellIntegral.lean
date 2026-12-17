import ThermalCrystals.Ground.TwoHoleShellRatesEulerBound

/-! # Shell rates: shell integral of the Euler profiles of a radial Sobolev jet -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground.ShellRates
open DyadicAssembly

theorem integral_wordSum {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α} (i : ℕ) :
    ∀ G : List (Fin n) → α → ℝ, (∀ v : List (Fin n), v.length = i → Integrable (G v) μ) →
      Integrable (fun x => wordSum (fun v => G v x) i) μ ∧
        ∫ x, wordSum (fun v => G v x) i ∂μ = wordSum (fun v => ∫ x, G v x ∂μ) i := by
  induction i with
  | zero => intro G h; exact ⟨h [] rfl, rfl⟩
  | succ i ih =>
    intro G h
    have h' : ∀ v : List (Fin n), v.length = i → Integrable (fun x => ∑ l, G (l :: v) x) μ :=
      fun v hv => integrable_finsetSum _ fun l _ => h (l :: v) (by simp [hv])
    obtain ⟨hi, he⟩ := ih (fun v x => ∑ l, G (l :: v) x) h'
    refine ⟨hi, ?_⟩
    simp only [wordSum]
    rw [he]
    apply wordSum_congr
    intro v hv
    exact integral_finsetSum _ fun l _ => h (l :: v) (by simp [hv])
where
  wordSum_congr {G G' : List (Fin n) → ℝ} {i : ℕ}
      (h : ∀ v : List (Fin n), v.length = i → G v = G' v) : wordSum G i = wordSum G' i := by
    induction i generalizing G G' with
    | zero => exact h [] rfl
    | succ i ih => exact ih fun v hv => Finset.sum_congr rfl fun l _ => h (l :: v) (by simp [hv])

theorem pow_le_weight {n : ℕ} {p i : ℕ} (hi : i ≤ p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {t : ℝ} (hxt : ‖x‖ ≤ 2 * t) :
    ‖x‖ ^ (2 * i) ≤ (2 * t) ^ (2 * p) * hardyWeight p i x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have key : ‖x‖ ^ (2 * i) = ‖x‖ ^ (2 * p) * hardyWeight p i x := by
    rw [hardyWeight, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1
    push_cast [Nat.cast_sub hi]
    ring
  rw [key]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hxt _)
    (Real.rpow_nonneg hr.le _)

/-- Shell integral of an Euler profile of order `1 ≤ j ≤ d+3` of a radial global jet. -/
theorem euler_shell_integral (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (K : List (Fin (2 * d + 3)) → EuclideanSpace ℝ (Fin (2 * d + 3)) → H) (V : ℝ → H) (E : ℝ)
      (u : ℕ → ℝ → H) (S : Set (EuclideanSpace ℝ (Fin (2 * d + 3)))) (t : ℝ),
      IsHilbertSobolevJet (d + 3) K → (K [] =ᵐ[volume] fun x => V ‖x‖) →
      (∀ q w, q + w.length ≤ d + 3 → hardyJetIntegral K q w ≤ E) →
      0 < t → MeasurableSet S → (∀ x ∈ S, x ≠ 0 ∧ ‖x‖ ≤ 2 * t) →
      (∀ᵐ x ∂(volume.restrict S), ∀ v : List (Fin (2 * d + 3)), v.length ≤ d + 3 →
        K v x = jet u (2 * d + 3) v x) →
      ∀ j, 1 ≤ j → j ≤ d + 3 →
        MemLp (fun x => u j (Real.log ‖x‖)) 2 (volume.restrict S) →
        ∫ x in S, ‖u j (Real.log ‖x‖)‖ ^ 2 ≤ C * E * t ^ (2 * (d + 3)) := by
  classical
  obtain ⟨CH, hCH, hardy⟩ := word_hardy.{u} d
  choose! A hA hpt using fun j => fun (h : 1 ≤ j ∧ j ≤ d + 3) =>
    pointwise_euler.{u} (d + 3) j h.1 h.2
  let n := 2 * d + 3
  let Cj : ℕ → ℝ := fun j =>
    max (A j) 0 * (2 : ℝ) ^ (2 * (d + 3)) * ∑ i ∈ Finset.Icc 1 j, (n : ℝ) ^ i * CH
  have hCj : ∀ j, 0 ≤ Cj j := fun j =>
    mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) hCH)
  refine ⟨∑ j ∈ Finset.range (d + 4), Cj j, ?_, ?_⟩
  · exact Finset.sum_nonneg fun j _ => hCj j
  intro H _ _ _ K V E u S t hK hV hE ht hSm' hS hjet j hj1 hjp hmem
  have hE0 : 0 ≤ E := (hardyJetIntegral_nonneg K 0 []).trans (hE 0 [] (by simp))
  let W : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun i x =>
    wordSum (fun v => ‖K v x‖ ^ 2 * hardyWeight (d + 3) i x) i
  have hW : ∀ i, 1 ≤ i → i ≤ d + 3 → Integrable (W i) ∧ ∫ x, W i x ≤ (n : ℝ) ^ i * (CH * E) := by
    intro i hi1 hip
    obtain ⟨hint, heq⟩ := integral_wordSum (μ := volume) i
      (fun v x => ‖K v x‖ ^ 2 * hardyWeight (d + 3) i x)
      (fun v hv => by simpa [hv] using (hardy H K V E hK hV hE v (hv ▸ hi1) (hv ▸ hip)).1)
    refine ⟨hint, ?_⟩
    change ∫ x, wordSum (fun v => ‖K v x‖ ^ 2 * hardyWeight (d + 3) i x) i ≤ _
    rw [heq]
    exact wordSum_le_of_length i fun v hv => by
      simpa [hv] using (hardy H K V E hK hV hE v (hv ▸ hi1) (hv ▸ hip)).2
  have hWnn : ∀ i x, 0 ≤ W i x := fun i x =>
    wordSum_nonneg i fun v => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
    A j * (2 * t) ^ (2 * (d + 3)) * ∑ i ∈ Finset.Icc 1 j, W i x
  have hsumi : Integrable (fun x => ∑ i ∈ Finset.Icc 1 j, W i x) := by
    refine integrable_finsetSum (Finset.Icc 1 j) (f := W) fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    exact (hW i h1 (h2.trans hjp)).1
  have hgi : Integrable g := hsumi.const_mul (A j * (2 * t) ^ (2 * (d + 3)))
  have hAj := hA j ⟨hj1, hjp⟩
  have hgnn : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (mul_nonneg hAj (by positivity)) (Finset.sum_nonneg fun i _ => hWnn i x)
  have hSmeas : ∀ᵐ x ∂(volume.restrict S), x ∈ S := ae_restrict_mem hSm'
  have hpw : ∀ᵐ x ∂(volume.restrict S), ‖u j (Real.log ‖x‖)‖ ^ 2 ≤ g x := by
    have hSm : ∀ᵐ x ∂(volume.restrict S), x ∈ S := hSmeas
    filter_upwards [hjet, hSm] with x hx hxS
    obtain ⟨hx0, hxt⟩ := hS x hxS
    refine (hpt j ⟨hj1, hjp⟩ u K x hx0 hx).trans ?_
    simp only [g, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hAj
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hi
    have hwi := pow_le_weight (p := d + 3) (h2.trans hjp) hx0 hxt
    have hsum : 0 ≤ wordSum (fun v => ‖K v x‖ ^ 2) i := wordSum_nonneg i fun _ => sq_nonneg _
    calc ‖x‖ ^ (2 * i) * wordSum (fun v => ‖K v x‖ ^ 2) i
        ≤ (2 * t) ^ (2 * (d + 3)) * hardyWeight (d + 3) i x * wordSum (fun v => ‖K v x‖ ^ 2) i :=
          mul_le_mul_of_nonneg_right hwi hsum
      _ = (2 * t) ^ (2 * (d + 3)) * W i x := by
          simp only [W, mul_comm _ (hardyWeight (d + 3) i x)]
          rw [wordSum_smul]
          ring
  have hli : Integrable (fun x => ‖u j (Real.log ‖x‖)‖ ^ 2) (volume.restrict S) :=
    hmem.integrable_norm_pow (by norm_num)
  calc ∫ x in S, ‖u j (Real.log ‖x‖)‖ ^ 2 ≤ ∫ x in S, g x := integral_mono_ae hli hgi.integrableOn hpw
    _ ≤ ∫ x, g x := setIntegral_le_integral hgi (ae_of_all _ hgnn)
    _ = A j * (2 * t) ^ (2 * (d + 3)) * ∑ i ∈ Finset.Icc 1 j, ∫ x, W i x := by
        simp only [g]
        rw [integral_const_mul, integral_finsetSum _ fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
          exact (hW i h1 (h2.trans hjp)).1]
    _ ≤ A j * (2 * t) ^ (2 * (d + 3)) * ∑ i ∈ Finset.Icc 1 j, (n : ℝ) ^ i * (CH * E) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
        exact (hW i h1 (h2.trans hjp)).2
    _ ≤ Cj j * E * t ^ (2 * (d + 3)) := by
        have hs : 0 ≤ ∑ i ∈ Finset.Icc 1 j, (n : ℝ) ^ i * CH :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) hCH
        have e1 : A j * (2 * t) ^ (2 * (d + 3)) * ∑ i ∈ Finset.Icc 1 j, (n : ℝ) ^ i * (CH * E) =
            A j * ((2 : ℝ) ^ (2 * (d + 3)) * (∑ i ∈ Finset.Icc 1 j, (n : ℝ) ^ i * CH) * E *
              t ^ (2 * (d + 3))) := by
          have hsum : ∑ i ∈ Finset.Icc 1 j, (n : ℝ) ^ i * (CH * E) =
              (∑ i ∈ Finset.Icc 1 j, (n : ℝ) ^ i * CH) * E := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hsum, mul_pow]
          ring
        rw [e1]
        simp only [Cj]
        have : 0 ≤ (2 : ℝ) ^ (2 * (d + 3)) * (∑ i ∈ Finset.Icc 1 j, (n : ℝ) ^ i * CH) * E *
            t ^ (2 * (d + 3)) := by positivity
        nlinarith [le_max_left (A j) 0]
    _ ≤ (∑ j ∈ Finset.range (d + 4), Cj j) * E * t ^ (2 * (d + 3)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hE0) (by positivity)
        exact Finset.single_le_sum (f := Cj) (fun i _ => hCj i) (Finset.mem_range.mpr (by omega))

end ThermalCrystals.Ground.ShellRates
