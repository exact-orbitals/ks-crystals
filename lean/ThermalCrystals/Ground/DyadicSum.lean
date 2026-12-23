module

public import ThermalCrystals.Ground.LocalJet

/-! # Summation of annular estimates with a power weight

An estimate on the annuli `R < r ≤ 2 R`, with a loss of `R⁻²` and the right-hand side taken on the
wider annuli `R / 2 < r < 4 R`, sums over dyadic radii to an estimate with the weights
`r ^ (2 (p + 1))` on the left and `r ^ (2 p)` on the right.
-/

set_option linter.unusedVariables false

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

/-- **Summation over dyadic annuli.** An estimate on each annulus `R < r ≤ 2R` with the factor
`R⁻²` gives an estimate on the ball with the weights `r^(2(p+1))` and `r^(2p)`. -/
theorem dyadic_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) {r : X → ℝ} (hr : Measurable r)
    {f g h : X → ℝ≥0∞}
    {ρ : ℝ} (hρ : 0 < ρ) {Y₀ Y₁ : Set X} (hY₀ : MeasurableSet Y₀) (hY₁ : MeasurableSet Y₁)
        (C : ℝ≥0∞)
    (p : ℕ)
    (annulus : ∀ R : ℝ, 0 < R → 4 * R ≤ ρ →
      ∫⁻ z in {z | R < r z ∧ r z ≤ 2 * R} ∩ Y₀, f z ∂μ ≤
        C * (ENNReal.ofReal (R⁻¹ ^ 2) * (∫⁻ z in {z | R / 2 < r z ∧ r z < 4 * R} ∩ Y₁, g z ∂μ) +
          ∫⁻ z in {z | R / 2 < r z ∧ r z < 4 * R} ∩ Y₁, h z ∂μ)) :
    ∫⁻ z in {z | 0 < r z ∧ r z ≤ ρ / 2} ∩ Y₀, ENNReal.ofReal (r z ^ (2 * (p + 1))) * f z ∂μ ≤
      C * ENNReal.ofReal (64 ^ (p + 2)) *
        ((∫⁻ z in {z | 0 < r z ∧ r z < ρ} ∩ Y₁, ENNReal.ofReal (r z ^ (2 * p)) * g z ∂μ) +
          ∫⁻ z in {z | 0 < r z ∧ r z < ρ} ∩ Y₁, ENNReal.ofReal (r z ^ (2 * (p + 1))) * h z ∂μ) := by
  -- the dyadic radii
  set s : ℕ → ℝ := fun k => ρ * (1 / 2) ^ k with hs
  have s_pos (k : ℕ) : 0 < s k := mul_pos hρ (pow_pos (by norm_num) _)
  have s_succ (k : ℕ) : s (k + 1) = s k / 2 := by simp only [hs, pow_succ]; ring
  have s_anti : Antitone s := fun a b hab =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab) hρ.le
  have s_le (k : ℕ) : s k ≤ ρ := by simpa [hs] using s_anti (Nat.zero_le k)
  set narrow : ℕ → Set X := fun m => {z | s (m + 2) < r z ∧ r z ≤ s (m + 1)} ∩ Y₀ with hnarrow
  set wide : ℕ → Set X := fun m => {z | s (m + 3) < r z ∧ r z < s m} ∩ Y₁ with hwide
  set D : ℕ → Set X := fun k => {z | s (k + 1) < r z ∧ r z ≤ s k ∧ r z < ρ} ∩ Y₁ with hD
  set W : Set X := {z | 0 < r z ∧ r z < ρ} ∩ Y₁ with hW
  have wide_meas (m : ℕ) : MeasurableSet (wide m) :=
    ((measurableSet_lt measurable_const hr).inter (measurableSet_lt hr measurable_const)).inter hY₁
  have D_meas (k : ℕ) : MeasurableSet (D k) :=
    ((measurableSet_lt measurable_const hr).inter
      ((measurableSet_le hr measurable_const).inter (measurableSet_lt hr measurable_const))).inter
          hY₁
  have D_disj : Pairwise (Function.onFun Disjoint D) := by
    refine (pairwise_disjoint_on D).mpr fun k l hkl => Set.disjoint_left.mpr fun z hk hl => ?_
    have h1 : s (k + 1) < r z := hk.1.1
    have h2 : r z ≤ s l := hl.1.2.1
    exact absurd (h1.trans_le (h2.trans (s_anti hkl))) (lt_irrefl _)
  -- the wider annuli overlap at most three times
  have overlap (φ : X → ℝ≥0∞) : ∑' m, ∫⁻ z in wide m, φ z ∂μ ≤ 3 * ∫⁻ z in W, φ z ∂μ := by
    have split (m : ℕ) : wide m ⊆ D m ∪ D (m + 1) ∪ D (m + 2) := by
      intro z hz
      obtain ⟨⟨low, high⟩, hzY⟩ := hz
      have below : r z < ρ := high.trans_le (s_le m)
      by_cases h1 : s (m + 1) < r z
      · exact Or.inl (Or.inl ⟨⟨h1, high.le, below⟩, hzY⟩)
      by_cases h2 : s (m + 2) < r z
      · exact Or.inl (Or.inr ⟨⟨h2, not_lt.mp h1, below⟩, hzY⟩)
      · exact Or.inr ⟨⟨low, not_lt.mp h2, below⟩, hzY⟩
    have total : ∑' k, ∫⁻ z in D k, φ z ∂μ ≤ ∫⁻ z in W, φ z ∂μ := by
      rw [← lintegral_iUnion D_meas D_disj]
      refine lintegral_mono_set (iUnion_subset fun k z hz => ?_)
      exact ⟨⟨(s_pos (k + 1)).trans hz.1.1, hz.1.2.2⟩, hz.2⟩
    have shifted (j : ℕ) : ∑' m, ∫⁻ z in D (m + j), φ z ∂μ ≤ ∫⁻ z in W, φ z ∂μ :=
      (tsum_comp_le_tsum_of_injective (add_left_injective j)
        (fun k => ∫⁻ z in D k, φ z ∂μ)).trans total
    calc ∑' m, ∫⁻ z in wide m, φ z ∂μ
        ≤ ∑' m, ((∫⁻ z in D m, φ z ∂μ) + (∫⁻ z in D (m + 1), φ z ∂μ) +
            ∫⁻ z in D (m + 2), φ z ∂μ) := by
          refine tsum_le_tsum fun m => (lintegral_mono_set (split m)).trans ?_
          exact (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
      _ = (∑' m, ∫⁻ z in D m, φ z ∂μ) + (∑' m, ∫⁻ z in D (m + 1), φ z ∂μ) +
            ∑' m, ∫⁻ z in D (m + 2), φ z ∂μ := by rw [tsum_add, tsum_add]
      _ ≤ (∫⁻ z in W, φ z ∂μ) + (∫⁻ z in W, φ z ∂μ) + ∫⁻ z in W, φ z ∂μ :=
          add_le_add (add_le_add (by simpa using shifted 0) (shifted 1)) (shifted 2)
      _ = 3 * ∫⁻ z in W, φ z ∂μ := by ring
  set K : ℝ≥0∞ := ENNReal.ofReal (2 ^ (4 * p + 4)) with hK
  set G : X → ℝ≥0∞ := fun z => ENNReal.ofReal (r z ^ (2 * p)) * g z with hG
  set H : X → ℝ≥0∞ := fun z => ENNReal.ofReal (r z ^ (2 * (p + 1))) * h z with hH
  -- one annulus
  have one (m : ℕ) : ∫⁻ z in narrow m, ENNReal.ofReal (r z ^ (2 * (p + 1))) * f z ∂μ ≤
      C * K * ((∫⁻ z in wide m, G z ∂μ) + ∫⁻ z in wide m, H z ∂μ) := by
    obtain ⟨R, hR⟩ : ∃ R, R = s (m + 2) := ⟨_, rfl⟩
    have Rpos : 0 < R := hR ▸ s_pos _
    have two : s (m + 1) = 2 * R := by rw [hR, s_succ (m + 1)]; ring
    have four : s m = 4 * R := by rw [hR, s_succ (m + 1), s_succ m]; ring
    have half : s (m + 3) = R / 2 := by rw [hR]; exact s_succ (m + 2)
    have est := annulus R Rpos (four ▸ s_le m)
    rw [← two, ← four, ← half] at est
    have narrow_eq : narrow m = {z | R < r z ∧ r z ≤ s (m + 1)} ∩ Y₀ := by rw [hR]
    rw [← narrow_eq] at est
    set c : ℝ≥0∞ := ENNReal.ofReal ((2 * R) ^ (2 * (p + 1))) with hc
    have left : ∫⁻ z in narrow m, ENNReal.ofReal (r z ^ (2 * (p + 1))) * f z ∂μ ≤
        c * ∫⁻ z in narrow m, f z ∂μ := by
      rw [← lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (((measurableSet_lt measurable_const hr).inter
        (measurableSet_le hr measurable_const)).inter hY₀ : MeasurableSet (narrow m)) fun z hz => ?_
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [narrow_eq] at hz
      exact pow_le_pow_left₀ (Rpos.le.trans hz.1.1.le) (two ▸ hz.1.2) _
    have radius : ∀ z ∈ wide m, R ≤ 2 * r z := fun z hz => by
      have := hz.1.1
      rw [half] at this
      linarith
    have first : c * ENNReal.ofReal (R⁻¹ ^ 2) * (∫⁻ z in wide m, g z ∂μ) ≤
        K * ∫⁻ z in wide m, G z ∂μ := by
      rw [hc, ← ENNReal.ofReal_mul (pow_nonneg (by positivity) _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' K _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (wide_meas m) fun z hz => ?_
      have rz := radius z hz
      change _ ≤ K * (ENNReal.ofReal (r z ^ (2 * p)) * g z)
      rw [← mul_assoc K, hK, ← ENNReal.ofReal_mul (pow_nonneg zero_le_two _)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have eq : (2 * R) ^ (2 * (p + 1)) * R⁻¹ ^ 2 = 2 ^ (2 * p + 2) * R ^ (2 * p) := by
        rw [mul_pow, show 2 * (p + 1) = 2 * p + 2 by ring, pow_add R]
        field_simp
      rw [eq, show 4 * p + 4 = (2 * p + 2) + (2 * p + 2) by ring, pow_add (2 : ℝ) (2 * p + 2)
          (2 * p + 2), mul_assoc ((2 : ℝ) ^ (2 * p + 2))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc R ^ (2 * p) ≤ (2 * r z) ^ (2 * p) := pow_le_pow_left₀ Rpos.le rz _
        _ = 2 ^ (2 * p) * r z ^ (2 * p) := mul_pow _ _ _
        _ ≤ 2 ^ (2 * p + 2) * r z ^ (2 * p) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
              (by rw [pow_mul]; positivity)
    have second : c * (∫⁻ z in wide m, h z ∂μ) ≤ K * ∫⁻ z in wide m, H z ∂μ := by
      rw [hc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' K _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (wide_meas m) fun z hz => ?_
      have rz := radius z hz
      change _ ≤ K * (ENNReal.ofReal (r z ^ (2 * (p + 1))) * h z)
      rw [← mul_assoc K, hK, ← ENNReal.ofReal_mul (pow_nonneg zero_le_two _)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      calc (2 * R) ^ (2 * (p + 1)) = 2 ^ (2 * (p + 1)) * R ^ (2 * (p + 1)) := mul_pow _ _ _
        _ ≤ 2 ^ (2 * (p + 1)) * (2 * r z) ^ (2 * (p + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Rpos.le rz _) (by positivity)
        _ = 2 ^ (4 * p + 4) * r z ^ (2 * (p + 1)) := by
            rw [mul_pow (2 : ℝ) (r z), ← mul_assoc, ← pow_add]
            congr 2
            ring
    calc ∫⁻ z in narrow m, ENNReal.ofReal (r z ^ (2 * (p + 1))) * f z ∂μ
        ≤ c * (C * (ENNReal.ofReal (R⁻¹ ^ 2) * (∫⁻ z in wide m, g z ∂μ) +
            ∫⁻ z in wide m, h z ∂μ)) := left.trans (mul_le_mul_right est _)
      _ = C * (c * ENNReal.ofReal (R⁻¹ ^ 2) * (∫⁻ z in wide m, g z ∂μ) +
            c * ∫⁻ z in wide m, h z ∂μ) := by ring
      _ ≤ C * (K * (∫⁻ z in wide m, G z ∂μ) + K * ∫⁻ z in wide m, H z ∂μ) :=
          mul_le_mul_right (add_le_add first second) _
      _ = C * K * ((∫⁻ z in wide m, G z ∂μ) + ∫⁻ z in wide m, H z ∂μ) := by ring
  have cover : {z | 0 < r z ∧ r z ≤ ρ / 2} ∩ Y₀ ⊆ ⋃ m, narrow m := by
    rintro z ⟨⟨pos, le⟩, hzY⟩
    obtain ⟨m, low, high⟩ := exists_nat_pow_near_of_lt_one (x := r z / (ρ / 2)) (y := (1 / 2 : ℝ))
      (div_pos pos (half_pos hρ)) ((div_le_one (half_pos hρ)).mpr le) (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (half_pos hρ)] at low
    rw [div_le_iff₀ (half_pos hρ)] at high
    refine mem_iUnion.mpr ⟨m, ⟨?_, ?_⟩, hzY⟩
    · have : s (m + 2) = (1 / 2) ^ (m + 1) * (ρ / 2) := by simp only [hs, pow_succ]; ring
      rwa [this]
    · have : s (m + 1) = (1 / 2) ^ m * (ρ / 2) := by simp only [hs, pow_succ]; ring
      rwa [this]
  have constant : K * 3 ≤ ENNReal.ofReal (64 ^ (p + 2)) := by
    rw [hK, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (2 : ℝ) ^ (4 * p + 4) * 3 ≤ 2 ^ (4 * p + 4) * 2 ^ 2 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = 2 ^ (4 * p + 6) := by rw [← pow_add]
      _ ≤ 2 ^ (6 * (p + 2)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 64 ^ (p + 2) := by rw [pow_mul]; norm_num
  calc ∫⁻ z in {z | 0 < r z ∧ r z ≤ ρ / 2} ∩ Y₀, ENNReal.ofReal (r z ^ (2 * (p + 1))) * f z ∂μ
      ≤ ∑' m, ∫⁻ z in narrow m, ENNReal.ofReal (r z ^ (2 * (p + 1))) * f z ∂μ :=
        (lintegral_mono_set cover).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' m, C * K * ((∫⁻ z in wide m, G z ∂μ) + ∫⁻ z in wide m, H z ∂μ) :=
        tsum_le_tsum one
    _ = C * K * ((∑' m, ∫⁻ z in wide m, G z ∂μ) + ∑' m, ∫⁻ z in wide m, H z ∂μ) := by
        rw [ENNReal.tsum_mul_left, tsum_add]
    _ ≤ C * K * (3 * (∫⁻ z in W, G z ∂μ) + 3 * ∫⁻ z in W, H z ∂μ) :=
        mul_le_mul_right (add_le_add (overlap G) (overlap H)) _
    _ = C * (K * 3) * ((∫⁻ z in W, G z ∂μ) + ∫⁻ z in W, H z ∂μ) := by ring
    _ ≤ C * ENNReal.ofReal (64 ^ (p + 2)) * ((∫⁻ z in W, G z ∂μ) + ∫⁻ z in W, H z ∂μ) :=
        mul_le_mul_left (mul_le_mul_right constant _) _

end ThermalCrystals.Ground.LiftRegularity
