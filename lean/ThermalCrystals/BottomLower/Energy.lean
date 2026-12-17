import ThermalCrystals.FermiDirac
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.BottomLower

/-- A nonpositive level has at least unit spin-summed occupation at μ=0. -/
theorem fd_ge_one_of_nonpos {β ε : ℝ} (hβ : 0 < β) (hε : ε ≤ 0) :
    1 ≤ fd β 0 ε := by
  have h := (fd_strictAnti hβ 0).antitone hε
  norm_num [fd] at h ⊢
  exact h

/-- Propagation of a low zero-fibre level across all fibres converts
the weighted negative first-moment bound to a quantitative uniform lower bound.
The trial comparison and moment bound are explicit premises of this algebra lemma;
this does not assert their analytic transfer to the canonical fibre forms. -/
theorem reference_energy_lower {J : Type*} [Fintype J] {β ε₀ K M : ℝ}
    (hβ : 0 < β) (w ε : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hws : ∑ j, w j = 1)
    (hM : 0 ≤ M) (htrial : ∀ j, ε j ≤ ε₀ + K)
    (hmoment : (∑ j, w j * (fd β 0 (ε j) * max (-ε j) 0)) ≤ M) :
    -M - K ≤ ε₀ := by
  by_contra! hlow
  have hA : 0 < -(ε₀ + K) := by linarith
  have hnonpos (j) : ε j ≤ 0 := by linarith [htrial j]
  have hterm (j) : -(ε₀ + K) ≤ fd β 0 (ε j) * max (-ε j) 0 := by
    have hfd := fd_ge_one_of_nonpos hβ (hnonpos j)
    have hneg : -(ε₀ + K) ≤ max (-ε j) 0 := (neg_le_neg (htrial j)).trans (le_max_left _ _)
    calc
      _ ≤ max (-ε j) 0 := hneg
      _ ≤ _ := le_mul_of_one_le_left (le_max_right _ _) hfd
  have hsum : -(ε₀ + K) ≤ ∑ j, w j * (fd β 0 (ε j) * max (-ε j) 0) := by
    calc
      _ = ∑ j, w j * (-(ε₀ + K)) := by rw [← Finset.sum_mul, hws, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) (hw j)
  linarith

/-- Under a lower energy bound, positive-energy moments and mass control all
absolute-energy moments. No infinite sum is used without its summability proof. -/
theorem absolute_moment_of_positive {ι : Type*} {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (a ε : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hε : ∀ i, -B ≤ ε i)
    (hmass : Summable a) (hpos : Summable fun i => a i * max (ε i) 0 ^ r) :
    Summable (fun i => a i * |ε i| ^ r) ∧
    (∑' i, a i * |ε i| ^ r) ≤ (∑' i, a i * max (ε i) 0 ^ r) + B ^ r * ∑' i, a i := by
  have hpoint (i) : a i * |ε i| ^ r ≤ a i * max (ε i) 0 ^ r + B ^ r * a i := by
    apply le_trans _ (le_refl _)
    by_cases hi : 0 ≤ ε i
    · rw [abs_of_nonneg hi, max_eq_left hi]
      exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hB _) (ha i))
    · have ht : |ε i| ≤ B := by rw [abs_of_neg (lt_of_not_ge hi)]; linarith [hε i]
      have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht hr) (ha i)
      calc
        _ ≤ a i * B ^ r := hp
        _ ≤ _ := by nlinarith [mul_nonneg (ha i) (Real.rpow_nonneg (le_max_right (ε i) 0) r)]
  have hs := hpos.add (hmass.mul_left (B ^ r))
  have hsum : Summable fun i => a i * |ε i| ^ r :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (Real.rpow_nonneg (abs_nonneg _) _)) hpoint hs
  refine ⟨hsum, (hsum.tsum_le_tsum hpoint hs).trans_eq ?_⟩
  rw [hpos.tsum_add (hmass.mul_left (B ^ r)), hmass.tsum_mul_left]
end ThermalCrystals.BottomLower
