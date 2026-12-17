import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleRoom
import ThermalCrystals.Ground.TwoHoleTailPhysicalExactCutoffs

/-! Choose the actual x plateau and one common sequence before the
cell. Its two indices can vary independently. The extra radius s can
be chosen smaller than the moment radius. -/

noncomputable section

open MeasureTheory Filter Topology

namespace ThermalCrystals.Ground.ColumnEngine

theorem physical_paired_steps {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ step : ℕ → ℝ, (∀ m, step m ≠ 0) ∧ (∀ m, |step m| ≤ 1) ∧
      Tendsto step atTop (𝓝 0) ∧
      ∀ (i : Fin 3) m, ‖step m • EuclideanSpace.single i (1:ℝ)‖ < h₀/2 := by
  let d := min (1/2 : ℝ) (h₀/4)
  have hd : 0 < d := by unfold d; positivity
  let step := fun m : ℕ => d * (1 / ((m : ℝ) + 1))
  have pos (m : ℕ) : 0 < step m := by unfold step; positivity
  have upper (m : ℕ) : |step m| ≤ d := by
    rw [abs_of_pos (pos m)]
    unfold step
    apply mul_le_of_le_one_right hd.le
    exact (div_le_one (by positivity : (0:ℝ) < m+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg m))
  refine ⟨step, fun m => (pos m).ne', ?_, ?_, ?_⟩
  · exact fun m => (upper m).trans ((min_le_left (1/2 : ℝ) (h₀/4)).trans (by norm_num))
  · simpa only [mul_zero] using
      (tendsto_const_nhds (x := d)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro i m
    rw [norm_smul, Real.norm_eq_abs]
    simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
    exact lt_of_le_of_lt ((upper m).trans (min_le_right (1/2 : ℝ) (h₀/4))) (by linarith)

structure PhysicalPairScales (top : ℕ) (b t : ℝ) where
  h₀ : ℝ
  pos : 0 < h₀
  width : h₀ ≤ b/32
  room : (2*(top:ℝ)+2)*h₀ ≤ b/4
  endpoint : 2*h₀ ≤ b/4
  χ : ℕ → ℝ → ℝ
  c : ℝ
  cost : 0 ≤ c
  cuts : PhysicalRootCutoffs top t c χ
  nest : ∀ j r, χ (j+1) r * χ j r = χ j r
  step : ℕ → ℝ
  nz : ∀ m, step m ≠ 0
  unit : ∀ m, |step m| ≤ 1
  lim : Tendsto step atTop (𝓝 0)
  half : ∀ (i : Fin 3) m, ‖step m • EuclideanSpace.single i (1:ℝ)‖ < h₀/2

theorem physical_paired_scales {b t s r : ℝ} (ht : 0 < t) (hs : 0 < s)
    (sb : s ≤ b/4) (hr : 0 < r) (top : ℕ) :
    ∃ p : PhysicalPairScales top b t, p.h₀ ≤ r ∧ (2*(top:ℝ)+2)*p.h₀ ≤ s := by
  obtain ⟨h₀, hp, old, width, room, _⟩ :=
    TransverseDomain.physical_double_room (b := 4*s) (by positivity) hr top
  have wd : h₀ ≤ b/32 := by linarith only [width, sb]
  have inner : (2*(top:ℝ)+2)*h₀ ≤ s := by linarith only [room]
  have endpoint : 2*h₀ ≤ b/4 := by linarith only [wd, hp]
  obtain ⟨χ, c, hc, ⟨cuts⟩, nest⟩ := physical_exact_cutoffs ht top
  obtain ⟨step, nz, unit, lim, half⟩ := physical_paired_steps hp
  exact ⟨⟨h₀, hp, wd, inner.trans sb, endpoint, χ, c, hc, cuts, nest, step, nz, unit,
    lim, half⟩, old, inner⟩

end ThermalCrystals.Ground.ColumnEngine
