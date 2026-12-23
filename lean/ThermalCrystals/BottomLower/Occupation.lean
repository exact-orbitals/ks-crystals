module

public import ThermalCrystals.FermiDirac
public import ThermalCrystals.LatticeSums

/-! A weighted Hölder inequality bounds the sum of the powers `3/4` of the occupations by the
kinetic energy. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.BottomLower

/-- The weighted sum of `n ^ (3/4)` is bounded by the weighted sums of `a n` and `a ^ (-3)`. It is
used with `a` one plus the ordered free kinetic levels and `w` the weights of a grid of
quasi-momenta. -/
theorem occupation_three_quarter_bound {ι : Type*} (w a n : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < a i) (hn : ∀ i, 0 ≤ n i)
    (hkin : Summable fun i => w i * a i * n i)
    (htail : Summable fun i => w i * a i ^ (-3 : ℝ)) :
    Summable (fun i => w i * n i ^ (3 / 4 : ℝ)) ∧
    (∑' i, w i * n i ^ (3 / 4 : ℝ)) ≤
      (∑' i, w i * a i * n i) ^ (3 / 4 : ℝ) *
      (∑' i, w i * a i ^ (-3 : ℝ)) ^ (1 / 4 : ℝ) := by
  let f : ι → ℝ := fun i => (w i * a i * n i) ^ (3 / 4 : ℝ)
  let g : ι → ℝ := fun i => (w i * a i ^ (-3 : ℝ)) ^ (1 / 4 : ℝ)
  have hf0 (i) : 0 ≤ f i := Real.rpow_nonneg (by positivity [hw i, (ha i).le, hn i]) _
  have hg0 (i) : 0 ≤ g i := Real.rpow_nonneg (by positivity [hw i, (ha i).le]) _
  have hfp (i) : f i ^ (4 / 3 : ℝ) = w i * a i * n i := by
    dsimp [f]
    rw [← Real.rpow_mul (by positivity [hw i, (ha i).le, hn i]), show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num, Real.rpow_one]
  have hgp (i) : g i ^ (4 : ℝ) = w i * a i ^ (-3 : ℝ) := by
    dsimp [g]
    rw [← Real.rpow_mul (by positivity [hw i, (ha i).le]), show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
  have hfg (i) : f i * g i = w i * n i ^ (3 / 4 : ℝ) := by
    dsimp [f, g]
    rw [Real.mul_rpow (by positivity [hw i, (ha i).le]) (hn i),
      Real.mul_rpow (hw i) (ha i).le,
      Real.mul_rpow (hw i) (Real.rpow_nonneg (ha i).le _),
      ← Real.rpow_mul (ha i).le]
    have hw' : w i ^ (3 / 4 : ℝ) * w i ^ (1 / 4 : ℝ) = w i := by
      rw [← Real.rpow_add' (hw i) (by norm_num : (3 / 4 : ℝ) + 1 / 4 ≠ 0)]
      norm_num
    have ha' : a i ^ (3 / 4 : ℝ) * a i ^ ((-3 : ℝ) * (1 / 4)) = 1 := by
      rw [← Real.rpow_add (ha i)]
      norm_num
    calc
      _ = (w i ^ (3 / 4 : ℝ) * w i ^ (1 / 4 : ℝ)) *
          (a i ^ (3 / 4 : ℝ) * a i ^ ((-3 : ℝ) * (1 / 4))) * n i ^ (3 / 4 : ℝ) := by ring
      _ = _ := by rw [hw', ha', mul_one]
  have hconj : (4 / 3 : ℝ).HolderConjugate 4 := by
    exact Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hconj hf0 hg0
    (hkin.congr (fun i => (hfp i).symm)) (htail.congr (fun i => (hgp i).symm))
  simpa only [hfg, hfp, hgp, show 1 / (4 / 3 : ℝ) = 3 / 4 by norm_num] using hh
end ThermalCrystals.BottomLower
