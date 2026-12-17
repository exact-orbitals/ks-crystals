import ThermalCrystals.ResidualSummation
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! The strong cubic thermal gradient-square series. Its bound is the
summable sequence of actual occupation-weighted squared spatial L⁶ norms. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget

theorem cubic_kinetic_series {G : ℕ → Cell → ℂ} {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hg : ∀ n, MemLp (G n) 6 μcell)
    (hs : Summable fun n => w n*lpNorm (G n) 6 μcell ^2) :
    MemLp (fun x => ∑' n, w n*‖G n x‖^2) 3 μcell ∧
    lpNorm (fun x => ∑' n, w n*‖G n x‖^2) 3 μcell ≤ ∑' n, w n*lpNorm (G n) 6 μcell ^2 := by
  let : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
  let f n x := w n * ‖G n x‖^2
  have hf (n) : MemLp (f n) 3 μcell :=
    (memLp_norm_squared (p:=3) (by norm_num; exact hg n)).const_mul _
  let z n := (hf n).toLp (f n)
  have hnorm (n) : ‖z n‖ = w n*lpNorm (G n) 6 μcell ^2 := by
    rw [Lp.norm_toLp]
    change (eLpNorm (w n • (fun x => ‖G n x‖^2)) 3 μcell).toReal = _
    rw [eLpNorm_const_smul,eLpNorm_norm_squared (hg n).aestronglyMeasurable,ENNReal.toReal_mul,
      ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),Real.norm_of_nonneg (hw n),
      ENNReal.toReal_pow]
    norm_num [lpNorm]
  have he : (∑' n, ‖z n‖ₑ) ≠ ⊤ := by
    simp_rw [← ofReal_norm,hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw n) (sq_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top
  let Z : Lp ℝ 3 μcell := ∑' n, z n
  have rep : (Z : Cell → ℝ) =ᵐ[μcell] (fun x => ∑' n, w n*‖G n x‖^2) := by
    filter_upwards [Lp.coeFn_tsum he, ae_all_iff.mpr (fun n => (hf n).coeFn_toLp)] with x hx hz
    exact hx.trans (tsum_congr fun n => hz n)
  refine ⟨(Lp.memLp _).ae_eq rep,?_⟩
  rw [← toReal_eLpNorm,← eLpNorm_congr_ae rep]
  change ‖∑' n, z n‖ ≤ _
  exact (norm_tsum_le_tsum_norm (by simpa only [hnorm] using hs)).trans_eq (tsum_congr hnorm)

end ThermalCrystals.ContinuumTarget
