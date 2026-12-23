module

public import ThermalCrystals.SpectralLimitLpShift
public import ThermalCrystals.FDSpectralTail
public import ThermalCrystals.InverseCompactProducts

/-!
# Lower bounds of the Bloch forms at every quasi-momentum

Outside the reduced zone the Bloch form is bounded below after a further shift by the free kinetic
energy `L.kin κ 0`. -/

open MeasureTheory Filter
open scoped ENNReal
@[expose] public noncomputable section

namespace ThermalCrystals.SpectralLimit

private theorem kinetic_zero_symbol_le (L : Lattice) (κ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    L.kin 0 n ≤ 2 * L.kin κ n + 2 * L.kin κ 0 := by
  have hadd : L.momentum κ n = L.momentum 0 n + L.momentum κ 0 := by
    have he : (fun i : Fin 3 => (n i : ℝ) + κ i) = (fun i => (n i : ℝ)) + κ := rfl
    simp [Lattice.momentum, he, Matrix.mulVec_add, smul_add]
  have hcomp (i : Fin 3) :
      (L.momentum 0 n i)^2 ≤ 2*(L.momentum κ n i)^2 + 2*(L.momentum κ 0 i)^2 := by
    rw [hadd, Pi.add_apply]
    nlinarith only [sq_nonneg (L.momentum 0 n i + 2 * L.momentum κ 0 i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcomp i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold Lattice.kin
  linarith

/-- The H¹ norm is bounded by the kinetic form at any `κ` plus a multiple of the L² norm, which
grows with `L.kin κ 0`. -/
theorem kinetic_h1_coercive_any_momentum (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) : kinCoercConst L / 2 * fourierEnergy f ≤ (kinForm L κ f f).re +
      (7 / 2 * kinCoercConst L + L.kin κ 0) * (∫ x, ‖f x‖ ^ 2 ∂μcell) := by
  have hz : (0 : Fin 3 → ℝ) ∈ BZ := by intro i _; norm_num
  have hzero := Uniqueness.kinetic_h1_coercive L hz hf
  change kinCoercConst L * fourierEnergy f ≤ _ at hzero
  have ht := FDSpectralTail.kinetic_fourier_hasSum L κ hf
  have ht0 := FDSpectralTail.kinetic_fourier_hasSum L 0 hf
  have hs := (ht.mul_left 2).add ((parseval hf.1).mul_left (2 * L.kin κ 0))
  have h := ht0.summable.tsum_le_tsum (g := fun n => 2 * (L.kin κ n * ‖coeff f n‖ ^ 2) +
      (2 * L.kin κ 0) * ‖coeff f n‖ ^ 2) (fun n => ?_) hs.summable
  · rw [ht0.tsum_eq, hs.tsum_eq] at h
    linarith
  · have h' := mul_le_mul_of_nonneg_right (kinetic_zero_symbol_le L κ n) (sq_nonneg ‖coeff f n‖)
    linarith

/-- For every potential in a ball of Lᵖ, `p > 3/2`, and every `κ`, the Bloch form is defined on H¹
and is bounded below by the H¹ norm after a shift `D + L.kin κ 0`, with one `D` for all `κ` and
all potentials. -/
theorem lp_ball_shift_all_momenta (L : Lattice) {p W : ℝ} (hp : 3 / 2 < p) (hW : 0 ≤ W) :
    ∃ D > (0 : ℝ), ∀ κ : Fin 3 → ℝ, ∀ v : Cell → ℝ,
      eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      ∀ f : Cell → ℂ, MemH1 f → FormDom v f ∧
        kinCoercConst L / 4 * fourierEnergy f + (inner2 f f).re ≤
          (form L v κ f f).re + (D + L.kin κ 0) * (inner2 f f).re := by
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  obtain ⟨R, hR, hpot⟩ := lp_ball_infinitesimal hp hW (show 0 < c / 4 by positivity)
  refine ⟨7 / 2 * c + R + 1, by positivity, fun κ v hvW f hf => ?_⟩
  obtain ⟨hdom, hb⟩ := hpot v hvW f hf
  have hv : MemLp v (ENNReal.ofReal p) μcell := hvW.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hi, he⟩ := Uniqueness.form_self_re L v κ hv.aestronglyMeasurable hdom
  have hlow := integral_mono_ae hdom.2.neg hi (.of_forall fun x => by
    change -(|v x| * ‖f x‖^2) ≤ v x * ‖f x‖^2
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le _) (sq_nonneg _))
  change (∫ x, -(|v x| * ‖f x‖^2) ∂μcell) ≤ _ at hlow
  rw [integral_neg] at hlow
  refine ⟨hdom, ?_⟩
  have hfree := kinetic_h1_coercive_any_momentum L κ hf
  change c / 2 * fourierEnergy f ≤ _ at hfree
  rw [Uniqueness.inner2_self_re hf.1, he]
  dsimp only [c] at *
  linarith

end ThermalCrystals.SpectralLimit
