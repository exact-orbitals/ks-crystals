module

public import ThermalCrystals.Ground.KatoFormBound
public import ThermalCrystals.Uniqueness.DensityComparison

/-!
# The potential at positive temperature is unique

Two real Kato potentials that represent the same bounded density at inverse temperature `β > 0`,
one at chemical potential `0` and one at `μ`, differ by the constant `μ`. The proof needs neither
a positive lower bound nor regularity of the density. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace ThermalCrystals.Interacting
open Uniqueness

/-- Every Kato potential has fibre forms bounded below uniformly over the zone, and
summable Fermi–Dirac occupations, energies and entropies at every positive inverse
temperature. -/
theorem gibbsFormBounds_of_kato {L : Lattice} {v : Cell → ℝ} (hv : Kato L v) :
    GibbsFormBounds L v := by
  obtain ⟨a, ⟨ha₀, ha₁⟩, D, hD, bound⟩ := Ground.strictZoneFormBound_of_kato L hv
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hac : 0 < (1 - a) * c := mul_pos (sub_pos.mpr ha₁) hc
  let C := D + (1 - a) * (7 * c)
  have hC : 0 ≤ C := add_nonneg hD (mul_nonneg (sub_pos.mpr ha₁).le (by positivity))
  have coercive (κ) (hκ : κ ∈ BZ) (f : Cell → ℂ) (hf : FormDom v f) :
      (1 - a) * c * (∑' n : Fin 3 → ℤ, (1 + ∑ i, (n i : ℝ) ^ 2) * ‖coeff f n‖ ^ 2) -
        C * (∫ x, ‖f x‖ ^ 2 ∂μcell) ≤ (form L v κ f f).re := by
    obtain ⟨hi, eqn⟩ := form_self_re L v κ hv.1 hf
    have neg := integral_mono_ae hf.2.neg hi (Eventually.of_forall fun x => by
      change -(|v x| * ‖f x‖ ^ 2) ≤ v x * ‖f x‖ ^ 2
      nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (v x)) (sq_nonneg ‖f x‖)])
    simp only [Pi.neg_apply, integral_neg] at neg
    have small := (bound κ hκ f hf.1).2
    have free := mul_le_mul_of_nonneg_left (kinetic_h1_coercive L hκ hf.1) (sub_pos.mpr ha₁).le
    rw [eqn]
    dsimp only [C, c] at *
    linarith
  have lower (κ) (hκ : κ ∈ BZ) (f : Cell → ℂ) (hf : FormDom v f) :
      -C * (inner2 f f).re ≤ (form L v κ f f).re := by
    rw [inner2_self_re hf.1.1]
    have hn : 0 ≤ ∑' n : Fin 3 → ℤ, (1 + ∑ i, (n i : ℝ) ^ 2) * ‖coeff f n‖ ^ 2 :=
      tsum_nonneg fun _ => by positivity
    linarith [coercive κ hκ f hf, mul_nonneg hac.le hn]
  refine ⟨hv, ⟨C, hC, lower⟩, ?_⟩
  intro κ hκ E β hβ μ
  apply fd_spectral_summability E.ε hβ μ C hC
  · intro i
    have low := lower κ hκ _ (E.eigen i).1
    rw [(E.eigen i).2 _ (E.eigen i).1, E.orthonormal i i, ite_eq_left rfl,
      mul_one, Complex.ofReal_re, Complex.one_re, mul_one] at low
    exact low
  · intro t ht
    exact canonical_heat_trace E hac (coercive κ hκ) ht

/-- **Uniqueness of the potential at positive temperature**, for every lattice. If a Kato
potential `v` represents the bounded density `n` at `(β, 0)` and a Kato potential `w`
represents `n` at `(β, μ)`, then `w = v + μ` almost everywhere. -/
theorem kato_potential_unique {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {n v w : Cell → ℝ}
    (hn : MemLp n ∞ μcell) (hv : Kato L v) (hw : Kato L w)
    (V : BlochFDRep L β 0 v n) (W : BlochFDRep L β μ w n) :
    w =ᵐ[μcell] fun x => v x + μ := by
  have equal := (density_comparison hβ (gibbsFormBounds_of_kato hv) (gibbsFormBounds_of_kato hw)
    hn hn V W).2 (by simp)
  filter_upwards [equal] with x hx
  linarith

end ThermalCrystals.Interacting
