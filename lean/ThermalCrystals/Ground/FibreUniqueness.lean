module

public import ThermalCrystals.Ground.LocalGauge
public import ThermalCrystals.Ground.FibreRepresentatives
public import ThermalCrystals.FDSpectralTail

/-! # Uniqueness of the potential up to a constant

If two potentials have ground states of independent electrons with the same continuous positive
density, one of them is in `L²`, and the other is form bounded with a constant less than one, then
the potentials differ by a constant. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open Uniqueness

/-- An infinitesimal form bound for periodic functions gives a form bound with a constant less than
one for every quasimomentum. -/
theorem strictZoneFormBound_of_zero_fibre {L : Lattice} {w : Cell → ℝ}
    (zeroBound : ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ f : Cell → ℂ, MemH1 f →
      Integrable (fun x => |w x| * ‖f x‖ ^ 2) μcell ∧
      (∫ x, |w x| * ‖f x‖ ^ 2 ∂μcell) ≤
        ε * (kinForm L 0 f f).re + C * (∫ x, ‖f x‖^2 ∂μcell)) :
    StrictZoneFormBound L w := by
  obtain ⟨D₀, hD₀⟩ := kinForm_self_le L
  let D := |D₀| + 1
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hD : 0 < D := by dsimp [D]; positivity
  let ε := c / (2*D)
  have hε : 0 < ε := div_pos hc (by positivity)
  have heq : ε * (2*D) = c := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C, hC, bound⟩ := zeroBound ε hε
  refine ⟨1/2, by constructor <;> norm_num, 7*c/2 + C, by positivity, ?_⟩
  intro κ hκ f hf
  obtain ⟨fi, pot⟩ := bound f hf
  refine ⟨fi, ?_⟩
  let H := ∑' n : Fin 3 → ℤ, (1 + ∑ j, ((n j : ℝ))^2) * ‖coeff f n‖^2
  have hH : 0 ≤ H := tsum_nonneg fun _ => by positivity
  have zeroBZ : (0 : Fin 3 → ℝ) ∈ BZ := by intro i _; norm_num
  have hK : (kinForm L 0 f f).re ≤ D*H :=
    (hD₀ 0 zeroBZ f hf).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self D₀]) hH)
  have small : ε * (kinForm L 0 f f).re ≤ c/2 * H := calc
    _ ≤ ε * (D*H) := mul_le_mul_of_nonneg_left hK hε.le
    _ = _ := by
      have scaled : ε * D = c / 2 := by linarith only [heq]
      rw [← mul_assoc, scaled]
  have free := kinetic_h1_coercive L hκ hf
  change c*H ≤ _ at free
  nlinarith only [pot, small, free]

/-- With such a bound the form of `w` is bounded from below, and in every fiber only finitely many
eigenvalues lie below a given level. -/
theorem StrictZoneFormBound.eigenfunction_data {L : Lattice} {w : Cell → ℝ}
    (bound : StrictZoneFormBound L w) (hm : AEStronglyMeasurable w μcell) :
    ZoneFormBound L w ∧ ∀ κ ∈ BZ, ∀ F : Eigenbasis L w κ, ∀ t : ℝ, {j | F.ε j ≤ t}.Finite := by
  obtain ⟨a, ha, C, hC, rel⟩ := bound
  have c0 := kinCoercConst_pos L
  refine ⟨⟨hm, C, hC, ?_⟩, ?_⟩
  · intro κ hκ f hf
    obtain ⟨hi, pot⟩ := rel κ hκ f hf
    have kin : 0 ≤ (kinForm L κ f f).re := (FDSpectralTail.kinetic_fourier_hasSum L κ hf).nonneg
      (fun j => mul_nonneg (kin_nonneg L κ j) (sq_nonneg _))
    exact ⟨hi, pot.trans (add_le_add_left (mul_le_of_le_one_left kin ha.2.le) _)⟩
  · intro κ hκ F t
    have coerce (f : Cell → ℂ) (hf : FormDom w f) :
        ((1-a)*kinCoercConst L) * (∑' n : Fin 3 → ℤ, (1 + ∑ j, ((n j : ℝ))^2) * ‖coeff f n‖^2) -
          ((1-a)*(7*kinCoercConst L)+C) * (∫ x, ‖f x‖^2 ∂μcell) ≤ (form L w κ f f).re := by
      obtain ⟨hi, formEq⟩ := form_self_re L w κ hm hf
      have sign := integral_mono_ae hf.2.neg hi (Filter.Eventually.of_forall fun x => by
        change -(|w x| * ‖f x‖^2) ≤ w x * ‖f x‖^2
        nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (w x)) (sq_nonneg ‖f x‖)])
      change (∫ x, -(|w x| * ‖f x‖^2) ∂μcell) ≤ _ at sign
      rw [integral_neg] at sign
      have free := mul_le_mul_of_nonneg_left (kinetic_h1_coercive L hκ hf.1) (sub_nonneg.mpr ha.2.le)
      nlinarith only [formEq, sign, (rel κ hκ f hf.1).2, free]
    exact finite_le_of_summable_exp
      (canonical_heat_trace F (mul_pos (sub_pos.mpr ha.2) c0) coerce one_pos) t

/-- Two potentials with the same density and the same filling differ by a constant. -/
theorem eq_add_const_of_density_eq (L : Lattice)
    {v w n : Cell → ℝ} {μ μ' q : ℝ}
    (G : GroundOccupation L v μ q) (W : GroundOccupation L w μ' q)
    (hv : MemLp v 2 μcell) (hw : Kato L w) (bound : StrictZoneFormBound L w)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (hG : G.density =ᵐ[μcell] n) (hW : W.density =ᵐ[μcell] n) :
    ∃ c : ℝ, w =ᵐ[μcell] fun x => v x+c := by
  obtain ⟨zone, sublevel⟩ := bound.eigenfunction_data hw.1
  exact potential_unique_of_form_bounds L G W hv (kato_integrable L hw) bound zone
    (fun κ hκ E => finite_energy_le L hv hκ E μ) (fun κ hκ F => sublevel κ hκ F μ') hn hpos hG hW

end ThermalCrystals.Ground
