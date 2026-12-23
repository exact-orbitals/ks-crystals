module

public import ThermalCrystals.Ground.KatoGreenForm
public import ThermalCrystals.Ground.KatoGreenTail
public import ThermalCrystals.Ground.KatoFormLimit
public import ThermalCrystals.Ground.GroundPotentialUniqueness

/-! # Kato potentials are form small on the torus

For a potential `w` in the Kato class and every `ε > 0` there is `C` such that
`∫ |w| |f|² ≤ ε T(f) + C ‖f‖²` for all `f` in `H¹` of the unit cell, where `T(f)` is the kinetic
energy. -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open Uniqueness

/-- A Kato potential is infinitesimally form bounded with respect to the kinetic energy of periodic
functions. -/
theorem torus_h1_form_bound_of_kato (L : Lattice) {w : Cell → ℝ} (hw : Kato L w) :
    ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ f : Cell → ℂ, MemH1 f →
      Integrable (fun x => |w x| * ‖f x‖ ^ 2) μcell ∧
      (∫ x, |w x| * ‖f x‖ ^ 2 ∂μcell) ≤
        ε * (kinForm L 0 f f).re + C * (∫ x, ‖f x‖ ^ 2 ∂μcell) := by
  obtain ⟨G, hG, hmG, even, tails⟩ := exists_kato_green_high_tail L
  let v := hw.1.mk w
  have hm : Measurable v := hw.1.stronglyMeasurable_mk.measurable
  have eqv : w =ᵐ[μcell] v := hw.1.ae_eq_mk
  have hv := kato_ae_transfer L hw eqv
  have hA : 0 ≤ L.vol / (2 * Real.pi) := div_nonneg (vol_pos L).le (by positivity)
  have bounded := torus_form_bound_of_small_green_tails L v G hm hmG hA
    (fun _ hδ => tails hv hδ) (fun _ u hu hn ⟨_, hB⟩ mass row =>
      KatoGreen.periodicGreen_form L hG even u hu hn hB mass row)
  intro ε hε
  obtain ⟨C, hC, form⟩ := bounded ε hε
  refine ⟨C, hC, fun f hf => ?_⟩
  have eq : (fun x => |w x| * ‖f x‖ ^ 2) =ᵐ[μcell] (fun x => |v x| * ‖f x‖ ^ 2) :=
    eqv.mono fun x hx => congrArg (fun q : ℝ => |q| * ‖f x‖ ^ 2) hx
  exact ⟨(form f hf).1.congr eq.symm, (integral_congr_ae eq).le.trans (form f hf).2⟩

/-- A Kato potential is form bounded with a constant less than one, uniformly in the quasimomentum.
-/
theorem strictZoneFormBound_of_kato (L : Lattice) {w : Cell → ℝ} (hw : Kato L w) :
    StrictZoneFormBound L w :=
  strictZoneFormBound_of_zero_fibre (torus_h1_form_bound_of_kato L hw)

end ThermalCrystals.Ground
