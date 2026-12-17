import ThermalCrystals.Uniqueness.Tails

/-! Periodic form control for the two potentials actually compared in Bloch gauge uniqueness. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ThermalCrystals.Uniqueness

/-- A uniform lower bound for the forms and the four convergent spectral sums used by
the finite-temperature Gibbs comparison. -/
structure GibbsFormBounds (L : Lattice) (v : Cell → ℝ) : Prop where
  kato : ThermalCrystals.Kato L v
  lower : ∃ C ≥ (0:ℝ), ∀ κ ∈ BZ, ∀ f : Cell → ℂ, FormDom v f →
    -C * (inner2 f f).re ≤ (form L v κ f f).re
  occupation : ∀ {κ : Fin 3 → ℝ}, κ ∈ BZ → ∀ E : Eigenbasis L v κ, ∀ {β : ℝ}, 0 < β → ∀ μ : ℝ,
    Summable (fun i => fd β μ (E.ε i)) ∧
    Summable (fun i => E.ε i * fd β μ (E.ε i)) ∧
    Summable (fun i => fdEntropy (fd β μ (E.ε i))) ∧
    Summable (fun i => (E.ε i-μ)*fd β μ (E.ε i)-fdEntropy (fd β μ (E.ε i))/β)

theorem GibbsFormBounds.of_kato {L : Lattice}
    (input : ∀ U : Phys → ℝ, Inputs.KatoFormBound 3 U) {v : Cell → ℝ} (hv : ThermalCrystals.Kato L v) :
    GibbsFormBounds L v := ⟨hv, kato_uniform_semibounded L input hv,
      fun {_} hκ E {_} hβ μ => kato_fd_summability L input hv hκ E hβ μ⟩

end ThermalCrystals.Uniqueness
