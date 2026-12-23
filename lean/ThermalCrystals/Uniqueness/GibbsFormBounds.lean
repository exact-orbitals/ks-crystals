module

public import ThermalCrystals.Uniqueness.Tails

/-! # Form bounds that are uniform in the quasi-momentum -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ThermalCrystals.Uniqueness

/-- A periodic Kato potential whose Bloch forms are bounded below uniformly in the quasi-momentum
and for which the sums of the Fermi–Dirac occupations, the energies and the entropies converge. -/
structure GibbsFormBounds (L : Lattice) (v : Cell → ℝ) : Prop where
  kato : ThermalCrystals.Kato L v
  lower : ∃ C ≥ (0:ℝ), ∀ κ ∈ BZ, ∀ f : Cell → ℂ, FormDom v f →
    -C * (inner2 f f).re ≤ (form L v κ f f).re
  occupation : ∀ {κ : Fin 3 → ℝ}, κ ∈ BZ → ∀ E : Eigenbasis L v κ, ∀ {β : ℝ}, 0 < β → ∀ μ : ℝ,
    Summable (fun i => fd β μ (E.ε i)) ∧
    Summable (fun i => E.ε i * fd β μ (E.ε i)) ∧
    Summable (fun i => fdEntropy (fd β μ (E.ε i))) ∧
    Summable (fun i => (E.ε i-μ)*fd β μ (E.ε i)-fdEntropy (fd β μ (E.ε i))/β)

end ThermalCrystals.Uniqueness
