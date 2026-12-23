module

public import ThermalCrystals.GibbsLimitExistence
public import ThermalCrystals.SpinDensityRepresentation

/-!
# Representation at positive temperature

Every density limit is the density of non-interacting electrons in a potential. The total density
is the case of both spins of the results for the electrons with spin in a set `S`
(`IsSpinGibbsLimit.regular_density`). The one-body inverse (`potential_of_signed_density`) then
gives the potential. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Interacting

/-- **Regularity of the density limits.** Every density limit has a continuous density `n` with a
positive minimum, whose Laplacian `g` is in `L²` and satisfies `g + 4 V n ∈ L³`. -/
theorem IsGibbsLimit.regular_density {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (hβ : 0 < β)
    {t : ∀ l : ℕ, SpinTrace (M.q * l ^ 3)} {ν : Measure Cell} (hν : IsGibbsLimit M β t ν)
    {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) :
    ∃ (n : C(Cell, ℝ)) (g : Cell → ℝ),
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (n x)) ∧
      (∃ m > (0:ℝ), ∀ x, m ≤ n x) ∧ IsLaplacian Λ n g ∧ MemLp g 2 μcell ∧
      MemLp (fun x => g x + 4 * nuclear Λ M G x * n x) 3 μcell := by
  refine (isSpinGibbsLimit_univ.2 hν).regular_density hβ ?_ hG
  rintro rfl
  exact (Nat.cast_pos.mpr M.q_pos).ne (by simpa using mass_of_gibbsLimit hν : (0:ℝ) = M.q)

/-- **Representation at positive temperature.** Let `V` be the nuclear potential of a crystal for a
periodic Green function `G`, and let `β > 0`. For each size of the pieces, `t` says whether the
numbers of electrons of each spin are free or fixed. A density limit exists. Every density limit has
a continuous density `n` with a positive minimum, `q` electrons per cell and second derivatives in
`L²`. A Kato potential `v` in weak `L³` represents `n` at inverse temperature `β` and chemical
potential `0`, and `v + V` is in `L³`. Every Kato potential that represents `n` at `(β, μ)` equals
`v + μ` almost everywhere. No potential in `L³` represents `n`, at any chemical potential. -/
theorem positive_temperature_representation {Λ : Lattice} (M : NeutralMotif Λ) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) {β : ℝ} (hβ : 0 < β) (t : ∀ l : ℕ, SpinTrace (M.q * l ^ 3)) :
    (∃ ν : Measure Cell, IsGibbsLimit M β t ν) ∧
    ∀ ν : Measure Cell, IsGibbsLimit M β t ν →
      ∃ (n : C(Cell, ℝ)) (v : Cell → ℝ),
        ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (n x)) ∧
        (∃ m > (0:ℝ), ∀ x, m ≤ n x) ∧ (∫ x, n x ∂cellMeasure Λ) = M.q ∧ InW2p Λ 2 n ∧
        Kato Λ v ∧ WeakCellL3 Λ v ∧ Nonempty (BlochFDRep Λ β 0 v n) ∧
        MemLp (fun x => v x + nuclear Λ M G x) 3 μcell ∧
        (∀ w μ, Kato Λ w → Nonempty (BlochFDRep Λ β μ w n) → w =ᵐ[μcell] fun x => v x + μ) ∧
        ∀ w μ, MemLp w 3 μcell → ¬ Nonempty (BlochFDRep Λ β μ w n) := by
  refine ⟨exists_gibbsLimit M hβ t, fun ν hν => ?_⟩
  obtain ⟨n, g, rep, floor, lap, hg, signed⟩ := hν.regular_density hβ hG
  obtain ⟨v, potential⟩ := potential_of_signed_density hβ hG M n floor lap hg signed
  refine ⟨n, v, rep, floor, ?_, ⟨n.continuous.memLp_of_hasCompactSupport (.of_compactSpace _),
    g, lap, hg⟩, potential⟩
  obtain ⟨m, hm, hn⟩ := floor
  rw [← mass_of_gibbsLimit hν, rep, measureReal_def, withDensity_apply _ .univ,
    Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => hm.le.trans (hn x)) n.continuous.aestronglyMeasurable]

end ThermalCrystals.Interacting
