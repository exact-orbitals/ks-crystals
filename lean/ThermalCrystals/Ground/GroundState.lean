module

public import ThermalCrystals.Ground.GroundDensityFloor
public import ThermalCrystals.Ground.KatoFormBound
public import ThermalCrystals.Ground.CoolingBound
public import ThermalCrystals.Ground.GroundLimitExists
public import ThermalCrystals.Ground.GroundLimitRemainder
public import ThermalCrystals.Ground.PositiveTargetInverse

/-! # Representation of the ground-state density

The limit density is continuous and has a positive lower bound. The finite temperature inverse,
cooled to temperature zero at fixed density, gives the potential. The integrated cusp condition
gives its singular part. -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open Uniqueness

/-- **Representation in the ground state.** Let `V` be the nuclear potential of a crystal for a
periodic Green function `G`. A density limit exists. Every density limit has a continuous density
`n` with a positive minimum, `q` electrons per cell and second derivatives in `L²`. A Kato
potential `v` in weak `L³` represents `n` in the ground state with `q` electrons per cell, and
`v + V` is in `L³`. Every ground-state representation of `n` has `q` electrons per cell, and every
Kato potential that represents `n` equals `v` up to a constant. No potential in `L³` represents
`n`, at any Fermi level and any filling. -/
theorem ground_state_representation {Λ : Lattice} (M : NeutralMotif Λ) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) :
    (∃ ν : Measure Cell, IsGroundLimit M ν) ∧
    ∀ ν : Measure Cell, IsGroundLimit M ν →
      ∃ (n : C(Cell, ℝ)) (v : Cell → ℝ) (μ : ℝ) (O : GroundOccupation Λ v μ M.q),
        ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (n x)) ∧
        (∃ m > (0:ℝ), ∀ x, m ≤ n x) ∧ (∫ x, n x ∂cellMeasure Λ) = M.q ∧ InW2p Λ 2 n ∧
        Kato Λ v ∧ Interacting.WeakCellL3 Λ v ∧ O.density =ᵐ[μcell] n ∧
        MemLp (fun x => v x + Interacting.nuclear Λ M G x) 3 μcell ∧
        (∀ w μ' q' (W : GroundOccupation Λ w μ' q'), W.density =ᵐ[μcell] n →
          q' = M.q ∧ (Kato Λ w → ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c)) ∧
        ∀ w μ' q', MemLp w 3 μcell →
          ¬ ∃ W : GroundOccupation Λ w μ' q', W.density =ᵐ[μcell] n := by
  refine ⟨exists_groundLimit M, fun ν hν => ?_⟩
  have := hν.1
  obtain ⟨S, hS⟩ := hν.exists_sequence
  obtain ⟨n, g, nonneg, rep, lap, g2, signed⟩ := hS.regular_density hG
  have mass := hS.mass n.continuous nonneg rep
  have floor := hS.positive n.continuous nonneg rep fun x => by
    obtain ⟨b, hb, L₀, h⟩ := GroundCell.exists_floor M x
    exact ⟨b, hb, (S.size_tendsto.eventually_ge_atTop L₀).mono fun j hj =>
      h _ _ hj _ _ (S.isDensity j)⟩
  obtain ⟨v, O, v2, same, residual⟩ := positive_target_ground_inverse_of_cooling_bound Λ
    n.continuous floor mass lap g2 (exists_coolingBound Λ n.continuous floor lap g2)
  have remainder := ground_nuclear_remainder n.continuous floor signed residual
  obtain ⟨weakNuclear, strongNuclear⟩ := Interacting.nuclear_weak_not_strong_cubic M hG
  have weak : Interacting.WeakCellL3 Λ v := by
    simpa only [add_sub_cancel_right] using
      (Interacting.weakCellL3_of_memLp Λ remainder).sub weakNuclear
  have kato : Kato Λ v := kato_of_memLp Λ (s := 2) (by norm_num) (by simpa using v2)
  have pos (x : Cell) : 0 < n x := floor.choose_spec.1.trans_le (floor.choose_spec.2 x)
  have cellMass : (∫ x, n x ∂cellMeasure Λ) = M.q := (O.filling_eq_of_density same).symm
  have unique (w : Cell → ℝ) (μ' q' : ℝ) (W : GroundOccupation Λ w μ' q')
      (hW : W.density =ᵐ[μcell] n) :
      q' = M.q ∧ (Kato Λ w → ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c) :=
    ⟨(W.filling_eq_of_density hW).trans cellMass, fun kw =>
      (O.eq_add_const_of_density_eq W v2 kw (strictZoneFormBound_of_kato Λ kw)
        n.continuous pos same hW).2⟩
  refine ⟨n, v, 0, O, rep, floor, cellMass, ⟨n.continuous.memLp_of_hasCompactSupport
    (.of_compactSpace _), g, lap, g2⟩, kato, weak, same, remainder, unique,
    fun w μ' q' hw ⟨W, hW⟩ => ?_⟩
  obtain ⟨c, hc⟩ :=
    (unique w μ' q' W hW).2 (kato_of_memLp Λ (s := 3) (by norm_num) (by simpa using hw))
  refine strongNuclear (((remainder.sub hw).add (memLp_const c)).ae_eq ?_)
  filter_upwards [hc] with x hx
  simp only [Pi.add_apply, Pi.sub_apply, hx]
  ring

end ThermalCrystals.Ground
