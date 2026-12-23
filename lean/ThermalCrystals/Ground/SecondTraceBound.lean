module

public import ThermalCrystals.Ground.JetRemainder
public import ThermalCrystals.Ground.RemainderUnderBoundedMap
public import ThermalCrystals.Ground.SecondNucleusColumnBound
public import ThermalCrystals.Ground.OneTagProfileSelection
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The second trace from the trace at the first nucleus

Near the second nucleus the second trace of the two-tag column is the exponential factor times the
one-tag trace at the first nucleus with one more electron held at `R + y`, behind the mask. -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter Set Topology

namespace ThermalCrystals.Ground
open Interacting Transport ThinTrace

private theorem weightedPull_sub {K H : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    (S : Lattice) (R : Phys) (ζ : ℝ) {b : ℝ} (hfit : ‖toCoordCLM S‖ * b < 1 / 2)
    (P : K →L[ℂ] Lp H 2 (cellMeasure S)) (v w : K) :
    (fun y : Phys => Real.exp (ζ * ‖y‖) • P (v - w) (reducePosition S (R + y))) =ᵐ[
      volume.restrict (ball (0 : Phys) b)] fun y =>
        Real.exp (ζ * ‖y‖) • P v (reducePosition S (R + y)) -
        Real.exp (ζ * ‖y‖) • P w (reducePosition S (R + y)) := by
  have hs := ae_chartDisp_of_ae S (R := R) (Lp.coeFn_sub (P v) (P w))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (ball_subset_chartDisp S R hfit) hs] with y hy
  rw [map_sub, hy, Pi.sub_apply]
  exact smul_sub (Real.exp (ζ * ‖y‖)) (P v (reducePosition S (R + y))) (P w (reducePosition S (R + y)))

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "K₁" => ColumnSpace S (spectators M l)
local notation "K₂" => ColumnSpace' S (M.q*l^3-2)

/-- If the columns `f x` differ from `z` by `o(‖x‖ ^ (3 / 2))`, then the same holds, in the sense of
`SmallRows`, after one spectator is held at `R + y` behind the two-hole mask. -/
theorem selectedSmallRows (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
    (c R : Phys) {ζ δ b : ℝ} (hζ : 0 ≤ ζ) (hδ : 0 < δ)
    (hfit : ‖toCoordCLM S‖ * b < 1 / 2) (hcell : ‖toCoordCLM S‖ * b < δ / (l : ℝ))
    {d : ℕ} (f : MixedSobolev.PartialWaveSpace d → K₁) (z : K₁) (u : Phys → K₂)
    (small : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ᵐ x ∂(volume.restrict (ball (0 : MixedSobolev.PartialWaveSpace d) r)),
        ColumnSpectatorAntisymm S (f x - z) ∧ ‖f x - z‖ ≤ ε * ‖x‖ ^ (3 / 2 : ℝ)) :
    let P := selectionMap S (spectators_eq_succ hN) (E.twoHoleSmoothMask c R δ)
    ((fun y : Phys => P z (reducePosition S (R + y))) =ᵐ[volume.restrict (ball 0 b)] u) →
      SmallRows (d := d) b
        (fun x y => Real.exp (ζ * ‖y‖) • P (f x) (reducePosition S (R + y)))
        (fun y => Real.exp (ζ * ‖y‖) • u y) := by
  intro P hu
  let W := fun (v : K₁) (y : Phys) => Real.exp (ζ * ‖y‖) • P v (reducePosition S (R + y))
  refine smallRows_of_remainder (d := d) (a := b) (Real.exp_pos (ζ*b))
    f z (ColumnSpectatorAntisymm S) W small ?_ ?_ ?_ ?_
  · exact weightedPull_sub S R ζ hfit P
  · intro v
    exact E.integrableOn_selection hN c R (δ := δ) hζ hfit v
  · intro v hv
    exact (E.selection_bound hN c R hζ hδ hfit hcell v hv.norm_spectatorPermIndex).2
  · filter_upwards [hu] with y hy
    exact congrArg (fun v : K₂ => Real.exp (ζ * ‖y‖) • v) hy

end GroundCell

/-- The physical width δ is the mask inside the product-ball limit.
The selection formula is used only on tests fixed before the X integral. -/
theorem secondTrace_of_oneHoleJet
    {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys) {ρ Z σ ζ δ : ℝ}
    (hc : OneHoleCentre M c ρ Z) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hδ : 0 < δ)
    (hσδ : 64 * σ ^ 2 ≤ 40 * δ ^ 2) (d : ℕ) :
    ∃ L : ℕ, ∀ l (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3) (i : Fin (2*d+1)) {b : ℝ},
      let S := Λ.supercell l hl
      let z := oneHoleMaskedTrace E c Z σ d i
      let P := selectionMap S (GroundCell.spectators_eq_succ hN) (E.twoHoleSmoothMask c R δ)
      ‖toCoordCLM S‖ * b < 1 / 2 → ‖toCoordCLM S‖ * b < δ / (l : ℝ) →
      (∀ y : Phys, ‖y‖ < b →
        holeFactor (reducePosition S c) (σ / (l : ℝ)) (reducePosition S (R + y)) = 1) →
      ∀ u : Phys → ColumnSpace' S (M.q*l^3-2),
        ((fun y : Phys => P z (reducePosition S (R + y))) =ᵐ[volume.restrict (ball 0 b)] u) →
        ContinuousOn (fun y => Real.exp (ζ * ‖y‖) • u y) (ball 0 b) →
        ∀ y ∈ ball (0 : Phys) b, E.twoHoleSecondTrace hN c R Z ζ δ d i y = u y := by
  obtain ⟨L, data⟩ := maskedTrace_remainder M c hc hσ d
  refine ⟨L, ?_⟩
  intro l hl late E hN i b S z P hfit hcell hh u hu hg
  let f := oneHoleMaskedLiftedProfile E c Z σ d i
  let V := fun (x : MixedSobolev.PartialWaveSpace d) (y : Phys) =>
    Real.exp (ζ * ‖y‖) • P (f x) (reducePosition S (R + y))
  refine E.secondTrace_of_smallRows hN c R Z ζ δ d i (a := b) V u
    (E.integrableOn_selection_mode hN c R Z ζ δ hfit d i) hg ?_ ?_
  · intro y t _ sub
    exact E.ae_selection_integral hN c R Z ζ σ δ hζ hσ hσδ hfit hh d i measurableSet_ball sub
  · exact E.selectedSmallRows hN c R hζ hδ hfit hcell (d := d) f z u
      (data l hl late E i) hu

end ThermalCrystals.Ground
