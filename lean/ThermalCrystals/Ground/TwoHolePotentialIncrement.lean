module

public import ThermalCrystals.Ground.TwoHoleFormPairDerivatives

/-! # The single two-hole multiplication increment and its separated terms -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Spectator

/-- Varying a single tag against its exterior spectators and the nuclear motif, including
the exact finite regularization at the tag's own site. -/
def twoHoleOneTagIncrement {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Cell) (x : Phys)
    {n : ℕ} (q : SectorConfig n) : ℝ :=
  twoHoleTaggedPotential M l hl g.value q (c+greenProjection (Λ.supercell l hl) x) -
    twoHoleTaggedPotential M l hl g.value q c +
    twoHoleSiteCharge M l hl c*(twoHolePoleCorrection g x-twoHolePoleCorrection g 0)

/-- The one-tag increment vanishes at zero displacement. -/
theorem twoHoleOneTagIncrement_zero {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Cell) {n : ℕ}
    (q : SectorConfig n) : twoHoleOneTagIncrement M l hl g c 0 q = 0 := by
  simp only [twoHoleOneTagIncrement, greenProjection_zero, add_zero, sub_self, mul_zero]

/-- Exactly one distinguished-pair Green interaction, with its value at the fixed centres
subtracted. It is a scalar on the entire spectator Hilbert space. -/
def twoHoleSelectedPairIncrement {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (c R : Cell) (x y : Phys) : ℝ :=
  g.value ((R+greenProjection S y)-(c+greenProjection S x))-g.value (R-c)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "L" => Λ.supercell l hl

/-- The multiplication potential appearing in the difference of the shifted
two-hole forms. Its reference value, remaining-electron interactions and ground energy cancel. -/
def twoHolePotentialIncrement {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative L E.cell.green)
    (c R : Cell) (z : Phys × Phys) (q : SectorConfig n) : ℝ :=
  let P := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R)
  P z.1 z.2 q-P 0 0 q

/-- Exact pointwise splitting into two one-tag potentials and the scalar mutual pair.
Both own coordinates may coincide with their chosen centres. -/
theorem twoHolePotentialIncrement_split {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative L E.cell.green)
    (c R : Cell) (z : Phys × Phys) (q : SectorConfig n) :
    E.twoHolePotentialIncrement hN g c R z q =
      twoHoleOneTagIncrement M l hl g c z.1 q+twoHoleOneTagIncrement M l hl g R z.2 q+
        twoHoleSelectedPairIncrement g c R z.1 z.2 := by
  let X := c+greenProjection L z.1
  let Y := R+greenProjection L z.2
  have eq := coulombPotential_decompose M l hl hN g.value c R q X Y
  change twoHoleCoulombPotential M l hl hN g.value X Y q + _+_-_ -
    (twoHoleCoulombPotential M l hl hN g.value (c+greenProjection L 0) (R+greenProjection L 0) q + _+_-_) = _
  rw [greenProjection_zero,add_zero,add_zero,eq]
  unfold twoHoleOneTagIncrement twoHoleSelectedPairIncrement
  dsimp only [X,Y]
  ring

private theorem integrable_pair {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative L E.cell.green)
    (c R : Cell) (z : Phys × Phys) (u v : ColumnSpace' L n)
    (hi : ∀ w ∈ ({u,v}:Set (ColumnSpace' L n)), Integrable (fun p : TwoColumnIndex n => E.twoHoleRegularPotential
      hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) z.1 z.2 p.2.2.2 * ‖w p‖^2) (twoTagColumnMeasure L n)) :
    let V (p : TwoColumnIndex n) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) z.1 z.2 p.2.2.2
    Integrable (fun p => (V p : ℂ)*(conj (u p)*v p)) (twoTagColumnMeasure L n) := by
  have hmG := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have hq := (measurable_snd.comp (measurable_snd.comp measurable_snd) : Measurable (fun p : TwoColumnIndex n => p.2.2.2))
  have hh : Measurable (fun p : TwoColumnIndex n => twoHoleCoulombPotential M l hl hN g.value
      (c+greenProjection L z.1) (R+greenProjection L z.2) p.2.2.2) :=
    (GibbsNonvacuity.coulomb_measurable M l hl hmG).comp ((twoTagJoin hN).measurable.comp (measurable_const.prodMk hq))
  apply columnPair_integrable _ (((hh.add_const _).add_const _).sub_const _) u v (hi u (by simp)) (hi v (by simp))

/-- Matrix elements of the shifted form difference are exactly the matrix elements
of multiplication by the same real increment, for arbitrary distinct exterior vectors. -/
theorem twoHoleShiftedFormPair_sub_reference {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative L E.cell.green)
    (c R : Cell) (C : ℝ) (z : Phys × Phys) (u v : ColumnSpace' L n)
    (hi : ∀ a ∈ ({z,0}:Set (Phys × Phys)), ∀ w ∈ ({u,v}:Set (ColumnSpace' L n)), Integrable (fun p : TwoColumnIndex n =>
      E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a.1 a.2 p.2.2.2*‖w p‖^2) (twoTagColumnMeasure L n)) :
    E.twoHoleShiftedFormPair hN g c R C z.1 z.2 u v - E.twoHoleShiftedFormPair hN g c R C 0 0 u v =
      ∫ p : TwoColumnIndex n, (E.twoHolePotentialIncrement hN g c R z p.2.2.2 : ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure L n := by
  let P (z : Phys × Phys) (p : TwoColumnIndex n) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) z.1 z.2 p.2.2.2
  have eq (p : TwoColumnIndex n) : (E.twoHolePotentialIncrement hN g c R z p.2.2.2 : ℂ)*(conj (u p)*v p) =
      (P z p : ℂ)*(conj (u p)*v p)-(P 0 p : ℂ)*(conj (u p)*v p) := by
    unfold twoHolePotentialIncrement
    change ((P z p-P 0 p : ℝ):ℂ)*_ = _
    push_cast
    ring
  simp only [eq]
  rw [integral_sub (integrable_pair E hN g c R z u v (hi z (by simp))) (integrable_pair E hN g c R 0 u v (hi 0 (by simp)))]
  change (_+(∫ p : TwoColumnIndex n, (P z p:ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure L n)+_) -
    (_+(∫ p : TwoColumnIndex n, (P 0 p:ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure L n)+_) = _
  ring

end GroundCell
end ThermalCrystals.Ground
