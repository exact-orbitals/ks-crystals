import ThermalCrystals.Ground.TwoHoleFormPairDerivatives

/-! # The single physical two-hole multiplication increment and its separated terms -/

noncomputable section
open MeasureTheory Set Metric
open scoped ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator
open private frozen_decompose from ThermalCrystals.Ground.TwoHoleCoulombAverage
open private columnPair_integrable from ThermalCrystals.Ground.TwoHoleFormPolarization
open private greenValue_eqOn greenProjection_zero from ThermalCrystals.GreenLocalRepresentative

/-- Varying a single tag against its exterior spectators and the nuclear motif, including
the exact finite regularization at the tag's own site. -/
def twoHoleOneTagIncrement {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Cell) (x : Phys)
    {n : ℕ} (q : SectorConfig n) : ℝ :=
  twoHoleTaggedPotential M l hl g.value q (c+greenProjection (Λ.supercell l hl) x) -
    twoHoleTaggedPotential M l hl g.value q c +
    twoHoleSiteCharge M l hl c*(twoHolePoleCorrection g x-twoHolePoleCorrection g 0)

/-- Exactly one distinguished-pair Green interaction, with its value at the fixed centres
subtracted. It is a scalar on the entire spectator Hilbert space. -/
def twoHoleSelectedPairIncrement {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (c R : Cell) (x y : Phys) : ℝ :=
  g.value ((R+greenProjection S y)-(c+greenProjection S x))-g.value (R-c)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "L" => Λ.supercell l hl

/-- The physical multiplication potential appearing in the difference of the shifted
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
  have eq := frozen_decompose M l hl hN g.value c R q X Y
  change twoHoleFrozenCoulomb M l hl hN g.value X Y q + _+_-_ -
    (twoHoleFrozenCoulomb M l hl hN g.value (c+greenProjection L 0) (R+greenProjection L 0) q + _+_-_) = _
  rw [greenProjection_zero,add_zero,add_zero,eq]
  unfold twoHoleOneTagIncrement twoHoleSelectedPairIncrement
  dsimp only [X,Y]
  ring

private theorem integrable_pair {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative L E.cell.green)
    (c R : Cell) (z : Phys × Phys) (u v : ColumnSpace' L n)
    (hi : ∀ w ∈ ({u,v}:Set (ColumnSpace' L n)), Integrable (fun p : ColumnIndex' n => E.twoHoleRegularPotential
      hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) z.1 z.2 p.2.2.2 * ‖w p‖^2) (columnMeasure' L n)) :
    let V (p : ColumnIndex' n) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) z.1 z.2 p.2.2.2
    Integrable (fun p => (V p : ℂ)*(conj (u p)*v p)) (columnMeasure' L n) := by
  have hmG := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have hq := (measurable_snd.comp (measurable_snd.comp measurable_snd) : Measurable (fun p : ColumnIndex' n => p.2.2.2))
  have hh : Measurable (fun p : ColumnIndex' n => twoHoleFrozenCoulomb M l hl hN g.value
      (c+greenProjection L z.1) (R+greenProjection L z.2) p.2.2.2) :=
    (coulomb_measurable_of M l hl hmG).comp ((twoTagJoin hN).measurable.comp (measurable_const.prodMk hq))
  apply columnPair_integrable _ (((hh.add_const _).add_const _).sub_const _) u v (hi u (by simp)) (hi v (by simp))

/-- Matrix elements of the actual shifted form difference are exactly the matrix elements
of multiplication by the same real physical increment, for arbitrary distinct exterior vectors. -/
theorem twoHoleShiftedFormPair_sub_reference {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative L E.cell.green)
    (c R : Cell) (C : ℝ) (z : Phys × Phys) (u v : ColumnSpace' L n)
    (hi : ∀ a ∈ ({z,0}:Set (Phys × Phys)), ∀ w ∈ ({u,v}:Set (ColumnSpace' L n)), Integrable (fun p : ColumnIndex' n =>
      E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a.1 a.2 p.2.2.2*‖w p‖^2) (columnMeasure' L n)) :
    E.twoHoleShiftedFormPair hN g c R C z.1 z.2 u v - E.twoHoleShiftedFormPair hN g c R C 0 0 u v =
      ∫ p : ColumnIndex' n, (E.twoHolePotentialIncrement hN g c R z p.2.2.2 : ℂ)*(conj (u p)*v p) ∂columnMeasure' L n := by
  let P (z : Phys × Phys) (p : ColumnIndex' n) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) z.1 z.2 p.2.2.2
  have eq (p : ColumnIndex' n) : (E.twoHolePotentialIncrement hN g c R z p.2.2.2 : ℂ)*(conj (u p)*v p) =
      (P z p : ℂ)*(conj (u p)*v p)-(P 0 p : ℂ)*(conj (u p)*v p) := by
    unfold twoHolePotentialIncrement
    change ((P z p-P 0 p : ℝ):ℂ)*_ = _
    push_cast
    ring
  simp only [eq]
  rw [integral_sub (integrable_pair E hN g c R z u v (hi z (by simp))) (integrable_pair E hN g c R 0 u v (hi 0 (by simp)))]
  change (_+(∫ p : ColumnIndex' n, (P z p:ℂ)*(conj (u p)*v p) ∂columnMeasure' L n)+_) -
    (_+(∫ p : ColumnIndex' n, (P 0 p:ℂ)*(conj (u p)*v p) ∂columnMeasure' L n)+_) = _
  ring

end GroundCell
end ThermalCrystals.Ground
