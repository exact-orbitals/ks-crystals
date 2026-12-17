import ThermalCrystals.Ground.PhysicalConormalSpectatorMask
import ThermalCrystals.Ground.TwoHoleTailYShiftKernel

/-!
# The shifted spectator mask identity for the physical y-difference

In a spectator-form difference the reference kinetic form cancels. The
remaining multiplication kernel moves the physical spectator multiplier
through a pairing. A scalar cutoff on the second slot is evaluated at the
shifted point. This identity does not include the transverse drift.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C b : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

local notation "S" => Λ.supercell l hl

/-- The difference of the reference pairs at two chart points moves one copy
of the same spectator multiplier to the second argument. -/
theorem JointPotentialMatrix.reference_pair_difference_mask_move
    (D : JointPotentialMatrix Q b) {z z' : Phys × Phys} (hz : ‖z‖ ≤ b) (hz' : ‖z'‖ ≤ b)
    {g : Rep n} (T : Q.Carrier →L[ℂ] Q.Carrier)
    (act : ∀ u, Q.evaluation (T u) = twoHoleColumnMult S g (Q.evaluation u)) (u v : Q.Carrier) :
    referenceChartPair Q (T (T u)) v z - referenceChartPair Q (T (T u)) v z' =
      referenceChartPair Q (T u) (T v) z - referenceChartPair Q (T u) (T v) z' := by
  have comm (w : Phys × Phys) (hw : ‖w‖ ≤ b) :
      referenceChartPair Q (T (T u)) v w - referenceChartPair Q (T u) (T v) w =
        inner ℂ (T (T u)) v - inner ℂ (T u) (T v) := by
    let val := fun p : ColumnIndex' n =>
      (iteratedFDeriv ℝ 0 (fun w => Γ.twoHolePotentialIncrement hN gr X Y w p.2.2.2) w Fin.elim0 : ℂ)
    let f (u v : Q.Carrier) (p : ColumnIndex' n) :=
      val p * (conj (Q.evaluation u p) * Q.evaluation v p)
    have left := (D.jets 0 Fin.elim0 w hw (T (T u)) v).2.1 rfl
    have right := (D.jets 0 Fin.elim0 w hw (T u) (T v)).2.1 rfl
    have eq : (∫ p, f (T (T u)) v p ∂columnMeasure' S n) = ∫ p, f (T u) (T v) p ∂columnMeasure' S n := by
      apply integral_congr_ae
      filter_upwards [twoHoleColumnMult_ae g (Q.evaluation (T u)), twoHoleColumnMult_ae g (Q.evaluation v)]
        with p hx hy
      dsimp only [f]
      rw [act (T u), act v, hx, hy, map_mul, Complex.conj_ofReal]
      ring
    change _ = ∫ p, f (T (T u)) v p ∂columnMeasure' S n at left
    change _ = ∫ p, f (T u) (T v) p ∂columnMeasure' S n at right
    rw [← left, ← right] at eq
    linear_combination eq
  linear_combination comm z hz - comm z' hz'

/-- The unshifted test cutoff `r` can move to the shifted column cutoff `s`
when both agree on the support of the masked test. The translation multiplier
`e` stays on the second slot. -/
theorem JointPotentialMatrix.reference_pair_difference_shiftedMask
    (D : JointPotentialMatrix Q b) {z z' : Phys × Phys} (hz : ‖z‖ ≤ b) (hz' : ‖z'‖ ≤ b)
    {g : Rep n} (T : Q.Carrier →L[ℂ] Q.Carrier)
    (act : ∀ u, Q.evaluation (T u) = twoHoleColumnMult S g (Q.evaluation u))
    (r s e : ℝ) (cut : r * r = r * s) (u v : Q.Carrier) :
    referenceChartPair Q ((r : ℂ) • ((r : ℂ) • T (T u))) ((e : ℂ) • v) z -
      referenceChartPair Q ((r : ℂ) • ((r : ℂ) • T (T u))) ((e : ℂ) • v) z' =
    referenceChartPair Q ((r : ℂ) • T u) ((e : ℂ) • ((s : ℂ) • T v)) z -
      referenceChartPair Q ((r : ℂ) • T u) ((e : ℂ) • ((s : ℂ) • T v)) z' := by
  have eq := D.reference_pair_difference_mask_move hz hz' T act u v
  have c : (r : ℂ) * (r : ℂ) = (r : ℂ) * (s : ℂ) := by
    exact_mod_cast cut
  simp only [smul_smul, ← Complex.ofReal_mul, referenceChartPair_smul_real]
  calc
    _ = ((r : ℂ) * (r : ℂ) * (e : ℂ)) *
        (referenceChartPair Q (T (T u)) v z - referenceChartPair Q (T (T u)) v z') := by
      push_cast
      ring
    _ = ((r : ℂ) * (r : ℂ) * (e : ℂ)) *
        (referenceChartPair Q (T u) (T v) z - referenceChartPair Q (T u) (T v) z') :=
      congrArg (fun q : ℂ => _ * q) eq
    _ = _ := by
      rw [c]
      push_cast
      ring

end ThermalCrystals.Ground.GroundCell
