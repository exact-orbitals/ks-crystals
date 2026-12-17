import ThermalCrystals.Ground.TwoHoleMask
import ThermalCrystals.Ground.TwoHoleLeafStatements

/-! # Theorem M: the bare kinetic and form bases behind the M2 mask -/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

/-- The inverse physical two-tag gauge used in the raw receiver row. -/
def twoHoleTheoremM_inverseGauge {d : ℕ} (κ ζ : ℝ) (z : PartialWaveSpace d × Phys) : ℝ :=
  Real.exp (-κ * ‖z.1‖) * Real.exp (-ζ * ‖z.2‖)

private theorem gauge_product {d : ℕ} (κ ζ : ℝ) (z : PartialWaveSpace d × Phys) :
    twoHoleTheoremM_inverseGauge κ ζ z * Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) = 1 := by
  rw [twoHoleTheoremM_inverseGauge, ← Real.exp_add, ← Real.exp_add]
  rw [show -κ * ‖z.1‖ + -ζ * ‖z.2‖ + (κ * ‖z.1‖ + ζ * ‖z.2‖) = 0 by ring, Real.exp_zero]

/-- Move the forward physical gauge outside the fixed spectator mask.
This is the normalization of the literal M2 lifted-mode base, whose
exponential is initially inside the mask. -/
theorem twoHoleTheoremM_commute_forward_gauge {d n : ℕ}
    (S : Lattice) (X Y : Cell) (δ κ ζ : ℝ)
    (O : Set (PartialWaveSpace d × Phys)) (a U : PartialWaveSpace d × Phys → ColumnSpace' S n)
    (base : U =ᵐ[volume.restrict O] fun z =>
      twoHoleSmoothMask S n X Y δ (Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) • a z)) :
    U =ᵐ[volume.restrict O] fun z =>
      (Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) • twoHoleSmoothMask S n X Y δ (a z) := by
  refine base.trans (ae_of_all _ fun z => ?_)
  let t := Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖)
  let J := twoHoleSmoothMask S n X Y δ
  change J (t • a z) = (t : ℂ) • J (a z)
  exact (congrArg J (Complex.coe_smul t (a z)).symm).trans (J.map_smul _ _)

/-- The fixed-mask test reads the literal bare harmonic coefficient from
the kinetic base of M2. Only the chart equality of the base field is
used, and the mask is the actual two-hole spectator multiplication. -/
theorem twoHoleTheoremM_kinetic_base_readout {d n : ℕ} (S : Lattice) (X Y : Cell) (δ : ℝ)
    (κ ζ : ℝ) (Θ : ColumnSpace' S n)
    (fixed : twoHoleSmoothMask S n X Y δ Θ = Θ)
    (O : Set (PartialWaveSpace d × Phys)) (a U : PartialWaveSpace d × Phys → ColumnSpace' S n)
    (base : U =ᵐ[volume.restrict O] fun z =>
      (Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) • twoHoleSmoothMask S n X Y δ (a z)) :
    (fun z => inner ℂ Θ (a z)) =ᵐ[volume.restrict O] fun z =>
      twoHoleTheoremM_inverseGauge κ ζ z • (innerSL ℂ Θ) (U z) := by
  let J := twoHoleSmoothMask S n X Y δ
  have hJ : J.adjoint = J := (isSelfAdjoint_twoHoleSmoothMask S n X Y δ).adjoint_eq
  have hf (v : ColumnSpace' S n) : inner ℂ Θ (J v) = inner ℂ Θ v := by
    rw [← hJ, J.adjoint_inner_right, fixed]
  filter_upwards [base] with z hz
  change inner ℂ Θ (a z) = twoHoleTheoremM_inverseGauge κ ζ z • inner ℂ Θ (U z)
  let t := Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖)
  have et : inner ℂ Θ ((t : ℂ) • J (a z)) = t • inner ℂ Θ (J (a z)) :=
    inner_smul_real_right (𝕜 := ℂ) Θ (J (a z)) t
  have hz' : U z = (t : ℂ) • J (a z) := hz
  rw [hz', et, smul_smul, show twoHoleTheoremM_inverseGauge κ ζ z * t = 1 from gauge_product κ ζ z,
    one_smul, hf]

/-- The same chart readout for the form-domain value. No auxiliary bare
form jet is chosen: the original masked coefficient is obtained by
applying the inverse gauge to the evaluation of the M2 form base. -/
theorem twoHoleTheoremM_form_base_readout {d n : ℕ} {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (S : Lattice) (X Y : Cell) (δ κ ζ : ℝ)
    (e : Q →L[ℂ] ColumnSpace' S n) (O : Set (PartialWaveSpace d × Phys))
    (a U : PartialWaveSpace d × Phys → ColumnSpace' S n)
    (V : PartialWaveSpace d × Phys → Q)
    (base : U =ᵐ[volume.restrict O] fun z =>
      (Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) • twoHoleSmoothMask S n X Y δ (a z))
    (compat : (fun z => e (V z)) =ᵐ[volume.restrict O] U) :
    (fun z => twoHoleSmoothMask S n X Y δ (a z)) =ᵐ[volume.restrict O]
      (fun z => (twoHoleTheoremM_inverseGauge κ ζ z : ℂ) • e (V z)) := by
  filter_upwards [base, compat] with z hz he
  rw [he, hz, smul_smul, ← Complex.ofReal_mul, gauge_product, Complex.ofReal_one, one_smul]

/-- The G2 source readout with the sign of the bare B term preserved.
The input is the already tested physical source law: the masked gauged
source paired with the fixed test equals minus the forward gauge times
the bare B term. It need only hold a.e. on the same chart as the G2 base. -/
theorem twoHoleTheoremM_source_base_readout {d n : ℕ}
    (S : Lattice) (X Y : Cell) (δ κ ζ : ℝ) (Θ : ColumnSpace' S n)
    (O : Set (PartialWaveSpace d × Phys)) (src G : PartialWaveSpace d × Phys → ColumnSpace' S n)
    (raw : PartialWaveSpace d × Phys → ℂ)
    (base : G =ᵐ[volume.restrict O] fun z => twoHoleSmoothMask S n X Y δ (src z))
    (paired : (fun z => inner ℂ Θ (twoHoleSmoothMask S n X Y δ (src z))) =ᵐ[volume.restrict O]
      (fun z => -(Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) * raw z)) :
    (fun z => -raw z) =ᵐ[volume.restrict O] fun z =>
      twoHoleTheoremM_inverseGauge κ ζ z • (innerSL ℂ Θ) (G z) := by
  filter_upwards [base, paired] with z hz ht
  let s := twoHoleTheoremM_inverseGauge κ ζ z
  let t := Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖)
  have ht' : inner ℂ Θ (twoHoleSmoothMask S n X Y δ (src z)) = -(t : ℂ) * raw z := ht
  have e : (s : ℂ) * (t : ℂ) = 1 := by
    exact_mod_cast gauge_product κ ζ z
  change -raw z = s • inner ℂ Θ (G z)
  rw [hz, ht', Complex.real_smul]
  linear_combination (raw z) * e

end ThermalCrystals.Ground
