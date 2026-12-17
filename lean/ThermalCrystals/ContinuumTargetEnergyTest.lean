import ThermalCrystals.Uniqueness.ZoneDensity

/-! Bounded cell tests of signed spectral diagonals and the orbital
quadratic inequality. The energy labels need only exist on a single fibre. -/

open MeasureTheory Filter Set
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open Uniqueness

/-- Signed cell-test formula for any absolutely summable spectral weights. -/
theorem spectral_test_hasSum {L : Lattice} {v : Cell → ℝ} {k} (E : Eigenbasis L v k)
    {a : ℕ → ℝ} (ha : Summable fun i => |a i|) (u : C(Cell,ℝ)) :
    HasSum (fun i => a i * ∫ x, u x*‖E.φ i x‖^2 ∂μcell)
      (∫ x, u x * (∑' i, a i*‖E.φ i x‖^2) ∂μcell) := by
  let r (i : ℕ) := fun x => ‖E.φ i x‖^2
  have hr (i) : Integrable (r i) μcell := (E.memL2 i).integrable_norm_pow (by decide : 2 ≠ 0)
  have hi (i) : Integrable (fun x => u x*r i x) μcell := (hr i).bdd_mul
    u.continuous.aestronglyMeasurable (Eventually.of_forall u.norm_coe_le_norm)
  let f (i : ℕ) := fun x => a i*(u x*r i x)
  have hb (i) : (∫ x, ‖f i x‖ ∂μcell) ≤ ‖u‖ * |a i| := by
    have h' := integral_mono ((hi i).const_mul (a i)).norm ((hr i).const_mul (|a i| * ‖u‖)) (fun x => by
      change ‖a i*(u x*r i x)‖ ≤ |a i| * ‖u‖*r i x
      rw [norm_mul,norm_mul,Real.norm_eq_abs (a i),Real.norm_of_nonneg (sq_nonneg _)];
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (u.norm_coe_le_norm x) (sq_nonneg _)) (abs_nonneg (a i)))
    simpa only [f,r,integral_const_mul,eigenbasis_integral_norm_sq,mul_one,mul_comm ‖u‖] using h'
  have h := hasSum_integral_of_summable_integral_norm (fun i => (hi i).const_mul (a i))
    (Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg (f i x)) hb (ha.mul_left ‖u‖))
  simp only [integral_const_mul] at h
  convert h using 1
  congr 1
  funext x
  rw [← tsum_mul_left]
  exact tsum_congr fun i => by dsimp [r]; ring

private theorem integral_test_square {r : Cell → ℝ} (ir : Integrable r μcell) (hr : ∀ x, 0 ≤ r x)
    (hn : (∫ x, r x ∂μcell) = 1) (y : ℝ) (u : C(Cell,ℝ)) :
    (2*y) * (∫ x, u x*r x ∂μcell) ≤ (∫ x, (u x)^2*r x ∂μcell) + y^2 := by
  let V := fun x => u x*r x
  let W := fun x => (u x)^2*r x
  have hu : Integrable V μcell := ir.bdd_mul u.continuous.aestronglyMeasurable
    (Eventually.of_forall u.norm_coe_le_norm)
  have hu₂ : Integrable W μcell := ir.bdd_mul (u.continuous.pow 2).aestronglyMeasurable
    (c:=‖u‖^2) (.of_forall fun x => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (u.norm_coe_le_norm x) 2)
  have hp (x) : (2*y)*V x ≤ W x + y^2*r x := by
    have hy : 2*y*u x ≤ (u x)^2 + y^2 := by nlinarith only [sq_nonneg (u x - y)]
    simpa only [V,W,mul_assoc,add_mul] using mul_le_mul_of_nonneg_right hy (hr x)
  have h := integral_mono (hu.const_mul (2*y)) (hu₂.add (ir.const_mul (y^2))) hp
  have left : (∫ x, (2*y)*V x ∂μcell) = (2*y)*(∫ x, V x ∂μcell) := integral_const_mul _ _
  have right : (∫ x, W x + y^2*r x ∂μcell) = (∫ x, W x ∂μcell) + y^2 := calc
    _ = (∫ x, W x ∂μcell) + ∫ x, y^2*r x ∂μcell := integral_add hu₂ (ir.const_mul (y^2))
    _ = _ := congrArg (fun t => (∫ x, W x ∂μcell) + t) <|
      (integral_const_mul (y^2) r).trans ((congrArg (y^2 * ·) hn).trans (mul_one _))
  exact left.symm.le.trans (h.trans right.le)

/-- Testing against a continuous function controls the signed spatial energy
using the actual diagonal and the second scalar moment, without requiring a
jointly measurable spatial second-moment density. -/
theorem fibre_energy_test {L : Lattice} {v : Cell → ℝ} {k} (E : Eigenbasis L v k)
    {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (h0 : Summable w)
    (h1 : Summable fun i => |w i*E.ε i|) (h2 : Summable fun i => w i*(E.ε i)^2)
    (u : C(Cell,ℝ)) :
    2*(∫ x, u x*(∑' i, (w i*E.ε i)*‖E.φ i x‖^2) ∂μcell) ≤
      (∫ x, (u x)^2*(∑' i, w i*‖E.φ i x‖^2) ∂μcell) + ∑' i, w i*(E.ε i)^2 := by
  let u₂ : C(Cell,ℝ) := ⟨fun x => (u x)^2,u.continuous.pow 2⟩
  have a := (spectral_test_hasSum E h1 u).mul_left 2
  have b := (spectral_test_hasSum E h0.abs u₂).add h2.hasSum
  have term (i : ℕ) : 2*((w i * E.ε i) * (∫ x, u x*‖E.φ i x‖^2 ∂μcell)) ≤
      w i*(∫ x, u₂ x*‖E.φ i x‖^2 ∂μcell) + w i*(E.ε i)^2 := by
    have z : Integrable (fun x => ‖E.φ i x‖^2) μcell := (E.memL2 i).integrable_norm_pow (by decide : 2 ≠ 0)
    have h := integral_test_square z (fun x => sq_nonneg _) (eigenbasis_integral_norm_sq E i) (E.ε i) u
    let x := ∫ t, u t*‖E.φ i t‖^2 ∂μcell
    let y := ∫ t, (u t)^2*‖E.φ i t‖^2 ∂μcell
    change 2*(w i*E.ε i*x) ≤ w i*y + w i*(E.ε i)^2
    change (2*E.ε i)*x ≤ y + (E.ε i)^2 at h
    linarith only [mul_le_mul_of_nonneg_left h (hw i)]
  exact hasSum_le term a b

end ThermalCrystals.ContinuumTarget
