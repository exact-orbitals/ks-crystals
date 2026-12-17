import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGaugedProduct
import ThermalCrystals.Ground.TwoHoleLogShellTrace

/-! # One integration by parts for each of the two cusp adjoints -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground.TopZero
open LiftRegularity

open private fderiv_tensor from ThermalCrystals.Ground.TwoHoleTheoremMTensorTest
open private axis_sum from ThermalCrystals.Ground.TwoHoleTheoremMCuspReduction
open private mixedWeakY_swap from ThermalCrystals.Ground.TwoHoleLogShellTrace

variable {n m d : ℕ}

local notation "testPart" => twoHoleTheoremM_part

/-- The scalar product test with the differentiated variable first. -/
def pair (a : Space n → ℝ) (b : Space m → ℝ) (u : Space n × Space m → ℂ) : ℂ :=
  ∫ z, (a z.1 * b z.2) • u z

theorem pair_swap (a : Space n → ℝ) (b : Space m → ℝ) (u : Space n × Space m → ℂ) :
    pair b a (fun z => u z.swap) = pair a b u := by
  let μ := (volume : Measure (Space n))
  let ν := (volume : Measure (Space m))
  unfold pair
  refine Eq.trans ?_ (integral_prod_swap (μ := μ) (ν := ν)
    (fun z => (a z.1 * b z.2) • u z))
  apply integral_congr_ae
  filter_upwards with z
  change (b z.1 * a z.2) • u z.swap = (a z.2 * b z.1) • u z.swap
  rw [mul_comm]

theorem pair_integrable {a : Space n → ℝ} {b : Space m → ℝ}
    (ha : Continuous a) (ca : HasCompactSupport a)
    (hb : Continuous b) (cb : HasCompactSupport b)
    {u : Space n × Space m → ℂ} (hu : MemLp u 2 volume) :
    Integrable (fun z => (a z.1 * b z.2) • u z) :=
  (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (show Continuous (twoHoleTheoremMTensor a b) from
      (ha.comp continuous_fst).mul (hb.comp continuous_snd))
    (twoHoleTheoremMTensor_compact ca cb)

private theorem pair_part {a : Space n → ℝ} {b : Space m → ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b)
    {u : Space n × Space m → ℂ} {du : Fin n → Space n × Space m → ℂ}
    (hw : HasMixedWeakGradientX u du) (i : Fin n) :
    pair (testPart i a) b u = -pair a b (du i) := by
  have h := hw (twoHoleTheoremMTensor a b) (twoHoleTheoremMTensor_smooth ha hb)
    (twoHoleTheoremMTensor_compact ca cb) (EuclideanSpace.single i 1)
  simp only [fderiv_tensor (ha.differentiable (by simp)) (hb.differentiable (by simp)),
    map_zero, mul_zero, add_zero, axis_sum] at h
  unfold pair
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg (fun c : ℝ => c • u z) (mul_comm _ _)

/-- Physical sign convention on the left of the weak equation. The
first term uses one gradient of each argument. No derivative of the
radial coefficient occurs in the remaining integrals. -/
def kinetic (κ : ℝ) (a : Space n → ℝ) (b : Space m → ℝ)
    (u : Space n × Space m → ℂ) (du : Fin n → Space n × Space m → ℂ) : ℂ :=
  (1 / 2 : ℝ) • (∑ i, pair (testPart i a) b (du i)) +
    (∑ i, pair a b (fun z => liftDriftComponent κ i z.1 • du i z)) -
    (κ ^ 2 / 2) • pair a b u

private theorem adjoint_divergence {κ Z : ℝ} {a : PartialWaveSpace d → ℝ}
    (ha : ContDiff ℝ ∞ a) (M : TwoHoleTheoremMGaugeModel d κ Z a)
    (x : PartialWaveSpace d) :
    M.topZeroAdjoint x =
      -(1 / 2 : ℝ) * (∑ i, testPart i (testPart i a) x) -
      (∑ i, testPart i (M.drift i * a) x) - κ ^ 2 / 2 * a x := by
  have prod (i) := twoHoleTheoremM_part_mul i (M.smooth_drift i) ha x
  simp only [TwoHoleTheoremMGaugeModel.topZeroAdjoint, twoHoleTheoremM_delta,
    prod, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The drift divergence is absorbed into a first derivative of the
product test before applying the weak equation. Only the bottom H¹ row
is needed. Both uses of the compact test keep the other factor fixed. -/
theorem adjoint_pair {κ Z : ℝ} {a : PartialWaveSpace d → ℝ} {b : Space m → ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b)
    (M : TwoHoleTheoremMGaugeModel d κ Z a)
    {u : PartialWaveSpace d × Space m → ℂ}
    {du : Fin (2 * d + 3) → PartialWaveSpace d × Space m → ℂ}
    (hu : MemLp u 2 volume) (hw : HasMixedWeakGradientX u du) :
    pair M.topZeroAdjoint b u = kinetic κ a b u du := by
  let L := fun (i : Fin (2 * d + 3)) (z : PartialWaveSpace d × Space m) =>
    (testPart i (testPart i a) z.1 * b z.2) • u z
  let D := fun (i : Fin (2 * d + 3)) (z : PartialWaveSpace d × Space m) =>
    (testPart i (M.drift i * a) z.1 * b z.2) • u z
  let T := fun z : PartialWaveSpace d × Space m => (a z.1 * b z.2) • u z
  have il (i : Fin (2 * d + 3)) : Integrable (L i) := pair_integrable
    (twoHoleTheoremM_part_smooth i (twoHoleTheoremM_part_smooth i ha)).continuous
    ((ca.fderiv_apply ℝ _).fderiv_apply ℝ _) hb.continuous cb hu
  have idr (i : Fin (2 * d + 3)) : Integrable (D i) := pair_integrable
    (twoHoleTheoremM_part_smooth i ((M.smooth_drift i).mul ha)).continuous
    ((show HasCompactSupport (M.drift i * a) from ca.mul_left).fderiv_apply ℝ _)
    hb.continuous cb hu
  have it : Integrable T := pair_integrable ha.continuous ca hb.continuous cb hu
  have el (i) : (∫ z, L i z) = -pair (testPart i a) b (du i) :=
    pair_part (twoHoleTheoremM_part_smooth i ha) (ca.fderiv_apply ℝ _) hb cb hw i
  have ed (i) : (∫ z, D i z) =
      -pair a b (fun z => liftDriftComponent κ i z.1 • du i z) := by
    refine (pair_part ((M.smooth_drift i).mul ha) ca.mul_left hb cb hw i).trans ?_
    apply congrArg Neg.neg
    unfold pair
    apply integral_congr_ae
    filter_upwards with z
    by_cases hx : z.1 ∈ tsupport a
    · have he : M.drift i z.1 = liftDriftComponent κ i z.1 := M.drift_read hx i
      change (M.drift i z.1 * a z.1 * b z.2) • du i z =
        (a z.1 * b z.2) • liftDriftComponent κ i z.1 • du i z
      rw [he, smul_smul]
      exact congrArg (fun r : ℝ => r • du i z) (by ring)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have expand : pair M.topZeroAdjoint b u =
      ∫ z, (-(1 / 2 : ℝ)) • (∑ i, L i z) - (∑ i, D i z) - (κ ^ 2 / 2) • T z := by
    unfold pair
    apply integral_congr_ae
    filter_upwards with z
    simp only [adjoint_divergence ha M, sub_mul, mul_assoc, Finset.sum_mul,
      sub_smul, Finset.sum_smul, ← smul_smul (-(1 / 2 : ℝ)), ← smul_smul (κ ^ 2 / 2), L, D, T]
  have iL : Integrable (fun z => (-(1 / 2 : ℝ)) • (∑ i, L i z)) :=
    (integrable_finsetSum Finset.univ (fun i _ => il i)).smul (-(1 / 2 : ℝ))
  have iD := integrable_finsetSum Finset.univ (fun i _ => idr i)
  have iT : Integrable (fun z => (κ ^ 2 / 2) • T z) := it.smul (κ ^ 2 / 2)
  have split := integral_sub (iL.sub iD) iT
  simp only [Pi.sub_apply] at split
  rw [expand, split, integral_sub iL iD, integral_smul, integral_smul,
    integral_finsetSum _ (fun i _ => il i), integral_finsetSum _ (fun i _ => idr i)]
  simp only [el, ed, Finset.sum_neg_distrib, neg_smul, smul_neg, neg_neg, sub_neg_eq_add]
    <;> rfl

/-- Bottom energy tested on a product. The receiver contribution is
written with receiver first, so that both variables use exactly the
same kinetic pairing. -/
def energy (κ ζ : ℝ) (a : Space n → ℝ) (b : Phys → ℝ)
    (u : Space n × Phys → ℂ) (dx : Fin n → Space n × Phys → ℂ)
    (dy : Fin 3 → Space n × Phys → ℂ) (q : Space n × Phys → ℂ) : ℂ :=
  kinetic κ a b u dx +
    kinetic ζ b a (fun z => u z.swap) (fun j z => dy j z.swap) + pair a b q

theorem swap_mem {u : Space n × Space m → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun z : Space m × Space n => u z.swap) 2 volume := by
  have hs : MeasurePreserving Prod.swap
      ((volume : Measure (Space m)).prod (volume : Measure (Space n)))
      ((volume : Measure (Space n)).prod (volume : Measure (Space m))) :=
    Measure.measurePreserving_swap
  exact hu.comp_measurePreserving hs

/-- On a compact tensor away from the two axes, the adjoint X and
receiver actions become first-order pairings on the same weak field.
The scalar form and source remain untouched. -/
theorem energy_of_adjoint_pair {κ Z ζ : ℝ} {a : PartialWaveSpace d → ℝ} {b : Phys → ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b)
    (X : TwoHoleTheoremMGaugeModel d κ Z a) (Y : TwoHoleTheoremMGaugeModel 0 ζ ζ b)
    {u : PartialWaveSpace d × Phys → ℂ}
    {dx : Fin (2 * d + 3) → PartialWaveSpace d × Phys → ℂ}
    {dy : Fin 3 → PartialWaveSpace d × Phys → ℂ}
    (hu : MemLp u 2 volume) (hx : HasMixedWeakGradientX u dx)
    (hy : HasMixedWeakGradientY u dy)
    (q g : PartialWaveSpace d × Phys → ℂ)
    (eq : pair a b g = pair X.topZeroAdjoint b u + pair a Y.topZeroAdjoint u + pair a b q) :
    energy κ ζ a b u dx dy q = pair a b g := by
  have ey := adjoint_pair hb cb ha ca Y (swap_mem hu) (mixedWeakY_swap hy)
  have ey' := (pair_swap a Y.topZeroAdjoint u).symm.trans ey
  unfold energy
  exact (eq.trans (congrArg₂ (fun x y : ℂ => x + y + pair a b q)
    (adjoint_pair ha ca hb cb X hu hx) ey')).symm

end ThermalCrystals.Ground.TopZero
