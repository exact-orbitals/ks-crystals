module

public import ThermalCrystals.Ground.TwoHoleJetNorm
public import ThermalCrystals.Ground.TwoColumn
public import ThermalCrystals.Ground.TwoHoleMask
public import ThermalCrystals.Ground.TwoHoleHeldForm
public import ThermalCrystals.Ground.TwoHoleColumnIMS
public import ThermalCrystals.Ground.TwoHoleCountMajorant
public import ThermalCrystals.Ground.TwoHoleCountMoments
public import ThermalCrystals.Ground.TwoHoleFieldMark
public import ThermalCrystals.GibbsFarFieldWeightedMoment
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import ThermalCrystals.Ground.AngularFormPair
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import ThermalCrystals.Ground.ConormalWeak
public import ThermalCrystals.Ground.TwoHoleProductEquation
public import ThermalCrystals.Ground.TwoHolePotentialIncrement
public import ThermalCrystals.Ground.TwoHoleFormDerivatives
public import ThermalCrystals.Ground.NormingExteriorForm
public import ThermalCrystals.Ground.NormingPatchAmplitude
public import ThermalCrystals.Ground.ChartCentre
public import ThermalCrystals.Ground.TransportChart
public import ThermalCrystals.Ground.SobolevTraceMixedTrace
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-!
# Two-hole lifted column objects

Definitions for the two-hole lift on `GroundCell M l hl` (`S := Lambda.supercell l hl`,
`N := M.q * l^3`, `2 <= N`):

The first centre is `c : Phys` with charge `Z = centreCharge M c >= 0`. The second centre is a
nucleus `R = crystalNucleus M p_R != c` with charge `zeta = (M.charge p_R.1 : R) > 0`. Every
physical mask radius `delta` is scaled by `1 / (l : R)` on `Cell`.

* `twoHoleGaugedColumn`: `h(x, y) = exp(zeta * ||y||) F(c + x, R + y)`;
* `twoHoleHarmonicCoeff`: `a_d^a(r, y) = r^{-d} [F]_d^a(r, y)`;
* `twoHoleLiftedMode`: `U_d^a(X, y) = exp(kappa_d * ||X|| + zeta * ||y||) a_d^a(||X||, y)`;
* `twoHoleLiftedSource`: `g_d^a(X, y) = -exp(kappa_d * ||X||) ||X||^{-d} [B h]_d^a(||X||, y)`;
* `twoHoleSecondTrace`: `V_d^a(y) = exp(-zeta * ||y||) U_d^a(0, y)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal ComplexConjugate InnerProductSpace Topology

namespace ThermalCrystals.Ground

open Interacting Transport

/-- Lifted first-centre Coulomb gauge rate `kappa_d = Z / (d + 1)`. -/
def twoHoleKappa (Z : ℝ) (d : ℕ) : ℝ :=
  Z / ((d : ℝ) + 1)

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

/-- Smooth two-hole spectator mask at hole scale `delta`, scaled by `1 / (l : R)`
to reduced coordinates on `Cell`. -/
def twoHoleSmoothMask (_E : GroundCell M l hl) (c R : Phys) (δ : ℝ) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  let S := Λ.supercell l hl
  Ground.twoHoleSmoothMask S (M.q * l ^ 3 - 2) (reducePosition S c) (reducePosition S R) (δ / (l : ℝ))

/-- Depth-indexed smooth two-hole mask `J_rung i` at physical radius `(8 * delta) / 2^i`:
`i = 0` is `J_0` (`8 * delta`), `i = 2` is `J_1` (`2 * delta`),
`i = 3` is `delta`, and increasing `i` halves the hole width. -/
def twoHoleDepthSmoothMask (E : GroundCell M l hl) (c R : Phys) (δ : ℝ) (i : ℕ) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  E.twoHoleSmoothMask c R ((8 * δ) / (2 : ℝ) ^ i)

/-- Smooth periodic count majorant `S >= 1` on `TwoColumnIndex (N - 2)`. -/
def twoHoleCountSymbol (_E : GroundCell M l hl) (c R : Phys)
    (idx : TwoColumnIndex (M.q * l ^ 3 - 2)) : ℝ :=
  let S := Λ.supercell l hl
  twoHoleCountMajorant l (reducePosition S c) (reducePosition S R) (fun i => (idx.2.2.2 i).1)

/-- Integrated regular-field amplitude `M >= 1` over both restored observation balls
`closedBall c r_obs` and `closedBall R r_obs`. -/
def twoHoleFieldSymbol (η : NeutralSmear) (c R : Phys) (Z ζ r_obs : ℝ)
    (idx : TwoColumnIndex (M.q * l ^ 3 - 2)) : ℝ :=
  let S := Λ.supercell l hl
  let I := twoHoleRestoredIonic M l hl E.cell.green η c Z
  let J := twoHoleRestoredIonic M l hl E.cell.green η R ζ
  SpectatorSymbol.patchAmplitude S E.cell.green η I J
    (closedBall c r_obs) (closedBall R r_obs) (fun i => (idx.2.2.2 i).1)

/-- Ungauged two-tag chart column `F(x, y) = E.twoColumn hN (c + x, R + y)` in physical
displacement coordinates `(x, y) in Phys x Phys`. -/
def twoHoleChartColumn (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (z : Phys × Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  let S := Λ.supercell l hl
  E.twoColumn hN (reducePosition S c + reducePosition S z.1, reducePosition S R + reducePosition S z.2)

/-- **`twoHoleGaugedColumn`:** secondary-cusp gauged two-tag column
`h(x, y) = exp(zeta * ||y||) • F(c + x, R + y)`. -/
def twoHoleGaugedColumn (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (ζ : ℝ) (z : Phys × Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  Real.exp (ζ * ‖z.2‖) • E.twoHoleChartColumn hN c R z

/-- Angular tail `(E_k F)(x, y) = F(x, y) - sum_{d < k} (P_d F(·, y))(x)` of the ungauged
two-hole column in the first tag `x`. -/
def twoHoleAngularTail (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (k : ℕ) (z : Phys × Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  E.twoHoleChartColumn hN c R z -
    ∑ d ∈ Finset.range k,
      partialWave d (fun x => E.twoHoleChartColumn hN c R (x, z.2)) z.1

/-- **`twoHoleHarmonicCoeff`:** rescaled spherical-harmonic coefficient
`a_d^a(r, y) = r^{-d} [F]_d^a(r, y)` for `Y_{d, a} = sphHarm d a`. -/
def twoHoleHarmonicCoeff (hN : 2 ≤ M.q * l ^ 3) (c R : Phys)
    (d : ℕ) (a : Fin (2 * d + 1)) (r : ℝ) (y : Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  (r⁻¹ ^ d) • angCoeff ⟨d, a⟩ (fun x => E.twoHoleChartColumn hN c R (x, y)) r

/-- **`twoHoleLiftedMode`:** double-cusp gauged lifted partial wave on
`MixedSobolev.PartialWaveSpace d x Phys`,
`U_d^a(X, y) = exp(kappa_d * ||X|| + zeta * ||y||) • a_d^a(||X||, y)`. -/
def twoHoleLiftedMode (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ : ℝ)
    (d : ℕ) (a : Fin (2 * d + 1)) (z : MixedSobolev.PartialWaveSpace d × Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) •
    E.twoHoleHarmonicCoeff hN c R d a ‖z.1‖ z.2

/-- First-tag potential increment `B(x, y; q) = A(x, y) - A(0, y)` on `SectorConfig (N - 2)`. -/
def twoHoleFirstTagIncrement (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c R : Phys) (x y : Phys) (q : SectorConfig (M.q * l ^ 3 - 2)) : ℝ :=
  let S := Λ.supercell l hl
  have hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := by omega
  E.twoHolePotentialIncrement hN' g (reducePosition S c) (reducePosition S R) (x, y) q -
    E.twoHolePotentialIncrement hN' g (reducePosition S c) (reducePosition S R) (0, y) q

/-- Bounded exterior multiplication operator `B(x, y)` on `ColumnSpace' S (N - 2)`, cut off to
the two-hole exterior at hole scale `delta_ext` (reduced scale `delta_ext / (l : R)`). -/
def twoHoleBMultiplier (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c R : Phys) (δ_ext : ℝ) (x y : Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  let S := Λ.supercell l hl
  let supp := twoHoleSupport (reducePosition S c) (reducePosition S R) (δ_ext / (l : ℝ)) (M.q * l ^ 3 - 2)
  spectatorMul' S (M.q * l ^ 3 - 2)
    (supp.indicator fun idx => E.twoHoleFirstTagIncrement hN g c R x y idx.2.2.2)

/-- **`twoHoleLiftedSource`:** lifted mode forcing
`g_d^a(X, y) = -exp(kappa_d * ||X||) ||X||^{-d} [B h]_d^a(||X||, y)` on
`MixedSobolev.PartialWaveSpace d x Phys`. -/
def twoHoleLiftedSource (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c R : Phys) (Z ζ δ_ext : ℝ) (d : ℕ) (a : Fin (2 * d + 1))
    (z : MixedSobolev.PartialWaveSpace d × Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  -(Real.exp (twoHoleKappa Z d * ‖z.1‖) * (‖z.1‖⁻¹ ^ d)) •
    angCoeff ⟨d, a⟩
      (fun x => E.twoHoleBMultiplier hN g c R δ_ext x z.2 (E.twoHoleGaugedColumn hN c R ζ (x, z.2)))
      ‖z.1‖

/-- **`twoHoleSecondTrace`:** ungauged `X = 0` trace
`V_d^a(y) = exp(-zeta * ||y||) U_d^a(0, y)` on `ColumnSpace' S (N - 2)`, evaluated via the
shrinking product-ball averages at `((0 : PartialWaveSpace d), y)` behind the outer physical
smooth mask at scale `delta_mask` (reduced scale `delta_mask / (l : R)`), so that `J_1 V_d^a`
(`2 * delta_mask`) and `J_0 V_d^a` (`8 * delta_mask`) share one common ambient trace vector. -/
def twoHoleSecondTrace (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ δ_mask : ℝ)
    (d : ℕ) (a : Fin (2 * d + 1)) (y : Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  Real.exp (-ζ * ‖y‖) •
    limUnder (𝓝[>] (0 : ℝ)) fun ρ =>
      ⨍ z in Metric.ball ((0 : MixedSobolev.PartialWaveSpace d), y) ρ,
        E.twoHoleSmoothMask c R δ_mask (E.twoHoleLiftedMode hN c R Z ζ d a z)
        ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys))

end GroundCell

end ThermalCrystals.Ground
