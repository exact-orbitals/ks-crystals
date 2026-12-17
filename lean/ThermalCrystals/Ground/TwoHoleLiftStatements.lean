import ThermalCrystals.Ground.TwoHoleLeafStatements
import ThermalCrystals.Ground.TwoColumn
import ThermalCrystals.Ground.TwoHoleMask
import ThermalCrystals.Ground.TwoHoleFrozenForm
import ThermalCrystals.Ground.TwoHoleColumnIMS
import ThermalCrystals.Ground.TwoHoleCountMajorant
import ThermalCrystals.Ground.TwoHoleCountMoments
import ThermalCrystals.Ground.TwoHoleFieldMoment
import ThermalCrystals.Ground.TwoHoleProductEquation
import ThermalCrystals.Ground.TwoHolePotentialIncrement
import ThermalCrystals.Ground.TwoHoleFormDerivatives
import ThermalCrystals.Ground.TwoHoleChartTaylor
import ThermalCrystals.Ground.NormingExteriorForm
import ThermalCrystals.Ground.NormingPatchAmplitude
import ThermalCrystals.Ground.ChartCentre
import ThermalCrystals.Ground.TransportChart
import ThermalCrystals.Ground.SobolevTraceMixedTrace
import ThermalCrystals.Ground.GenericConormalTraceSphere
import ThermalCrystals.Ground.GenericAngularTailLimits

/-!
# Two-hole lifted column objects and the `2B` and `2G` statements

Definitions and target statements for the two-hole lift on `GroundCell M l hl` (`S := Lambda.supercell l hl`,
`N := M.q * l^3`, `2 <= N`):

* Two-hole geometry (`TwoHoleCentreData M c p_R r_0 s_0`): first centre `c : Phys` with charge
  `Z = centreCharge M c >= 0` (`ChartSeparated M c (4 * r_0)`), distinct crystal nucleus
  `R = crystalNucleus M p_R != c` with charge `zeta = (M.charge p_R.1 : R) > 0`
  (`ChartSeparated M R (4 * s_0)`), and disjoint `4 r_0`, `4 s_0` closed balls.
* Concrete lifted two-hole objects (scaling every physical mask radius `delta` by `1 / (l : R)`
  on `Cell`):
  - `twoHoleGaugedColumn`: `h(x, y) = exp(zeta * ||y||) F(c + x, R + y)`;
  - `twoHoleHarmonicCoeff`: `a_d^a(r, y) = r^{-d} [F]_d^a(r, y)`;
  - `twoHoleLiftedMode`: `U_d^a(X, y) = exp(kappa_d * ||X|| + zeta * ||y||) a_d^a(||X||, y)`;
  - `twoHoleLiftedSource`: `g_d^a(X, y) = -exp(kappa_d * ||X||) ||X||^{-d} [B h]_d^a(||X||, y)`;
  - `twoHoleSecondTrace`: `V_d^a(y) = exp(-zeta * ||y||) U_d^a(0, y)`.
* Target propositions (uniform in `l >= L_0` and `E : GroundCell M l hl`, with no Step-1 or
  bad-sequence hypothesis):
  - `twoHole_conormal_tail_2B_statement` (`2B`: Proposition T corollaries `(T1)`, `(T2)`, `(T3)`);
  - `twoHole_lifted_sources_2G_statement` (`2G`: Propositions `(G1)` and `(G2)`).
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal ComplexConjugate InnerProductSpace Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-! ## 1. Two-hole chart geometry and weight classes -/

/-- Two-hole chart configuration: a fixed first centre `c : Phys` (nuclear or interstitial,
charge `Z = centreCharge M c >= 0`) and a distinct crystal nucleus `R = crystalNucleus M p_R`
(charge `zeta = (M.charge p_R.1 : R) > 0`) with nuclear-free `4 r_0` and `4 s_0` balls that are
mutually disjoint. -/
structure TwoHoleCentreData {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (p_R : (_ : M.Site) × (Fin 3 → ℤ)) (r₀ s₀ : ℝ) : Prop where
  r₀_pos : 0 < r₀
  s₀_pos : 0 < s₀
  ne_centre : crystalNucleus M p_R ≠ c
  sep_c : ChartSeparated M c (4 * r₀)
  sep_R : ChartSeparated M (crystalNucleus M p_R) (4 * s₀)
  disjoint_balls : Disjoint (closedBall c (4 * r₀)) (closedBall (crystalNucleus M p_R) (4 * s₀))

namespace TwoHoleCentreData

theorem secondCharge_pos {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    {p_R : (_ : M.Site) × (Fin 3 → ℤ)} {r₀ s₀ : ℝ}
    (_h : TwoHoleCentreData M c p_R r₀ s₀) : 0 < M.charge p_R.1 :=
  M.charge_pos p_R.1

end TwoHoleCentreData

/-- The closed first-level weight set `W_1 = (1, S^{1/2}, S, M)`. -/
inductive TwoHoleWeightW1
  | one
  | countHalf
  | countOne
  | field
  deriving DecidableEq

/-- Exponents `(p_field, q_count)` of `M^{p_field} S^{q_count}` for `w in W_1`. -/
def TwoHoleWeightW1.exponents : TwoHoleWeightW1 → ℝ × ℝ
  | .one => (0, 0)
  | .countHalf => (0, 1 / 2)
  | .countOne => (0, 1)
  | .field => (1, 0)

/-- Lifted first-centre Coulomb gauge rate `kappa_d = Z / (d + 1)`. -/
def twoHoleKappa (Z : ℝ) (d : ℕ) : ℝ :=
  Z / ((d : ℝ) + 1)

/-- Iterated `x`-conormal weak derivative chain on an open `x x y` product chart:
`u_word []` is the base field, and `u_word (V :: sigma)` is the `V`-conormal weak derivative
in `x` of `u_word sigma` on almost every `y`-slice. -/
def HasConormalWordChain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r_chart s_chart : ℝ)
    (u_word : List ColumnEngine.ConormalGenerator → Phys × Phys → H)
    (j₀ : ℕ) : Prop :=
  ∀ (σ : List ColumnEngine.ConormalGenerator) (V : ColumnEngine.ConormalGenerator),
    σ.length < j₀ →
    ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s_chart),
      V.WeakDerivativeOn (ball (0 : Phys) r_chart \ {0})
        (fun x => u_word σ (x, y))
        (fun x => u_word (V :: σ) (x, y))

/-! ## 2. Concrete two-hole lifted objects on `GroundCell M l hl` -/

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

/-- Smooth two-hole spectator mask at physical hole scale `delta`, scaled by `1 / (l : R)`
to reduced coordinates on `Cell`. -/
def twoHolePhysicalSmoothMask (_E : GroundCell M l hl) (c R : Phys) (δ : ℝ) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  let S := Λ.supercell l hl
  twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R) (δ / (l : ℝ))

/-- Depth-indexed smooth two-hole mask `J_rung i` at physical radius `(8 * delta) / 2^i`:
`i = 0` is `J_0` (`8 * delta`), `i = 2` is `J_1` (`2 * delta`),
`i = 3` is `delta`, and incrementing `i` pads to a wider exterior plateau. -/
def twoHoleDepthSmoothMask (E : GroundCell M l hl) (c R : Phys) (δ : ℝ) (i : ℕ) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  E.twoHolePhysicalSmoothMask c R ((8 * δ) / (2 : ℝ) ^ i)

/-- Smooth periodic count majorant `S >= 1` on `ColumnIndex' (N - 2)`. -/
def twoHoleCountSymbol (_E : GroundCell M l hl) (c R : Phys)
    (idx : ColumnIndex' (M.q * l ^ 3 - 2)) : ℝ :=
  let S := Λ.supercell l hl
  twoHoleCountMajorant l (cellPoint S c) (cellPoint S R) (fun i => (idx.2.2.2 i).1)

/-- Integrated regular-field amplitude `M >= 1` over both restored observation balls
`closedBall c r_obs` and `closedBall R r_obs`. -/
def twoHoleFieldSymbol (η : NeutralSmear) (c R : Phys) (Z ζ r_obs : ℝ)
    (idx : ColumnIndex' (M.q * l ^ 3 - 2)) : ℝ :=
  let S := Λ.supercell l hl
  let I := twoHoleRestoredIonic M l hl E.cell.green η c Z
  let J := twoHoleRestoredIonic M l hl E.cell.green η R ζ
  SpectatorSymbol.patchAmplitude S E.cell.green η I J
    (closedBall c r_obs) (closedBall R r_obs) (fun i => (idx.2.2.2 i).1)

/-- Multiplication operator `W = M^{p_exp} S^{q_exp}` on `ColumnSpace' S (N - 2)`. -/
def twoHoleWeightMul (η : NeutralSmear) (c R : Phys) (Z ζ r_obs p_exp q_exp : ℝ) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  spectatorMul' (Λ.supercell l hl) (M.q * l ^ 3 - 2) fun idx =>
    (E.twoHoleFieldSymbol η c R Z ζ r_obs idx) ^ p_exp *
      (E.twoHoleCountSymbol c R idx) ^ q_exp

/-- Multiplication operator `W in W_1 = (1, S^{1/2}, S, M)` on `ColumnSpace' S (N - 2)`. -/
def twoHoleWeightW1Mul (η : NeutralSmear) (c R : Phys) (Z ζ r_obs : ℝ)
    (w : TwoHoleWeightW1) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  E.twoHoleWeightMul η c R Z ζ r_obs w.exponents.1 w.exponents.2

/-- Sum weight `S + M` on `ColumnSpace' S (N - 2)` for the `(C5)` trace moment bound. -/
def twoHoleSumWeightMul (η : NeutralSmear) (c R : Phys) (Z ζ r_obs : ℝ) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  spectatorMul' (Λ.supercell l hl) (M.q * l ^ 3 - 2) fun idx =>
    E.twoHoleCountSymbol c R idx + E.twoHoleFieldSymbol η c R Z ζ r_obs idx

/-- Ungauged two-tag chart column `F(x, y) = E.twoColumn hN (c + x, R + y)` in physical
displacement coordinates `(x, y) in Phys x Phys`. -/
def twoHoleChartColumn (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (z : Phys × Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  let S := Λ.supercell l hl
  E.twoColumn hN (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2)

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

/-- Angular tail `(E_k h)(x, y) = exp(zeta * ||y||) • (E_k F)(x, y)` of `twoHoleGaugedColumn`. -/
def twoHoleGaugedAngularTail (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (ζ : ℝ) (k : ℕ)
    (z : Phys × Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  Real.exp (ζ * ‖z.2‖) • E.twoHoleAngularTail hN c R k z

/-- **`twoHoleHarmonicCoeff`:** rescaled spherical-harmonic coefficient
`a_d^a(r, y) = r^{-d} [F]_d^a(r, y)` for `Y_{d, a} = sphHarm d a`. -/
def twoHoleHarmonicCoeff (hN : 2 ≤ M.q * l ^ 3) (c R : Phys)
    (d : ℕ) (a : Fin (2 * d + 1)) (r : ℝ) (y : Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  (r⁻¹ ^ d) • angCoeff ⟨d, a⟩ (fun x => E.twoHoleChartColumn hN c R (x, y)) r

/-- **`twoHoleLiftedMode`:** double-cusp gauged lifted partial wave on `PartialWaveSpace d x Phys`,
`U_d^a(X, y) = exp(kappa_d * ||X|| + zeta * ||y||) • a_d^a(||X||, y)`. -/
def twoHoleLiftedMode (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ : ℝ)
    (d : ℕ) (a : Fin (2 * d + 1)) (z : PartialWaveSpace d × Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) •
    E.twoHoleHarmonicCoeff hN c R d a ‖z.1‖ z.2

/-- First-tag potential increment `B(x, y; q) = A(x, y) - A(0, y)` on `SectorConfig (N - 2)`. -/
def twoHoleFirstTagIncrement (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c R : Phys) (x y : Phys) (q : SectorConfig (M.q * l ^ 3 - 2)) : ℝ :=
  let S := Λ.supercell l hl
  have hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := by omega
  E.twoHolePotentialIncrement hN' g (cellPoint S c) (cellPoint S R) (x, y) q -
    E.twoHolePotentialIncrement hN' g (cellPoint S c) (cellPoint S R) (0, y) q

/-- Bounded exterior multiplication operator `B(x, y)` on `ColumnSpace' S (N - 2)`, cut off to
the two-hole exterior at physical hole scale `delta_ext` (reduced scale `delta_ext / (l : R)`). -/
def twoHoleBMultiplier (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c R : Phys) (δ_ext : ℝ) (x y : Phys) :
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  let S := Λ.supercell l hl
  let supp := twoHoleSupport (cellPoint S c) (cellPoint S R) (δ_ext / (l : ℝ)) (M.q * l ^ 3 - 2)
  spectatorMul' S (M.q * l ^ 3 - 2)
    (supp.indicator fun idx => E.twoHoleFirstTagIncrement hN g c R x y idx.2.2.2)

/-- **`twoHoleLiftedSource`:** lifted mode forcing
`g_d^a(X, y) = -exp(kappa_d * ||X||) ||X||^{-d} [B h]_d^a(||X||, y)` on
`PartialWaveSpace d x Phys`. -/
def twoHoleLiftedSource (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c R : Phys) (Z ζ δ_ext : ℝ) (d : ℕ) (a : Fin (2 * d + 1))
    (z : PartialWaveSpace d × Phys) :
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
      ⨍ z in Metric.ball ((0 : PartialWaveSpace d), y) ρ,
        E.twoHolePhysicalSmoothMask c R δ_mask (E.twoHoleLiftedMode hN c R Z ζ d a z)
        ∂(volume : Measure (PartialWaveSpace d × Phys))

end GroundCell

/-! ## 3. Target statements for `2B` and `2G` -/

/-- **`2B` (`twoHole_conormal_tail_2B_statement`): Two-hole weighted conormal angular tail.**
Uniformly in `l >= L_0` and `E : GroundCell M l hl` (with no Step-1 hypothesis), for depth-indexed
smooth masks `J_rung i` (`i <= 4`) and weights `W = M^p S^q` in `W` (`0 <= p <= 2`,
`0 <= q <= q_max`):
* `(T1) = (13_beta)`: weighted angular energy bound on `D_y^{wy} (J_rung i (W (E_k h)))`
  (`|wy| <= 2`, `k <= m_0 + 1`, `a_k = k + 1/2 - eps`) in `K`, `Q`, and `nabla_y`;
* `(T2) = (29)`: normalized shell conormal bounds `<= C * t^{k - eps}` in `K` (and `t^{-1}` times
  that in `Q`) for all conormal words `|sigma| <= j_0` and `|wy| <= 2`;
* `(T3) = (C3)`: high-degree sphere `L^2(S^2; H_y^2(K))` bound
  `<= C * r^{m_0 + 1 - eps}` for `0 < r <= r_chart / 2`. -/
def twoHole_conormal_tail_2B_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ),
    TwoHoleCentreData M c p_R r₀ s₀ →
    ∀ (m₀ j₀ : ℕ) (q_max ε : ℝ), 0 ≤ q_max → 0 < ε → ε < 1 / 2 →
      let R := crystalNucleus M p_R
      let Z := centreCharge M c
      let ζ : ℝ := M.charge p_R.1
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ r_chart : ℝ, 0 < r_chart ∧ r_chart ≤ r₀ ∧
        ∃ s_chart : ℝ, 0 < s_chart ∧ s_chart ≤ s₀ ∧
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ r_obs : ℝ, 0 < r_obs ∧
        ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
          ∃ C_shift : ℝ, 0 ≤ C_shift ∧
          ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
              (hN : 2 ≤ M.q * l ^ 3),
              let S := Λ.supercell l hl
              let K := ColumnSpace' S (M.q * l ^ 3 - 2)
              have hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := by omega
              ∃ (g : GreenLocalRepresentative S E.cell.green)
                (Q : E.NormingExteriorForm hN' g (cellPoint S c) (cellPoint S R)
                  ((δ / 2) / (l : ℝ)) C_shift),
                -- (T1) and (T2): weighted y-jets of conormal words on the angular tail E_k h
                (∀ (k : ℕ), k ≤ m₀ + 1 →
                  ∀ (i : ℕ), i ≤ 4 →
                  ∀ (p_exp q_exp : ℝ), 0 ≤ p_exp → p_exp ≤ 2 → 0 ≤ q_exp → q_exp ≤ q_max →
                    let a_k := ColumnEngine.angularExponent k ε
                    let J_i := E.twoHoleDepthSmoothMask c R δ i
                    let W := E.twoHoleWeightMul η c R Z ζ (r_obs + ρ) p_exp q_exp
                    ∃ (u_K : List ColumnEngine.ConormalGenerator → List (Fin 3) → Phys × Phys → K)
                      (u_Q : List ColumnEngine.ConormalGenerator → List (Fin 3) →
                        Phys × Phys → Q.Carrier),
                      (∀ᵐ z ∂(volume : Measure (Phys × Phys)),
                        z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
                          u_K [] [] z = J_i (W (E.twoHoleGaugedAngularTail hN c R ζ k z))) ∧
                      (∀ σ wy, σ.length ≤ j₀ → wy.length ≤ 2 →
                        (∀ᵐ z ∂(volume : Measure (Phys × Phys)),
                          z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
                            Q.evaluation (u_Q σ wy z) = u_K σ wy z)) ∧
                      (∀ wy, wy.length ≤ 2 →
                        HasConormalWordChain r_chart s_chart (fun σ => u_K σ wy) j₀) ∧
                      (∀ σ, σ.length ≤ j₀ →
                        ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r_chart),
                          IsHilbertSobolevJetOn (ball (0 : Phys) s_chart) 2 (fun wy y => u_K σ wy (x, y))) ∧
                      -- (T1) = (13_beta) weighted integral bound
                      (∀ wy, wy.length ≤ 2 →
                        let U_chart : Set (Phys × Phys) := ball 0 r_chart ×ˢ ball 0 s_chart
                        IntegrableOn
                          (fun z : Phys × Phys =>
                            ‖z.1‖ ^ (-2 * a_k - 2) * ‖u_K [] wy z‖ ^ 2 +
                              ‖z.1‖ ^ (-2 * a_k) * ‖u_Q [] wy z‖ ^ 2)
                          U_chart volume ∧
                        (∫ z in U_chart,
                          (‖z.1‖ ^ (-2 * a_k - 2) * ‖u_K [] wy z‖ ^ 2 +
                            ‖z.1‖ ^ (-2 * a_k) * ‖u_Q [] wy z‖ ^ 2)) ≤ C ^ 2) ∧
                      -- (T2) = (29) normalized shell conormal bounds
                      (∀ σ wy, σ.length ≤ j₀ → wy.length ≤ 2 →
                        ∀ t : ℝ, 0 < t → t ≤ r_chart / 2 →
                          let A_t : Set (Phys × Phys) :=
                            {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t} ×ˢ ball 0 s_chart
                          MemLp (u_K σ wy) 2 (volume.restrict A_t) ∧
                          MemLp (u_Q σ wy) 2 (volume.restrict A_t) ∧
                          t ^ (-(3 : ℝ)) *
                              (∫ z in A_t, (‖u_K σ wy z‖ ^ 2 + t ^ 2 * ‖u_Q σ wy z‖ ^ 2)) ≤
                            (C * t ^ ((k : ℝ) - ε)) ^ 2)) ∧
                -- (T3) = (C3) high-degree sphere norm in L^2(S^2; H_y^2(K))
                (let J₀ := E.twoHoleDepthSmoothMask c R δ 0
                 ∃ J_tail : Phys → List (Fin 3) → Phys → K,
                   (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r_chart),
                     (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s_chart),
                       J_tail x [] y = J₀ (E.twoHoleAngularTail hN c R (m₀ + 1) (x, y))) ∧
                     IsHilbertSobolevJetOn (ball (0 : Phys) s_chart) 2 (J_tail x)) ∧
                   (∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 (r_chart / 2)),
                     Integrable
                       (fun s_dir : sphere (0 : Phys) 1 =>
                         localJetNormSq (ball (0 : Phys) s_chart)
                           (J_tail (r • (s_dir : Phys))) 2)
                       sphMeasure ∧
                     ∫ s_dir,
                         localJetNormSq (ball (0 : Phys) s_chart)
                           (J_tail (r • (s_dir : Phys))) 2
                         ∂sphMeasure ≤
                       (C * r ^ ((m₀ : ℝ) + 1 - ε)) ^ 2))

/-- **`2G` (`twoHole_lifted_sources_2G_statement`): Regularity of two-hole lifted sources.**
Uniformly in `l >= L_0` and `E : GroundCell M l hl`, for every degree `k <= m_0` and harmonic
`a : Fin (2k + 1)`:
* `(G1)`: for every weight `W in W_1 = (1, S^{1/2}, S, M)` and mask rung `i <= 3`,
  `J_rung i (W g_k^a)` lies in `H_X^{k+1} H_y^2(K)` with uniform norm `<= C`;
* `(G2)`: on `J_0 = J_rung 0`, `J_0 g_k^a` lies in `H_X^{k+2} H_y^2(K)` with uniform norm `<= C`,
  and its `X = 0` trace `g_k^a(0, .)` lies in `H_y^2(K)` with uniform norm `<= C`. -/
def twoHole_lifted_sources_2G_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ),
    TwoHoleCentreData M c p_R r₀ s₀ →
    ∀ (m₀ : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      let R := crystalNucleus M p_R
      let Z := centreCharge M c
      let ζ : ℝ := M.charge p_R.1
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ r_chart : ℝ, 0 < r_chart ∧ r_chart ≤ r₀ ∧
        ∃ s_chart : ℝ, 0 < s_chart ∧ s_chart ≤ s₀ ∧
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ r_obs : ℝ, 0 < r_obs ∧
        ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
          ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
              (hN : 2 ≤ M.q * l ^ 3),
              let S := Λ.supercell l hl
              let K := ColumnSpace' S (M.q * l ^ 3 - 2)
              ∃ g : GreenLocalRepresentative S E.cell.green,
                ∀ (k : ℕ), k ≤ m₀ → ∀ (a : Fin (2 * k + 1)),
                  -- (G1): weighted first-level source regularity H_X^{k+1} H_y^2(K)
                  (∀ (w : TwoHoleWeightW1) (i : ℕ), i ≤ 3 →
                    let J_i := E.twoHoleDepthSmoothMask c R δ i
                    let W := E.twoHoleWeightW1Mul η c R Z ζ (r_obs + ρ) w
                    ∃ J_G1 : List (Fin (2 * k + 3)) → List (Fin 3) → PartialWaveSpace k × Phys → K,
                      IsMixedSobolevJet (k + 1) 2 J_G1 ∧
                      mixedJetNormSq J_G1 (k + 1) 2 ≤ C ^ 2 ∧
                      (∃ profile : ℝ × Phys → K,
                        ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
                          J_G1 [] [] z = profile (‖z.1‖, z.2)) ∧
                      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
                        z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
                          J_G1 [] [] z =
                            J_i (W (E.twoHoleLiftedSource hN g c R Z ζ (δ / 2) k a z)))) ∧
                  -- (G2): unweighted second-level source regularity H_X^{k+2} H_y^2(K) and X = 0 trace
                  (let J₀ := E.twoHoleDepthSmoothMask c R δ 0
                   ∃ J_G2 : List (Fin (2 * k + 3)) → List (Fin 3) → PartialWaveSpace k × Phys → K,
                     IsMixedSobolevJet (k + 2) 2 J_G2 ∧
                     mixedJetNormSq J_G2 (k + 2) 2 ≤ C ^ 2 ∧
                     (∃ profile : ℝ × Phys → K,
                       ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
                         J_G2 [] [] z = profile (‖z.1‖, z.2)) ∧
                     (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
                       z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
                         J_G2 [] [] z =
                           J₀ (E.twoHoleLiftedSource hN g c R Z ζ (δ / 2) k a z)) ∧
                     IsHilbertSobolevJet 2 (fun wy => ⇑(mixedTrace J_G2 wy 0)) ∧
                     hilbertJetNormSq (fun wy => ⇑(mixedTrace J_G2 wy 0)) 2 ≤ C ^ 2)

end ThermalCrystals.Ground
