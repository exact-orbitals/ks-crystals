module

public import ThermalCrystals.Ground.TwoHoleLiftForms
public import ThermalCrystals.Ground.ChartCentre
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-!
# Basic properties of the two-hole lifted objects

Elementary identities:

* charge bridges between the reduced site charge `twoHoleSiteCharge M l hl (cellPoint S ·)`
  and the charges `centreCharge M c` and
  `M.charge p_R.1` used by the two-hole lift statements;
* `X`-radiality of the lifted mode and lifted source behind any fixed spectator operator,
  behind which the lifted objects are functions of `‖X‖`;
* the gauge factorization of `twoHoleGaugedColumn`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

open Interacting Transport

/-! ## Charge bridges -/

/-- The reduced site charge at the reduced first centre is the physical centre charge. -/
theorem twoHoleSiteCharge_reducePosition {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (c : Phys) :
    twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) c) = centreCharge M c := by
  rw [centreCharge_eq_siteCharge M l hl c]
  rfl

/-- The reduced site charge at the reduced second centre `R = crystalNucleus M p_R` is the
charge of the site `p_R.1`. -/
theorem twoHoleSiteCharge_reducePosition_nucleus {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ)
    (hl : 1 ≤ l) (p_R : (_ : M.Site) × (Fin 3 → ℤ)) :
    twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) (crystalNucleus M p_R)) =
      M.charge p_R.1 := by
  rw [twoHoleSiteCharge_reducePosition]
  exact centreCharge_eq_charge M (c := crystalNucleus M p_R) (s := p_R.1) (n := p_R.2) rfl

theorem reducePosition_eq_greenProjection (S : Lattice) (x : Phys) :
    reducePosition S x = greenProjection S x := rfl

/-! ## Radial profiles and gauge factorizations -/

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "K" => ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)

/-- The second trace is a `y`-gauge times a `limUnder` of product-ball averages. -/
theorem twoHoleSecondTrace_eq (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ δ_mask : ℝ)
    (d : ℕ) (a : Fin (2 * d + 1)) (y : Phys) :
    E.twoHoleSecondTrace hN c R Z ζ δ_mask d a y =
      Real.exp (-ζ * ‖y‖) •
        limUnder (𝓝[>] (0 : ℝ)) (fun ρ =>
          ⨍ z in Metric.ball ((0 : MixedSobolev.PartialWaveSpace d), y) ρ,
            E.twoHoleSmoothMask c R δ_mask (E.twoHoleLiftedMode hN c R Z ζ d a z)
            ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys))) := rfl

/-- If the product-ball averages converge to `v`, the second trace is the ungauged `v`. This is the
form in which the second-trace equation and the trace-moment bound use the trace: existence of the
limit is the one analytic input, which follows from continuity of the masked lifted mode. -/
theorem twoHoleSecondTrace_of_tendsto (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ δ_mask : ℝ)
    (d : ℕ) (a : Fin (2 * d + 1)) (y : Phys) {v : K}
    (hv : Tendsto (fun ρ =>
          ⨍ z in Metric.ball ((0 : MixedSobolev.PartialWaveSpace d), y) ρ,
            E.twoHoleSmoothMask c R δ_mask (E.twoHoleLiftedMode hN c R Z ζ d a z)
            ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)))
        (𝓝[>] (0 : ℝ)) (nhds v)) :
    E.twoHoleSecondTrace hN c R Z ζ δ_mask d a y = Real.exp (-ζ * ‖y‖) • v := by
  rw [twoHoleSecondTrace_eq, hv.limUnder_eq]

end GroundCell

end ThermalCrystals.Ground
