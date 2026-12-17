import ThermalCrystals.Ground.TwoHoleLiftStatements
import ThermalCrystals.Ground.ChartCentre

/-!
# Basic glue for the two-hole lifted objects

Elementary identities used by `2B`, `2G` and the receiver:

* charge bridges between the reduced site charge `twoHoleSiteCharge M l hl (cellPoint S ·)`
  used by the physical producers and the physical charges `centreCharge M c` and
  `M.charge p_R.1` used by the two-hole lift statements;
* `X`-radiality of the lifted mode and lifted source behind any fixed spectator operator,
  which gives the `profile` conjuncts of `(G1)`, `(G2)` and the two receiver jet bounds on the chart;
* the gauge factorizations of `twoHoleGaugedColumn` and `twoHoleGaugedAngularTail`.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-! ## Charge bridges -/

/-- The reduced site charge at the reduced first centre is the physical centre charge. -/
theorem twoHoleSiteCharge_cellPoint {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (c : Phys) :
    twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c) = centreCharge M c := by
  rw [centreCharge_eq_siteCharge M l hl c]
  rfl

/-- The reduced site charge at the reduced second centre `R = crystalNucleus M p_R` is the
charge of the site `p_R.1`. -/
theorem twoHoleSiteCharge_cellPoint_nucleus {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ)
    (hl : 1 ≤ l) (p_R : (_ : M.Site) × (Fin 3 → ℤ)) :
    twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) (crystalNucleus M p_R)) =
      M.charge p_R.1 := by
  rw [twoHoleSiteCharge_cellPoint]
  exact centreCharge_eq_charge M (c := crystalNucleus M p_R) (s := p_R.1) (n := p_R.2) rfl

/-- The same bridges with `greenProjection`, the form used by the physical producers. -/
theorem twoHoleSiteCharge_greenProjection {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ)
    (hl : 1 ≤ l) (c : Phys) :
    twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c) = centreCharge M c :=
  twoHoleSiteCharge_cellPoint M l hl c

theorem twoHoleSiteCharge_greenProjection_nucleus {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ)
    (hl : 1 ≤ l) (p_R : (_ : M.Site) × (Fin 3 → ℤ)) :
    twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) (crystalNucleus M p_R)) =
      M.charge p_R.1 :=
  twoHoleSiteCharge_cellPoint_nucleus M l hl p_R

theorem cellPoint_eq_greenProjection (S : Lattice) (x : Phys) :
    cellPoint S x = greenProjection S x := rfl

/-! ## Radial profiles and gauge factorizations -/

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "K" => ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)

/-- Radial profile of any fixed spectator operator applied to the lifted mode. -/
theorem exists_profile_liftedMode (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ : ℝ)
    (d : ℕ) (a : Fin (2 * d + 1)) (T : K →L[ℂ] K) :
    ∃ profile : ℝ × Phys → K, ∀ z : PartialWaveSpace d × Phys,
      T (E.twoHoleLiftedMode hN c R Z ζ d a z) = profile (‖z.1‖, z.2) :=
  ⟨fun p => T (Real.exp (twoHoleKappa Z d * p.1 + ζ * ‖p.2‖) •
      E.twoHoleHarmonicCoeff hN c R d a p.1 p.2), fun _ => rfl⟩

/-- The gauged column is the `y`-gauge times the chart column. -/
theorem twoHoleGaugedColumn_eq (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (ζ : ℝ) (z : Phys × Phys) :
    E.twoHoleGaugedColumn hN c R ζ z = Real.exp (ζ * ‖z.2‖) • E.twoHoleChartColumn hN c R z :=
  rfl

/-- Angular tails commute with the `y`-gauge. -/
theorem twoHoleGaugedAngularTail_eq (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (ζ : ℝ) (k : ℕ)
    (z : Phys × Phys) :
    E.twoHoleGaugedAngularTail hN c R ζ k z =
      Real.exp (ζ * ‖z.2‖) • E.twoHoleAngularTail hN c R k z := rfl

/-- The `y`-gauge can be removed from a gauged angular tail. -/
theorem twoHoleAngularTail_eq_ungauge (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (ζ : ℝ) (k : ℕ)
    (z : Phys × Phys) :
    E.twoHoleAngularTail hN c R k z =
      Real.exp (-ζ * ‖z.2‖) • E.twoHoleGaugedAngularTail hN c R ζ k z := by
  rw [twoHoleGaugedAngularTail_eq, smul_smul, ← Real.exp_add]
  have : -ζ * ‖z.2‖ + ζ * ‖z.2‖ = 0 := by ring
  rw [this, Real.exp_zero, one_smul]

/-- The second trace is a `y`-gauge times a `limUnder` of product-ball averages. -/
theorem twoHoleSecondTrace_eq (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ δ_mask : ℝ)
    (d : ℕ) (a : Fin (2 * d + 1)) (y : Phys) :
    E.twoHoleSecondTrace hN c R Z ζ δ_mask d a y =
      Real.exp (-ζ * ‖y‖) •
        limUnder (𝓝[>] (0 : ℝ)) (fun ρ =>
          ⨍ z in Metric.ball ((0 : PartialWaveSpace d), y) ρ,
            E.twoHolePhysicalSmoothMask c R δ_mask (E.twoHoleLiftedMode hN c R Z ζ d a z)
            ∂(volume : Measure (PartialWaveSpace d × Phys))) := rfl

/-- If the product-ball averages converge to `v`, the second trace is the ungauged `v`.
This is the form in which the second-trace equation and the trace-moment bound consume the trace: existence of the limit is the
one analytic input, supplied in the receiver by continuity of the masked lifted mode. -/
theorem twoHoleSecondTrace_of_tendsto (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ δ_mask : ℝ)
    (d : ℕ) (a : Fin (2 * d + 1)) (y : Phys) {v : K}
    (hv : Tendsto (fun ρ =>
          ⨍ z in Metric.ball ((0 : PartialWaveSpace d), y) ρ,
            E.twoHolePhysicalSmoothMask c R δ_mask (E.twoHoleLiftedMode hN c R Z ζ d a z)
            ∂(volume : Measure (PartialWaveSpace d × Phys)))
        (𝓝[>] (0 : ℝ)) (nhds v)) :
    E.twoHoleSecondTrace hN c R Z ζ δ_mask d a y = Real.exp (-ζ * ‖y‖) • v := by
  rw [twoHoleSecondTrace_eq, hv.limUnder_eq]

end GroundCell

end ThermalCrystals.Ground
