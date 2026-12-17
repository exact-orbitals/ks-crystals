import ThermalCrystals.Ground.TwoHoleLiftStatements
import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-!
# The second trace as the axis value of the lifted-mode jet

`twoHoleSecondTrace` defines `V_d^a(y)` as `e^{−ζ‖y‖}` times the limit, as the radius tends to
zero, of the ball averages at `(0, y)` of `J_δ U_d^a` (the smooth mask at the scale `δ`). The
masked traces `J₀ V` and `J₁ V` enter `lower` (C4) and the leading trace-moment bound. The lifted-mode jet bound gives a mixed jet `J_K0`
of `J₀ U_d^a` (`J₀` the `8δ` mask) and nothing about `J_δ U_d^a`, so it does not identify `J₀ V`
with the axis value of that jet.

`theoremJ_secondTrace_identification_statement` supplies the identification together with the
lifted-mode jet: under the quantifiers, for every degree `d ≤ m₀` and harmonic index `a`, there is a
mixed jet `J_K0` with the properties of the lifted-mode jet used downstream (orders `(d + 4, 2)`, norm at most `C`,
base equal to `J₀ U_d^a` almost everywhere on the chart) whose point value on the axis is
`e^{ζ‖y‖} J₀ V_d^a(y)` for `‖y‖ < s_chart`. The almost-everywhere equality on the open chart fixes
the continuous point value there, so any jet with these properties has this axis value. It is
an output of the two-hole lift, whose producer of the leading trace-moment bound needs the same identification.
-/

noncomputable section
open MeasureTheory Metric

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- **Second-trace identification** ((C4) with the lifted-mode jet). -/
def theoremJ_secondTrace_identification_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ),
    TwoHoleCentreData M c p_R r₀ s₀ →
    ∀ (m₀ : ℕ),
      let R := crystalNucleus M p_R
      let Z := centreCharge M c
      let ζ : ℝ := M.charge p_R.1
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ r_chart : ℝ, 0 < r_chart ∧ ∃ s_chart : ℝ, 0 < s_chart ∧
        ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3),
            let K := ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)
            let J₀ := E.twoHolePhysicalSmoothMask c R (8 * δ)
            ∀ (d : ℕ), d ≤ m₀ → ∀ (a : Fin (2 * d + 1)),
              ∃ J_K0 : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → K,
                IsMixedSobolevJet (d + 4) 2 J_K0 ∧
                mixedJetNormSq J_K0 (d + 4) 2 ≤ C ^ 2 ∧
                (∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
                  z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
                    J_K0 [] [] z = J₀ (E.twoHoleLiftedMode hN c R Z ζ d a z)) ∧
                ∀ y : Phys, ‖y‖ < s_chart →
                  J₀ (E.twoHoleSecondTrace hN c R Z ζ δ d a y) =
                    Real.exp (-ζ * ‖y‖) • mixedPointValue J_K0 0 y

end ThermalCrystals.Ground
