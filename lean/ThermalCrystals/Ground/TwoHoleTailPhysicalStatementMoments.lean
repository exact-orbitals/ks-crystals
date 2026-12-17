import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputMoments
import ThermalCrystals.Ground.GenericMultiplierTagLadder

/-! Align the five output depths with one moment ladder. The depth
i changes the physical width but never changes the count exponent. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary ColumnEngine GateKinetic Transport

local notation "μ" => (volume : Measure Phys)

/-- Simultaneous moment estimate at δg = δ/2^i for all i ≤ 4.
The first chart radius may be chosen strictly below a/2 and the
second at most a/2 after selecting the physical profiles. -/
theorem physical_statement_rung_moments {Λ : Lattice} (M : NeutralMotif Λ)
    {c R : Phys} (hne : c ≠ R) (top : ℕ) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ a > (0:ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ qmax : ℝ, 0 ≤ qmax → ∀ r_obs : ℝ, r_obs < a →
    ∃ Cm ≥ (0:ℝ), ∀ b > (0:ℝ), ∃ A ≥ (0:ℝ), ∃ L : ℕ, ∀ l, L ≤ l → ∀ (hl : 1 ≤ l),
      ∃ inner : FieldTagLadder (Λ.supercell l hl) 0 c R (3*b/4) (7*b/8) A,
      (∀ x y, |(inner.cut 0).χ (x+c) * (inner.cut 0).η (y+R)| ≤ 1) ∧
      ∀ (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
        (_ : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (i : ℕ), i ≤ 4 →
      ∀ p q : ℝ, 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ qmax →
      ∀ j ≤ top, ∀ r s : ℝ, r < a/2 → s ≤ a/2 →
      let Z := twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)
      let ζ := twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) R)
      let δg := δ/(2:ℝ)^i
      ∫⁻ z in closedBall (0:Phys) r ×ˢ ball (0:Phys) s,
        ‖twoHoleColumnMult (Λ.supercell l hl)
          (Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j)
          (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ∂(Measure.prod μ μ) ≤ ENNReal.ofReal Cm := by
  obtain ⟨d, hd, pick⟩ := physical_output_moments M hne top
  refine ⟨d, hd, ?_⟩
  intro δ hδ small
  obtain ⟨a, ha, pay⟩ := pick δ hδ small
  refine ⟨a, ha, ?_⟩
  intro η ρ hη hρ qmax hq r_obs hro
  obtain ⟨Cm, hCm, Lm, bound⟩ := pay η hη hρ qmax hq r_obs hro
  refine ⟨Cm, hCm, ?_⟩
  intro b hb
  obtain ⟨A, hA, Li, ladder⟩ := exists_fieldTagLadder Λ 0
    (inner := 3*b/4) (outer := 7*b/8) (by positivity) (by linarith)
  refine ⟨A, hA, max Lm Li, ?_⟩
  intro l large hl
  obtain ⟨inner⟩ := ladder l ((le_max_right ..).trans large) hl c R
  refine ⟨inner, ?_, ?_⟩
  · intro x y
    have hx := (inner.range 0 (x+c)).1
    have hy := (inner.range 0 (y+R)).2
    rw [abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    exact (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul _)
  · intro Γ hn gr i hi p q hp hp2 hq0 hqm
    exact bound l ((le_max_left ..).trans large) hl Γ hn gr i p q hi hp hp2 hq0 hqm

end ThermalCrystals.Ground.GroundCell
