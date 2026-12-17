import ThermalCrystals.Ground.SmearOuter
import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticFactor
import ThermalCrystals.Ground.TwoHoleTheoremMWeights
import ThermalCrystals.Ground.TwoHoleTailMomentBridge

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground
namespace GroundCell
open PhysicalBoundary ColumnEngine GateKinetic Transport

/-- The padded norm and joint positive moment of every fixed smearing kernel is uniform in the cell.
The kernel may depend on the two fixed averaging radii and the harmonic mode. -/
theorem smear_physical_budget {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R)
    (twoHole_base_mass_cap : ∀ (M : NeutralMotif Λ) {c R : Phys}, c ≠ R → ∀
    (depth : ℕ), ∃ δ₀ > (0:ℝ), ∀ δm, 0 < δm → δm ≤ δ₀ → ∃ a > (0:ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ (B : ℝ) (j : Fin (depth+1)), 0 ≤ B → (j:ℕ) + 4 ≤ depth → ∀ r_obs : ℝ, r_obs < a →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ l (_ : L ≤ l) (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q*l^3) (_ : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
      (k : ℕ) (p q : ℝ), 0 ≤ p → p ≤ 2 → 0 ≤ q → 2*q ≤ B → ∀ r s : ℝ, r ≤ a/2 → s ≤ a/2 →
      let Z := twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)
      let ζ := twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) R)
      ∫⁻ z in ball (0:Phys) r ×ˢ ball (0:Phys) s,
          ‖twoHoleColumnMult (Λ.supercell l hl) (twoHoleMaskRep (M := M) (hl := hl) c R (2^k * fieldLadderRadius δm j) *
            Γ.twoHoleWeightRep η hη c R Z ζ r_obs p q) (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ≤
        ENNReal.ofReal C) :
    ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ a > (0 : ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ r : ℝ, r < a → ∃ C ≥ (0 : ℝ), ∃ L : ℕ,
    ∀ l (_ : L ≤ l) (hl : 1 ≤ l) (E : GroundCell M l hl)
      (hn : 2 ≤ M.q * l ^ 3) (_ : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      {h : ℝ}, h ≤ a/2 → ‖toCoordCLM (Λ.supercell l hl)‖ * h < 1/2 →
    ∀ {K : Phys × Phys → ℝ}, MemLp K 2 (volume.restrict (ball (0 : Phys × Phys) h)) →
    ‖E.twoHolePhysicalSmoothMask c R (8*δ)
      (∫ z in ball (0 : Phys × Phys) h, K z • E.twoHolePhysicalSmoothMask c R δ
        (E.twoHoleChartColumn hn c R z))‖ ≤
      Real.sqrt C * Real.sqrt (∫ z in ball (0 : Phys × Phys) h, ‖K z‖ ^ 2) ∧
    ‖E.twoHoleSumWeightMul η c R (centreCharge M c) (centreCharge M R) r
      (E.twoHolePhysicalSmoothMask c R (32*δ)
        (∫ z in ball (0 : Phys × Phys) h, K z • E.twoHolePhysicalSmoothMask c R δ
          (E.twoHoleChartColumn hn c R z)))‖ ≤
      2 * Real.sqrt C * Real.sqrt (∫ z in ball (0 : Phys × Phys) h, ‖K z‖ ^ 2) := by
  obtain ⟨δ₀,hδ₀,mom⟩ := twoHole_base_mass_cap M hne 4
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ small
  obtain ⟨a,ha,cap⟩ := mom δ hδ small
  refine ⟨a,ha,?_⟩
  intro η ρ hη hρ r hr
  obtain ⟨C,hC,L,bound⟩ := cap η hη hρ 2 0 (by norm_num) (by decide) r hr
  refine ⟨C,hC,L,?_⟩
  intro l large hl E hn green h hh hfit K hK
  have one (k : ℕ) (σ : ℝ) (scale : (2:ℝ)^k * fieldLadderRadius δ (0 : Fin (4+1)) = σ)
      (p q : ℝ) (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (hq0 : 0 ≤ q) (hq2 : 2*q ≤ 2) :
      (∫⁻ z in ball (0 : Phys) h ×ˢ ball (0 : Phys) h,
        ‖E.twoHolePhysicalSmoothMask c R σ
          (E.twoHoleWeightMul η c R (centreCharge M c) (centreCharge M R) r p q
            (E.twoHoleChartColumn hn c R z))‖ₑ ^ 2) ≤ ENNReal.ofReal C := by
    have mass := bound l large hl E hn green k p q hp0 hp2 hq0 hq2 h h hh hh
    simp only [scale, twoHoleSiteCharge_greenProjection, twoHoleColumnMult_mul,
      ContinuousLinearMap.comp_apply] at mass
    rw [E.twoHolePhysicalSmoothMask_eq_columnMult, E.twoHoleWeightMul_eq_columnMult η hη]
    exact mass
  constructor
  · obtain ⟨col,eq⟩ := E.smear_outer hn c R hδ (by linarith : 2*δ ≤ 8*δ) hfit hK
    rw [eq]
    refine norm_smear_le hK col hC ?_
    rw [← ball_prod_same]
    have pad := one 3 (8*δ) (by norm_num [fieldLadderRadius]) 0 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have unit : E.twoHoleWeightMul η c R (centreCharge M c) (centreCharge M R) r 0 0 =
        ContinuousLinearMap.id ℂ _ :=
      E.twoHoleWeightW1Mul_one η c R (centreCharge M c) (centreCharge M R) r
    rw [unit] at pad
    exact pad
  have both := one 5 (32*δ) (by norm_num [fieldLadderRadius])
  rw [E.twoHoleSumWeightMul_eq_W1 η hη]
  refine E.smear_column_moment hn c R hδ hfit _ _ hK hC ?_ ?_
  · simp only [E.twoHoleWeightW1Mul_comm_mask η hη]
    exact both 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simp only [E.twoHoleWeightW1Mul_comm_mask η hη]
    exact both 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end GroundCell
end ThermalCrystals.Ground
