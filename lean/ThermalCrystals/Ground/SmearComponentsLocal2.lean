import ThermalCrystals.Ground.SmearBudgetLocal
import ThermalCrystals.Ground.SmearFormLocal2
import ThermalCrystals.Ground.PaddedKernel

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ThermalCrystals.Ground.GroundCell
open Transport PhysicalBoundary GateKinetic ColumnEngine

def SmearBaseCap (Λ : Lattice) : Prop := ∀ (M : NeutralMotif Λ) {c R : Phys}, c ≠ R → ∀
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
        ENNReal.ofReal C


/-- At fixed radii and degree, one constant controls every component before
choosing the supercell, the physical form realization or the harmonic index. -/
theorem paddedSmear_bounds {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R)
    (base : SmearBaseCap Λ) :
    ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ a > (0 : ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ r : ℝ, r < a → ∃ L : ℕ, ∀ (u h : ℝ) (d : ℕ), h ≤ a/2 →
    ∀ {A : ℝ}, 0 ≤ A → ∃ B ≥ (0 : ℝ),
    ∀ l (_ : L ≤ l) (hl : 1 ≤ l) (E : GroundCell M l hl)
      (hn : 2 ≤ M.q * l ^ 3) (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    ‖toCoordCLM (Λ.supercell l hl)‖ * h < 1/2 →
    let X := cellPoint (Λ.supercell l hl) c
    let Y := cellPoint (Λ.supercell l hl) R
    ∀ {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2} {b C : ℝ}
      (Q : E.NormingExteriorForm hN green X Y b C),
    (∀ᵐ z ∂volume.restrict (ball (0 : Phys × Phys) h),
      TwoHoleFormDomain X Y b
        (E.twoHolePhysicalSmoothMask c R (32*δ) (E.twoHoleChartColumn hn c R z))) →
    (∫⁻ z in ball (0 : Phys) h ×ˢ ball (0 : Phys) h,
      let v := E.twoHolePhysicalSmoothMask c R (32*δ) (E.twoHoleChartColumn hn c R z)
      ENNReal.ofReal (E.twoHoleShiftedFormPair hN green X Y C 0 0 v v).re) ≤ ENNReal.ofReal A →
    ∀ i : Fin (2*d+1),
      let v := E.paddedSmear hn c R (centreCharge M c) (centreCharge M R) δ u h d i
      (∃ z : Q.Carrier, Q.evaluation z = E.twoHolePhysicalSmoothMask c R (32*δ) v ∧ ‖z‖ ≤ B) ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*δ) v‖ ≤ B ∧
      ‖E.twoHoleSumWeightMul η c R (centreCharge M c) (centreCharge M R) r
        (E.twoHolePhysicalSmoothMask c R (32*δ) v)‖ ≤ B := by
  obtain ⟨δ₀,hδ₀,mom⟩ := smear_physical_budget M hne base
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ small
  obtain ⟨a,ha,cap⟩ := mom δ hδ small
  refine ⟨a,ha,?_⟩
  intro η ρ hη hρ r hr
  obtain ⟨D,hD,L,bound⟩ := cap η hη hρ r hr
  refine ⟨L,?_⟩
  intro u h d hh A hA
  let cost (i : Fin (2*d+1)) := Real.sqrt (∫ p in ball (0 : Phys × Phys) h,
    ‖paddedKernel (centreCharge M c) (centreCharge M R) u h d i p‖ ^ 2)
  let P := ∑ i, cost i
  have pos (i) : 0 ≤ cost i := Real.sqrt_nonneg _
  have hp : 0 ≤ P := Finset.sum_nonneg fun i _ => pos i
  refine ⟨(Real.sqrt A + Real.sqrt D + 2*Real.sqrt D) * P, by positivity, ?_⟩
  intro l large hl E hn green hfit X Y hN b C Q dom energy i v
  have le : cost i ≤ P := Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)
  have hK := paddedKernel_memLp (centreCharge M c) (centreCharge M R) u h d i
  obtain ⟨pad,moment⟩ := bound l large hl E hn green hh hfit hK
  obtain ⟨z,hz,price⟩ := E.smear_column_form hn c R hδ hfit hK Q hA dom energy
  refine ⟨⟨z,hz,price.trans ?_⟩,pad.trans ?_,moment.trans ?_⟩
  all_goals
    apply mul_le_mul _ le (pos i) (by positivity)
    linarith only [Real.sqrt_nonneg A, Real.sqrt_nonneg D]

end ThermalCrystals.Ground.GroundCell
