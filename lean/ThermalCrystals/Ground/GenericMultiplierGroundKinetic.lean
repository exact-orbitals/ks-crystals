import ThermalCrystals.Ground.GenericMultiplierGroundKineticJet

/-! # The tagged kinetic contribution in the original ground field test -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine
open private jointTagCutoff_support from ThermalCrystals.Ground.GenericTwoTagChartTest
open private tag_squared_pair from ThermalCrystals.Ground.GenericMultiplierGroundWeakAction
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "X" => ProductChartSpace 6
local notation "μ" => (volume : Measure X)
local notation "V" => Lp K 2 μ
local notation "Family" => ℕ → SpaceSpinL2 S N

private theorem mask_pair_swap (Γ : GroundCell M l hl) (hN : 2 ≤ N) (c : FieldTagCutoffs S)
    (J : K →L[ℂ] K) (u v : Family) (j : Fin 6) :
    inner ℂ (Γ.fieldChartMaskD hN c J j v) (Γ.fieldChartValue hN c J u) =
      inner ℂ (Γ.fieldChartValue hN c J v) (Γ.fieldChartMaskD hN c J j u) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Γ.fieldChartMaskD_ae hN c J j v,Γ.fieldChartValue_ae hN c J u,
    Γ.fieldChartValue_ae hN c J v,Γ.fieldChartMaskD_ae hN c J j u] with z d₁ v₁ v₂ d₂
  rw [d₁,v₁,v₂,d₂]
  have move (r : ℝ) (w : K) : J (r • w) = (r : ℂ) • J w := by
    exact (J.map_smul_of_tower r w).trans (RCLike.real_smul_eq_coe_smul r (J w))
  simp only [move,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  ring

private theorem chart_original_kinetic_pair (Γ : GroundCell M l hl) (hN : 2 ≤ N) (c : FieldTagCutoffs S)
    (J : K →L[ℂ] K) (v : Family) :
    let cell := fun z : Phys × Phys => (greenProjection S z.1,greenProjection S z.2)
    let m := fun z : Phys × Phys => c.χ z.1*c.η z.2
    let w := fun z => (m z)^2 • J.adjoint (J (Γ.twoColumn hN (cell z)))
    (∫ z : Phys × Phys, (inner ℂ (w z) (Γ.twoLevelColumn hN v (cell z))).re) =
      (inner ℂ (Γ.fieldChartValue hN c J Γ.cell.ψ) (Γ.fieldChartValue hN c J v)).re := by
  intro cell m w
  have realPart := integral_re (L2.integrable_inner (𝕜:=ℂ) (Γ.fieldChartValue hN c J Γ.cell.ψ)
    (Γ.fieldChartValue hN c J v))
  change (∫ x, (inner ℂ (Γ.fieldChartValue hN c J Γ.cell.ψ x) (Γ.fieldChartValue hN c J v x)).re ∂μ) =
    (inner ℂ (Γ.fieldChartValue hN c J Γ.cell.ψ) (Γ.fieldChartValue hN c J v)).re at realPart
  apply Eq.trans _ realPart
  rw [←jointTagCoords_preserving.integral_comp jointTagCoords.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [Γ.fieldChartValue_ae hN c J Γ.cell.ψ,Γ.fieldChartValue_ae hN c J v] with z hu hv
  rw [hu,hv]
  exact congrArg Complex.re (tag_squared_pair J (m (jointTagCoords z))
    (Γ.twoColumn hN (cell (jointTagCoords z))) (Γ.twoLevelColumn hN v (cell (jointTagCoords z))))

/-- The sum of the two true tag-kinetic contributions tested with the squared localization
is half the full localized kinetic form minus half its six cutoff losses. Every derivative
is the actual weak Cartesian derivative. No regularity or IMS premise is required. -/
theorem twoColumn_masked_tag_kinetic (Γ : GroundCell M l hl) (hN : 2 ≤ N) (c : FieldTagCutoffs S)
    (J : K →L[ℂ] K) :
    let cell := fun z : Phys × Phys => (greenProjection S z.1,greenProjection S z.2)
    let m := fun z : Phys × Phys => c.χ z.1*c.η z.2
    let w := fun z => (m z)^2 • J.adjoint (J (Γ.twoColumn hN (cell z)))
    (∫ z : Phys × Phys, (inner ℂ (w z) (Γ.twoTagKinFirst hN (cell z))).re)+
    (∫ z : Phys × Phys, (inner ℂ (w z) (Γ.twoTagKinSecond hN (cell z))).re) =
      (1/2:ℝ)*((∑ j, ‖(Γ.fieldChartJet hN c J Γ.cell.ψ).2 j‖^2)-
        ∑ j, ‖Γ.fieldChartMaskD hN c J j Γ.cell.ψ‖^2) := by
  let f := Γ.cell.ψ
  let D := tagFamilyD (M:=M) (hl:=hl) hN
  let value := Γ.fieldChartValue hN c J
  let δ := Γ.fieldChartMaskD hN c J
  let p := Γ.fieldChartJet hN c J f
  let H := fun j => Γ.fieldChartJet hN c J (D j f)
  let L (i : Fin N) := fun k => tagKinOp S i (f k)
  let i := tagSlotFirst (n:=N-2) (show N=(N-2)+2 by omega)
  let a := tagSlotSecond (n:=N-2) (show N=(N-2)+2 by omega)
  let T := value (L i)+value (L a)
  have hp := Γ.fieldChartJet_weak hN c J f (fun k => (Γ.cell.graph k).memH1)
  have H' := fun j => Γ.fieldChartJet_weak hN c J (D j f) (Γ.tagFamilyD_ground_h1 hN j)
  have support : ∀ᵐ z ∂μ, z ∉ tsupport (jointTagCutoff c.χ c.η) → p.1 z = 0 := by
    filter_upwards [Γ.fieldChartValue_ae hN c J f] with z eq hz
    exact eq.trans (by rw [image_eq_zero_of_notMem_tsupport hz,zero_smul,map_zero])
  have compact : HasCompactSupport (jointTagCutoff c.χ c.η) :=
    (jointTagCoords.toHomeomorph.isClosedEmbedding.isCompact_preimage (c.cx.prod c.cy)).of_isClosed_subset
      (isClosed_tsupport _) (jointTagCutoff_support c.χ c.η)
  have trace : (∑ j, (H j).2 j) = (∑ j, δ j (D j f))+(-2:ℂ) • T := by
    change (∑ j, (δ j (D j f)+value (D j (D j f)))) = _
    rw [Finset.sum_add_distrib]
    exact congrArg ((∑ j, δ j (D j f))+·) (Γ.fieldChart_second_trace hN c J)
  have gt := tagged_graph_kinetic_ims p H (fun j => δ j f) (fun j => δ j (D j f)) T hp H' compact support
    (fun _ => rfl) trace (fun j => congrArg Complex.re (Γ.mask_pair_swap hN c J f (D j f) j))
  change (inner ℂ p.1 (value (L i)+value (L a))).re = _ at gt
  rw [inner_add_right,Complex.add_re] at gt
  exact (congrArg₂ (·+·) (Γ.chart_original_kinetic_pair hN c J (L i)) (Γ.chart_original_kinetic_pair hN c J (L a))).trans gt

end GroundCell
end ThermalCrystals.Ground
