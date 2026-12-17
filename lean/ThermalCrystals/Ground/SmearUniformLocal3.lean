import ThermalCrystals.Ground.SmearFrozenLocal2
import ThermalCrystals.Ground.TwoHoleFormChart
import ThermalCrystals.Ground.TheoremJBSourceColumn

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine Transport

/-- The cutoff equals one on a fixed inner chart. The moving energy includes
the physical shift and the actual spectator mask at width σ. -/
def SmearMovingMass (Λ : Lattice) : Prop :=
  ∀ (M : NeutralMotif Λ) (c R : Phys) {σ a : ℝ}, 0 < σ → 0 < a → ∀ C : ℝ,
  ∃ W ≥ (0:ℝ), ∃ L : ℕ, ∀ l (_ : L ≤ l) (hl : 1 ≤ l) (E : GroundCell M l hl)
    (hn : 2 ≤ M.q*l^3) (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (hN : M.q*l^3=(M.q*l^3-2)+2),
  let S := Λ.supercell l hl
  let X := greenProjection S c
  let Y := greenProjection S R
  let J := twoHoleColumnMult S (twoHoleSmoothRep (M.q*l^3-2) X Y (σ/(l:ℝ)))
  let F := fun z : Phys × Phys => E.twoColumn hn (greenProjection S z.1, greenProjection S z.2)
  ∃ m : Phys × Phys → ℝ,
    (∀ z : Phys × Phys, ‖z‖ ≤ a/2 → m (z+(c,R)) = 1) ∧
    (∀ z : Phys × Phys, m (z+(c,R)) ≠ 0 → ‖z‖ ≤ a) ∧
    let q := fun z : Phys × Phys => (m z)^2 *
      E.twoHoleRegularForm hN green X Y (twoHoleSiteCharge M l hl X)
        (twoHoleSiteCharge M l hl Y) (z.1-c) (z.2-R) (J (F z)) + C*‖J (m z • F z)‖^2
    Integrable q volume ∧ (∫ z, q z) ≤ W

/-- A single frozen diagonal cap for each late shift. The chart, threshold and
averaging radii are independent of the shift, ensemble and kernel. -/
theorem smear_frozen_uniform {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R)
    (moving : SmearMovingMass Λ) :
    ∃ β₀ > (0:ℝ), ∀ β, 0 < β → β ≤ β₀ → ∀ σ, 0 < σ → β ≤ σ →
    ∃ r > (0:ℝ), ∃ L : ℕ, ∀ C' : ℝ, ∃ A ≥ (0:ℝ),
    ∀ l (_ : L ≤ l) (hl : 1 ≤ l) (E : GroundCell M l hl)
      (hn : 2 ≤ M.q*l^3) (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      {h : ℝ}, h ≤ r → ∀ (hN : M.q*l^3=(M.q*l^3-2)+2),
      let X := cellPoint (Λ.supercell l hl) c
      let Y := cellPoint (Λ.supercell l hl) R
      (∫⁻ z in ball (0:Phys) h ×ˢ ball (0:Phys) h,
        let v := E.twoHolePhysicalSmoothMask c R σ (E.twoHoleChartColumn hn c R z)
        ENNReal.ofReal (E.twoHoleShiftedFormPair hN green X Y C' 0 0 v v).re) ≤
        ENNReal.ofReal A := by
  obtain ⟨β₀,hβ₀,select⟩ := exists_twoHole_common_form_bounds M hne
  refine ⟨β₀,hβ₀,?_⟩
  intro β hβ small σ hσ hβσ
  obtain ⟨a,ha,C,hC,D,hD,L,bounds⟩ := select β hβ small
  obtain ⟨_,_,cmp⟩ := bounds 0
  obtain ⟨W,hW,L',cost⟩ := moving M c R hσ ha C
  refine ⟨a/2,half_pos ha,max L L',?_⟩
  intro C'
  have nd : 0 ≤ D := zero_le_one.trans hD
  refine ⟨(D + max (C'-C) 0) * W,mul_nonneg (add_nonneg nd (le_max_right ..)) hW,?_⟩
  intro l large hl E hn green h hh hN X Y
  let S := Λ.supercell l hl
  let N := M.q*l^3-2
  let J := twoHoleColumnMult S (twoHoleSmoothRep N X Y (σ/(l:ℝ)))
  let F := fun z : Phys × Phys => E.twoColumn hn (greenProjection S z.1, greenProjection S z.2)
  let V := fun z => E.twoHolePhysicalSmoothMask c R σ (E.twoHoleChartColumn hn c R z)
  let Q := fun (w : ColumnSpace' S N) (z : Phys × Phys) =>
    E.twoHoleRegularForm hN green X Y (twoHoleSiteCharge M l hl X)
      (twoHoleSiteCharge M l hl Y) z.1 z.2 w + C*‖w‖^2
  obtain ⟨m,core,supp,hi,cap⟩ := cost l ((le_max_right ..).trans large) hl E hn green hN
  let q := fun z : Phys × Phys => (m z)^2 *
    E.twoHoleRegularForm hN green X Y (twoHoleSiteCharge M l hl X)
      (twoHoleSiteCharge M l hl Y) (z.1-c) (z.2-R) (J (F z)) + C*‖J (m z • F z)‖^2
  change Integrable q volume at hi
  change (∫ z, q z) ≤ W at cap
  have mask (z : Phys × Phys) : J (F (z+(c,R))) = V z := by
    have col : F (z+(c,R)) = E.twoHoleChartColumn hn c R z := by
      change E.twoColumn hn (cellPoint S (z.1+c),cellPoint S (z.2+R)) =
        E.twoColumn hn (cellPoint S c + cellPoint S z.1,cellPoint S R + cellPoint S z.2)
      rw [add_comm z.1 c,add_comm z.2 R,cellPoint_add_phys,cellPoint_add_phys]
    rw [col]
    exact twoHoleColumnMult_smoothRep S N X Y (σ/(l:ℝ)) _
  have eq : (fun z : Phys × Phys => q (z+(c,R))) =
      fun z => (m (z+(c,R)))^2 * Q (V z) z := by
    funext z
    dsimp only [q,Q,Prod.fst_add,Prod.snd_add]
    rw [ContinuousLinearMap.map_smul_of_tower,mask,norm_smul,Real.norm_eq_abs,
      mul_pow (|m (z+(c,R))|),sq_abs,add_sub_cancel_right,add_sub_cancel_right]
    ring
  have inside (z : Phys × Phys) (hz : z ∈ ball (0:Phys) h ×ˢ ball (0:Phys) h) :
      m (z+(c,R)) = 1 := core z ((max_le (mem_ball_zero_iff.mp hz.1).le
        (mem_ball_zero_iff.mp hz.2).le).trans hh)
  have hb := div_le_div_of_nonneg_right hβσ (Nat.cast_nonneg l : 0 ≤ (l:ℝ))
  have shift : MeasurePreserving (fun z : Phys × Phys => z + (c,R)) volume volume :=
    (measurePreserving_add_right volume c).prod (measurePreserving_add_right volume R)
  refine E.smear_frozen_cap hn c R hσ hb ha hD hN green (fun z => m (z+(c,R)))
    inside supp C' (cmp l hl ((le_max_left ..).trans large) E hN green).1 ?_ ?_
  · rw [← eq]
    exact shift.integrable_comp_of_integrable hi
  · rw [← eq]
    exact (shift.integral_comp (MeasurableEquiv.addRight (c,R)).measurableEmbedding q).trans_le cap

end ThermalCrystals.Ground.GroundCell
