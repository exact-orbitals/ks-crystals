module

public import ThermalCrystals.Ground.ColumnWithHoleForm
public import ThermalCrystals.Ground.ChartSourceField
public import ThermalCrystals.L2Norm

/-! # Integrals against the law of a column

The law of a column as a sum over its slices, and the measurability of the smeared field energy
of a configuration. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier Transport LocalEnergy

/-- The sum of two integrable functions is integrable. -/
theorem integrable_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ :=
  hf.add hg

/-- An integral against the law of a column is the sum over the eigenfunctions and the spins of the
tag. -/
theorem lintegral_jetColumnLaw_eq_tsum {S : Lattice} {n : ℕ}
    (z : ColumnSpace S n) {g : SectorConfig n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g q ∂jetColumnLaw S z =
      ∑' k : ℕ, ∑ σ : Fin 2,
        ∫⁻ q, ENNReal.ofReal (‖columnSlice z k σ q‖ ^ 2) * g q
          ∂fermionConfigMeasure S n := by
  unfold jetColumnLaw
  have hm_proj : Measurable (fun p : ColumnIndex n => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hm_dens : AEMeasurable (fun p : ColumnIndex n => ‖z p‖ₑ ^ 2) (columnMeasure S n) :=
    ((Lp.aestronglyMeasurable z).eNorm.pow_const 2)
  rw [lintegral_map hg hm_proj,
    lintegral_withDensity_eq_lintegral_mul₀ hm_dens
      (g := fun p : ColumnIndex n => g p.2.2) (hg.comp hm_proj).aemeasurable]
  let F : ColumnIndex n → ℝ≥0∞ := fun p => ‖z p‖ₑ ^ 2 * g p.2.2
  have hF_meas : Measurable F :=
    (((Lp.stronglyMeasurable z).measurable.eNorm.pow_const 2).mul (hg.comp hm_proj))
  change ∫⁻ p, F p ∂columnMeasure S n = _
  rw [lintegral_columnMeasure hF_meas]
  refine tsum_congr fun k => Finset.sum_congr rfl fun σ _ => lintegral_congr_ae ?_
  filter_upwards [columnSlice_ae z k σ] with q hq
  dsimp only [F]
  rw [← hq, enorm_sq_eq_ofReal]

private theorem neutralField_list_eq_sum (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (L : List (ℝ × Cell)) (θ : Cell) :
    neutralField S G η L θ = (L.map fun q => neutralField S G η [q] θ).sum := by
  induction L with
  | nil =>
    have h0 := congrFun (neutralField_superpose S hG η [] []) θ
    simp only [List.nil_append, Pi.add_apply] at h0
    have h1 := congrArg (fun v => v - neutralField S G η [] θ) h0
    simp only [add_sub_cancel_right, sub_self] at h1
    simpa only [List.map_nil, List.sum_nil] using h1.symm
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← Pi.add_apply,
      ← congrFun (neutralField_superpose S hG η [hd] tl) θ]
    rfl

private theorem single_neutralField_shift (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (z θ : Cell) :
    neutralField S G η [((-1 : ℝ), z)] θ =
      neutralField S G η [((-1 : ℝ), (0 : Cell))] (θ - z) := by
  have hpot (u : Phys) :
      smearedPotential S G η [((-1 : ℝ), z)] (θ + toCell (toCoord S u)) =
        smearedPotential S G η [((-1 : ℝ), (0 : Cell))] ((θ - z) + toCell (toCoord S u)) := by
    rw [smearedPotential_singleton S G η (-1) z, smearedPotential_singleton S G η (-1) 0]
    have hsub : θ + toCell (toCoord S u) - z = (θ - z) + toCell (toCoord S u) - 0 := by abel
    rw [hsub]
  obtain ⟨q₀, rfl⟩ := (IsOpenQuotientMap.piMap
    (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
      ∀ _ : Fin 3, IsOpenQuotientMap (fun r : ℝ => (r : UnitAddCircle)))).surjective θ
  obtain ⟨qz, rfl⟩ := (IsOpenQuotientMap.piMap
    (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
      ∀ _ : Fin 3, IsOpenQuotientMap (fun r : ℝ => (r : UnitAddCircle)))).surjective z
  have h1 := smeared_chart_gradient S hG η [((-1 : ℝ), toCell qz)] q₀ 0
  have h2 := smeared_chart_gradient S hG η [((-1 : ℝ), (0 : Cell))] (q₀ - qz) 0
  have hcell_add (a b : Fin 3 → ℝ) : toCell (a + b) = toCell a + toCell b := by
    funext d; exact AddCircle.coe_add _ _ _
  have hcell_sub (a b : Fin 3 → ℝ) : toCell (a - b) = toCell a - toCell b := by
    funext d; exact AddCircle.coe_sub _ _ _
  have hfun : (fun r : Phys => smearedPotential S G η [((-1 : ℝ), toCell qz)]
        (toCell (q₀ + toCoord S r))) =
      (fun r : Phys => smearedPotential S G η [((-1 : ℝ), (0 : Cell))]
        (toCell ((q₀ - qz) + toCoord S r))) := by
    funext r
    rw [hcell_add q₀ (toCoord S r), hcell_add (q₀ - qz) (toCoord S r), hcell_sub q₀ qz]
    exact hpot r
  rw [hfun, h2, neg_inj] at h1
  have hz0 : toCoord S 0 = 0 := by
    change S.A⁻¹.mulVec (0 : Fin 3 → ℝ) = 0
    rw [Matrix.mulVec_zero]
  rw [hz0, add_zero, add_zero, hcell_sub q₀ qz] at h1
  exact h1.symm

/-- The energy of the smeared field in a ball is a measurable function of the configuration. -/
theorem fieldEnergy_measurable_chargeList {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ}
    (hG : IsPeriodicGreen (Λ.supercell l hl) G) (c v₀ : Phys) (R : ℝ) :
    Measurable fun x : SectorConfig (M.q * l ^ 3) =>
      CubePartition.fieldEnergy (closedBall v₀ R)
        (smearChart (Λ.supercell l hl) G η (chargeList M hl x)
          (toCoord (Λ.supercell l hl) c)) := by
  let S := Λ.supercell l hl
  let N := M.q * l ^ 3
  let p := toCoord S c
  have hcont_joint : Continuous fun xw : SectorConfig N × Phys =>
      ‖neutralField S G η (chargeList M hl xw.1) (toCell (p + toCoord S xw.2))‖ ^ 2 := by
    have hsum (x : SectorConfig N) (θ : Cell) :
        neutralField S G η (chargeList M hl x) θ =
          neutralField S G η (clampedCharges M l hl) θ +
            ∑ i : Fin N, neutralField S G η [((-1 : ℝ), (0 : Cell))] (θ - (x i).1) := by
      have hcl : chargeList M hl x = clampedCharges M l hl ++ electronCharges x := rfl
      rw [hcl, congrFun (neutralField_superpose S hG η _ _) θ, Pi.add_apply]
      congr 1
      unfold electronCharges
      rw [neutralField_list_eq_sum S hG η, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl fun i _ => single_neutralField_shift S hG η (x i).1 θ
    have hEq : (fun xw : SectorConfig N × Phys =>
          ‖neutralField S G η (chargeList M hl xw.1) (toCell (p + toCoord S xw.2))‖ ^ 2) =
        fun xw : SectorConfig N × Phys =>
          ‖neutralField S G η (clampedCharges M l hl) (toCell (p + toCoord S xw.2)) +
            ∑ i : Fin N, neutralField S G η [((-1 : ℝ), (0 : Cell))]
              (toCell (p + toCoord S xw.2) - (xw.1 i).1)‖ ^ 2 :=
      funext fun xw => by rw [hsum]
    rw [hEq]
    have hchart_cont : Continuous fun w : Phys => toCell (p + toCoord S w) := by
      have hred : Continuous (toCoord S) :=
        (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
      exact (continuous_pi fun d => (AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_apply d)).comp (continuous_const.add hred)
    have hnuc : Continuous fun xw : SectorConfig N × Phys =>
        neutralField S G η (clampedCharges M l hl) (toCell (p + toCoord S xw.2)) :=
      (neutralField_continuous S hG η _).comp (hchart_cont.comp continuous_snd)
    have hel (i : Fin N) : Continuous fun xw : SectorConfig N × Phys =>
        neutralField S G η [((-1 : ℝ), (0 : Cell))]
          (toCell (p + toCoord S xw.2) - (xw.1 i).1) :=
      (neutralField_continuous S hG η _).comp
        ((hchart_cont.comp continuous_snd).sub
          (continuous_fst.comp ((continuous_apply i).comp continuous_fst)))
    exact ((hnuc.add (continuous_finsetSum _ fun i _ => hel i)).norm).pow 2
  have hEq_int : (fun x : SectorConfig N =>
        CubePartition.fieldEnergy (closedBall v₀ R) (smearChart S G η (chargeList M hl x) p)) =
      fun x : SectorConfig N =>
        ∫ w in closedBall v₀ R,
          ‖neutralField S G η (chargeList M hl x) (toCell (p + toCoord S w))‖ ^ 2 := by
    funext x
    unfold CubePartition.fieldEnergy
    refine setIntegral_congr_fun measurableSet_closedBall fun w _ => ?_
    change ‖gradient (fun r => smearedPotential S G η (chargeList M hl x)
      (toCell (p + toCoord S r))) w‖ ^ 2 = _
    rw [smeared_chart_gradient S hG η (chargeList M hl x) p w, norm_neg]
  rw [hEq_int]
  exact (show StronglyMeasurable fun x : SectorConfig N =>
      ∫ w in closedBall v₀ R,
        ‖neutralField S G η (chargeList M hl x) (toCell (p + toCoord S w))‖ ^ 2 from
    hcont_joint.stronglyMeasurable.integral_prod_right').measurable

end ThermalCrystals.Ground.FieldWeightedJets
