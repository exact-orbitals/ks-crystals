import ThermalCrystals.Ground.MaskedJetPatchKinetic
import ThermalCrystals.Ground.MaskedJetPatchTrial
import ThermalCrystals.Ground.GroundLocalBudgetCount

/-!
# Fixed-patch `(1 + N_patch)`-weighted spectator kinetic bounds (Layer A)

Combines the packet-avoiding collar interval and single-slice gated residual form identity
(`MaskedJetPatchKinetic.lean`) with the all-subset disjoint-bump `N`-electron ket bound
(`MaskedJetPatchTrial.lean`) via empty-hole antisymmetric packet reinsertion and dyadic
`(2 : ℝ) ^ j`-weighted raw collar-strip selectors (`ShellSelection.rawGate`).

Proves `column_patch_weighted_kinetic_le`: for any physical centre `c : Phys` (`Z ≥ 0`, nuclear or
interstitial) and any patch centre `y₀ : Phys`, `JetPatchMomentInputs` implies uniform fixed-patch
bounds on both `jetColumnKineticBudget S (radialCoreBall S y₀ b) z` and the
`(1 + taggedCount (radialCoreBall S y₀ b) q)`-weighted slice gradient energy on
`radialCoreBall S y₀ b`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open PhysicalBoundary GateKinetic Transport LocalBudget RadialCountGate BlobBudget
open PhysicalSpectator TaggedHessian ShellExcision

/-! ## 1. Column-law `lintegral` decompositions and fixed-ratio patch moment transfers -/

private theorem eNorm_sq_eq_ofReal_norm_sq (w : ℂ) :
    ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg w)]

theorem integrable_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ :=
  hf.add hg

private theorem lintegral_columnMeasure_split {S : Lattice} {n : ℕ}
    {f : ColumnIndex n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂columnMeasure S n =
      ∑' k : ℕ, ∑ σ : Fin 2, ∫⁻ q, f (k, σ, q) ∂fermionConfigMeasure S n := by
  rw [columnMeasure, lintegral_prod _ hf.aemeasurable, lintegral_count]
  refine tsum_congr fun k => ?_
  have hk : Measurable fun z : Fin 2 × (Fin n → Cell × Fin 2) => f (k, z) :=
    hf.comp measurable_prodMk_left
  rw [lintegral_prod _ hk.aemeasurable, lintegral_count, tsum_fintype]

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
  rw [lintegral_columnMeasure_split hF_meas]
  refine tsum_congr fun k => Finset.sum_congr rfl fun σ _ => lintegral_congr_ae ?_
  filter_upwards [columnSlice_ae z k σ] with q hq
  dsimp only [F]
  rw [← hq, eNorm_sq_eq_ofReal_norm_sq]

theorem lintegral_jetTagConfigLaw_eq_tsum {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    (z₀ : Cell) (z : ColumnSpace S n) {g : SectorConfig N → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂jetTagConfigLaw S hN z₀ z =
      ∑' k : ℕ, ∑ σ : Fin 2,
        ∫⁻ q, ENNReal.ofReal (‖columnSlice z k σ q‖ ^ 2) *
            g (tagJoin hN ((z₀, σ), q))
          ∂fermionConfigMeasure S n := by
  unfold jetTagConfigLaw
  have hm_map : Measurable (fun p : ColumnIndex n => tagJoin hN ((z₀, p.2.1), p.2.2)) :=
    (tagJoin hN).measurable.comp
      ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  have hm_dens : AEMeasurable (fun p : ColumnIndex n => ‖z p‖ₑ ^ 2) (columnMeasure S n) :=
    ((Lp.aestronglyMeasurable z).eNorm.pow_const 2)
  rw [lintegral_map hg hm_map,
    lintegral_withDensity_eq_lintegral_mul₀ hm_dens
      (g := fun p : ColumnIndex n => g (tagJoin hN ((z₀, p.2.1), p.2.2)))
      (hg.comp hm_map).aemeasurable]
  let F : ColumnIndex n → ℝ≥0∞ := fun p => ‖z p‖ₑ ^ 2 * g (tagJoin hN ((z₀, p.2.1), p.2.2))
  have hF_meas : Measurable F :=
    (((Lp.stronglyMeasurable z).measurable.eNorm.pow_const 2).mul (hg.comp hm_map))
  change ∫⁻ p, F p ∂columnMeasure S n = _
  rw [lintegral_columnMeasure_split hF_meas]
  refine tsum_congr fun k => Finset.sum_congr rfl fun σ _ => lintegral_congr_ae ?_
  filter_upwards [columnSlice_ae z k σ] with q hq
  dsimp only [F]
  rw [← hq, eNorm_sq_eq_ofReal_norm_sq]

theorem fieldEnergy_smearChart_shift (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (c y₀ : Phys) (R : ℝ) :
    WardShell.fieldEnergy (closedBall (0 : Phys) R) (smearChart S G η X (toCoord S y₀)) =
      WardShell.fieldEnergy (closedBall (y₀ - c) R) (smearChart S G η X (toCoord S c)) := by
  have hgrad (v : Phys) :
      gradient (smearChart S G η X (toCoord S y₀)) v =
        gradient (smearChart S G η X (toCoord S c)) ((y₀ - c) + v) := by
    have h1 := smeared_chart_gradient S hG η X (toCoord S y₀) v
    have h2 := smeared_chart_gradient S hG η X (toCoord S c) ((y₀ - c) + v)
    have hcoord : toCoord S y₀ + toCoord S v = toCoord S c + toCoord S ((y₀ - c) + v) := by
      unfold toCoord
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_add, Matrix.mulVec_sub]
      abel
    unfold smearChart
    rw [h1, h2, hcoord]
  unfold WardShell.fieldEnergy
  simp_rw [hgrad]
  have hmp : MeasurePreserving (fun v : Phys => (y₀ - c) + v) volume volume :=
    measurePreserving_add_left volume (y₀ - c)
  have hemb : MeasurableEmbedding (fun v : Phys => (y₀ - c) + v) :=
    (Homeomorph.addLeft (y₀ - c)).measurableEmbedding
  have himg : (fun v : Phys => (y₀ - c) + v) '' closedBall (0 : Phys) R =
      closedBall (y₀ - c) R := by
    ext x
    simp only [mem_image, mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa only [add_sub_cancel_left] using hv
    · intro hx
      exact ⟨x - (y₀ - c), hx, by abel⟩
  rw [← himg]
  exact (hmp.setIntegral_image_emb hemb
    (fun w => ‖gradient (smearChart S G η X (toCoord S c)) w‖ ^ 2)
    (closedBall (0 : Phys) R)).symm

private theorem smearedPotential_single (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (q : ℝ) (z₀ θ : Cell) :
    smearedPotential S G η [(q, z₀)] θ =
      q * smearedPotential S G η [(1, (0 : Cell))] (θ - z₀) := by
  unfold smearedPotential smearedCharge
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero, sub_zero, one_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have hsub : θ - y - z₀ = θ - z₀ - y := by abel
  rw [hsub]
  ring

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
    rw [smearedPotential_single S G η (-1) z, smearedPotential_single S G η (-1) 0]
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

theorem fieldEnergy_measurable_chargeList {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ}
    (hG : IsPeriodicGreen (Λ.supercell l hl) G) (c v₀ : Phys) (R : ℝ) :
    Measurable fun x : SectorConfig (M.q * l ^ 3) =>
      WardShell.fieldEnergy (closedBall v₀ R)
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
        WardShell.fieldEnergy (closedBall v₀ R) (smearChart S G η (chargeList M hl x) p)) =
      fun x : SectorConfig N =>
        ∫ w in closedBall v₀ R,
          ‖neutralField S G η (chargeList M hl x) (toCell (p + toCoord S w))‖ ^ 2 := by
    funext x
    unfold WardShell.fieldEnergy
    refine setIntegral_congr_fun measurableSet_closedBall fun w _ => ?_
    change ‖gradient (fun r => smearedPotential S G η (chargeList M hl x)
      (toCell (p + toCoord S r))) w‖ ^ 2 = _
    rw [smeared_chart_gradient S hG η (chargeList M hl x) p w, norm_neg]
  rw [hEq_int]
  exact (show StronglyMeasurable fun x : SectorConfig N =>
      ∫ w in closedBall v₀ R,
        ‖neutralField S G η (chargeList M hl x) (toCell (p + toCoord S w))‖ ^ 2 from
    hcont_joint.stronglyMeasurable.integral_prod_right').measurable

theorem setIntegral_closedBall_le_sum_of_cover {ι : Type*} [Fintype ι]
    {c₀ : Phys} {R r : ℝ} {v_grid : ι → Phys}
    (hcover : closedBall c₀ R ⊆ ⋃ j : ι, closedBall (v_grid j) r)
    (fg : Phys → ℝ) (hfg_cont : Continuous fg) (hfg_nn : ∀ w, 0 ≤ fg w) :
    (∫ w in closedBall c₀ R, fg w) ≤ ∑ j : ι, ∫ w in closedBall (v_grid j) r, fg w := by
  have hind_int (j : ι) : Integrable ((closedBall (v_grid j) r).indicator fg) volume :=
    (hfg_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (v_grid j) r)).integrable_indicator
      measurableSet_closedBall
  calc (∫ w in closedBall c₀ R, fg w)
      = ∫ w, (closedBall c₀ R).indicator fg w :=
        (integral_indicator measurableSet_closedBall).symm
    _ ≤ ∫ w, ∑ j : ι, (closedBall (v_grid j) r).indicator fg w := by
        refine integral_mono
          ((hfg_cont.continuousOn.integrableOn_compact
            (isCompact_closedBall c₀ R)).integrable_indicator
            measurableSet_closedBall)
          (integrable_finsetSum _ fun j _ => hind_int j) fun w => ?_
        have h1 : (closedBall c₀ R).indicator fg w ≤
            (⋃ j : ι, closedBall (v_grid j) r).indicator fg w :=
          indicator_le_indicator_of_subset hcover hfg_nn w
        refine h1.trans ?_
        by_cases hw : w ∈ ⋃ j : ι, closedBall (v_grid j) r
        · obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hw
          rw [indicator_of_mem hw]
          calc fg w = (closedBall (v_grid j₀) r).indicator fg w :=
                (indicator_of_mem hj₀ fg).symm
            _ ≤ ∑ j : ι, (closedBall (v_grid j) r).indicator fg w :=
                Finset.single_le_sum
                  (fun j _ => indicator_nonneg (fun _ _ => hfg_nn _) w)
                  (Finset.mem_univ j₀)
        · rw [indicator_of_notMem hw]
          exact Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => hfg_nn _) w
    _ = ∑ j : ι, ∫ w in closedBall (v_grid j) r, fg w := by
        rw [integral_finsetSum _ fun j _ => hind_int j]
        exact Finset.sum_congr rfl fun j _ => integral_indicator measurableSet_closedBall

/-- From `JetPatchMomentInputs`, the `4 * b`-ball restored field energy around any `y₀ : Phys` is
uniformly bounded by `(17 ^ 3) * C_fld = 4913 * C_fld` (independent of `b, l, hl, E, c, y₀, z`). -/
theorem patch_four_mul_restoredField_le {Λ : Lattice} {M : NeutralMotif Λ} {η : NeutralSmear}
    {r_η : ℝ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys}
    {b C_mass C_res C_fld : ℝ} {C_cnt : ℕ → ℝ}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hb : 0 < b)
    (hinp : JetPatchMomentInputs M η r_η E c b C_mass C_res C_fld C_cnt z) (y₀ : Phys) :
    (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
          (smearChart (Λ.supercell l hl) E.cell.green η (chargeList M hl x)
            (toCoord (Λ.supercell l hl) y₀)))
        ∂jetTagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
          (cellPoint (Λ.supercell l hl) c) z) ≤
      ENNReal.ofReal (4913 * C_fld) := by
  let S := Λ.supercell l hl
  let N := M.q * l ^ 3
  have hh : 0 < b / 2 := half_pos hb
  have hdiv : (4 * b) / (b / 2) = 8 := by field_simp; ring
  have hm_eq : ⌈(4 * b) / (b / 2)⌉₊ = 8 := by rw [hdiv]; norm_num
  let ι := Fin 3 → Fin (2 * ⌈(4 * b) / (b / 2)⌉₊ + 1)
  have hcard : (Fintype.card ι : ℝ) = 4913 := by
    dsimp [ι]
    rw [hm_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  let v_grid (j : ι) : Phys := (y₀ - c) + budgetGrid (b / 2) ⌈(4 * b) / (b / 2)⌉₊ j
  have hcover : closedBall (y₀ - c) (4 * b) ⊆ ⋃ j : ι, closedBall (v_grid j) b := by
    have hc := closedBall_subset_grid (y₀ - c) (4 * b) hh
    rwa [show 2 * (b / 2) = b by ring] at hc
  have hpt (x : SectorConfig N) :
      WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
          (smearChart S E.cell.green η (chargeList M hl x) (toCoord S y₀)) ≤
        (1 : ℝ) * ∑ j : ι, WardShell.fieldEnergy (closedBall (v_grid j) b)
          (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) := by
    rw [one_mul, fieldEnergy_smearChart_shift S E.cell.green_eq η (chargeList M hl x) c y₀ (4 * b)]
    have hf_cont : Continuous (fun w : Phys =>
        ‖gradient (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) w‖ ^ 2) := by
      have hchart_cont : Continuous fun w : Phys => toCell (toCoord S c + toCoord S w) := by
        have hred : Continuous (toCoord S) :=
          (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
        exact (continuous_pi fun d => (AddCircle.continuous_mk' (1 : ℝ)).comp
          (continuous_apply d)).comp (continuous_const.add hred)
      have hEq : (fun w : Phys =>
            ‖gradient (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) w‖ ^ 2) =
          fun w =>
            ‖neutralField S E.cell.green η (chargeList M hl x)
              (toCell (toCoord S c + toCoord S w))‖ ^ 2 := by
        funext w
        change ‖gradient (fun r => smearedPotential S E.cell.green η (chargeList M hl x)
          (toCell (toCoord S c + toCoord S r))) w‖ ^ 2 = _
        rw [smeared_chart_gradient S E.cell.green_eq η (chargeList M hl x) (toCoord S c) w,
          norm_neg]
      rw [hEq]
      exact ((neutralField_continuous S E.cell.green_eq η _).comp hchart_cont).norm.pow 2
    exact setIntegral_closedBall_le_sum_of_cover hcover
      (fun w => ‖gradient (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) w‖ ^ 2)
      hf_cont (fun _ => sq_nonneg _)
  calc (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
          (smearChart S E.cell.green η (chargeList M hl x) (toCoord S y₀)))
        ∂jetTagConfigLaw S (particles_succ M hl) (cellPoint S c) z)
      ≤ ∫⁻ x, ENNReal.ofReal ((1 : ℝ) * ∑ j : ι,
          WardShell.fieldEnergy (closedBall (v_grid j) b)
            (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)))
        ∂jetTagConfigLaw S (particles_succ M hl) (cellPoint S c) z :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ ≤ ENNReal.ofReal ((1 : ℝ) * ((Fintype.card ι : ℝ) * C_fld)) :=
        lintegral_ofReal_mul_sum_le _ zero_le_one
          (fun j x => WardShell.fieldEnergy (closedBall (v_grid j) b)
            (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)))
          (fun j => fieldEnergy_measurable_chargeList M η hl E.cell.green_eq c (v_grid j) b)
          (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
          (fun j => hinp.patch_restoredField_le (v_grid j))
    _ = ENNReal.ofReal (4913 * C_fld) := by
        rw [hcard, one_mul]

/-- From `JetPatchMomentInputs`, the `p = 4` spectator count moment on `radialCoreBall S y₀ (4 * b)`
is uniformly bounded by `(4913 ^ 4) * C_cnt 4` (independent of `b, l, hl, E, c, y₀, z`). -/
theorem patch_four_mul_count4_le {Λ : Lattice} {M : NeutralMotif Λ} {η : NeutralSmear}
    {r_η : ℝ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys}
    {b C_mass C_res C_fld : ℝ} {C_cnt : ℕ → ℝ}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hb : 0 < b)
    (hinp : JetPatchMomentInputs M η r_η E c b C_mass C_res C_fld C_cnt z) (y₀ : Phys) :
    (∫ w, ((1 + taggedCount (radialCoreBall (Λ.supercell l hl) y₀ (4 * b)) w.2.2 : ℝ) ^ 4) *
        ‖z w‖ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l)) ≤
      (4913 : ℝ) ^ 4 * C_cnt 4 := by
  let S := Λ.supercell l hl
  let n := spectators M l
  have hh : 0 < b / 2 := half_pos hb
  have hdiv : (4 * b) / (b / 2) = 8 := by field_simp; ring
  have hm_eq : ⌈(4 * b) / (b / 2)⌉₊ = 8 := by rw [hdiv]; norm_num
  let ι := Fin 3 → Fin (2 * ⌈(4 * b) / (b / 2)⌉₊ + 1)
  have hcard : (Fintype.card ι : ℝ) = 4913 := by
    dsimp [ι]
    rw [hm_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hcard_pos : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by rw [hcard]; norm_num
  let U_grid (j : ι) : Set Cell :=
    radialCoreBall S (y₀ + budgetGrid (b / 2) ⌈(4 * b) / (b / 2)⌉₊ j) b
  have hcover : radialCoreBall S y₀ (4 * b) ⊆ ⋃ j : ι, U_grid j := by
    have hc := radialCoreBall_subset_grid S y₀ (4 * b) hh
    rwa [show 2 * (b / 2) = b by ring] at hc
  have hpt (q : SectorConfig n) :
      (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 4 ≤
        (4913 : ℝ) ^ 3 * ∑ j : ι, (1 + taggedCount (U_grid j) q) ^ 4 := by
    have h1 : 1 + taggedCount (radialCoreBall S y₀ (4 * b)) q ≤
        ∑ j : ι, (1 + taggedCount (U_grid j) q) := by
      have hcnt := (LocalBudget.taggedCount_mono hcover q).trans
        (LocalBudget.taggedCount_iUnion_le U_grid q)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith
    have hpow4 := pow_le_pow_left₀
      (by linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ (4 * b)) q]) h1 4
    let a (j : ι) : ℝ := 1 + taggedCount (U_grid j) q
    have hcs1 : (∑ j : ι, a j) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j : ι, (a j) ^ 2 := by
      simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    have hcs1_sq : ((∑ j : ι, a j) ^ 2) ^ 2 ≤
        ((Fintype.card ι : ℝ) * ∑ j : ι, (a j) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have hcs2 : (∑ j : ι, (a j) ^ 2) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j : ι, ((a j) ^ 2) ^ 2 := by
      simpa [Finset.card_univ] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => (a j) ^ 2)
    calc (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 4
        ≤ (∑ j : ι, a j) ^ 4 := hpow4
      _ = ((∑ j : ι, a j) ^ 2) ^ 2 := by ring
      _ ≤ (Fintype.card ι : ℝ) ^ 2 * (∑ j : ι, (a j) ^ 2) ^ 2 := by
          simpa only [mul_pow] using hcs1_sq
      _ ≤ (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * ∑ j : ι, ((a j) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = (4913 : ℝ) ^ 3 * ∑ j : ι, (a j) ^ 4 := by
          rw [hcard]
          have h4 : ∀ j : ι, ((a j) ^ 2) ^ 2 = (a j) ^ 4 := fun _ => by ring
          simp_rw [h4]
          ring
  have hz_sq : Integrable (fun w : ColumnIndex n => ‖z w‖ ^ 2) (columnMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)
  have hint_ball (U : Set Cell) (hU : MeasurableSet U) :
      Integrable (fun w : ColumnIndex n => ((1 + taggedCount U w.2.2 : ℝ) ^ 4) * ‖z w‖ ^ 2)
        (columnMeasure S n) := by
    refine hz_sq.bdd_mul (c := (1 + (n : ℝ)) ^ 4)
      ((((measurable_taggedCount hU).comp (measurable_snd.comp measurable_snd)).const_add
        1).pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    have hnn : 0 ≤ 1 + taggedCount U w.2.2 := by
      linarith [LocalBudget.taggedCount_nonneg U w.2.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 4)]
    exact pow_le_pow_left₀ hnn (by linarith [LocalBudget.taggedCount_le_card U w.2.2]) 4
  calc (∫ w, ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) w.2.2 : ℝ) ^ 4) * ‖z w‖ ^ 2
        ∂columnMeasure S n)
      ≤ ∫ w, ((4913 : ℝ) ^ 3 * ∑ j : ι, (1 + taggedCount (U_grid j) w.2.2) ^ 4) * ‖z w‖ ^ 2
          ∂columnMeasure S n := by
        have hrhs_int : Integrable
            (fun w : ColumnIndex n =>
              ((4913 : ℝ) ^ 3 * ∑ j : ι, (1 + taggedCount (U_grid j) w.2.2) ^ 4) * ‖z w‖ ^ 2)
            (columnMeasure S n) :=
          ((integrable_finsetSum _ fun j _ =>
            hint_ball _ (measurableSet_radialCoreBall S _ b)).const_mul ((4913 : ℝ) ^ 3)).congr
            (ae_of_all _ fun w => by
              dsimp only
              rw [mul_assoc, Finset.sum_mul])
        exact integral_mono (hint_ball _ (measurableSet_radialCoreBall S y₀ (4 * b))) hrhs_int
          fun w => mul_le_mul_of_nonneg_right (hpt w.2.2) (sq_nonneg _)
    _ = (4913 : ℝ) ^ 3 * ∑ j : ι,
          ∫ w, ((1 + taggedCount (U_grid j) w.2.2 : ℝ) ^ 4) * ‖z w‖ ^ 2 ∂columnMeasure S n := by
        have hpull : (fun w : ColumnIndex n =>
              ((4913 : ℝ) ^ 3 * ∑ j : ι, (1 + taggedCount (U_grid j) w.2.2) ^ 4) * ‖z w‖ ^ 2) =
            fun w : ColumnIndex n =>
              (4913 : ℝ) ^ 3 * ∑ j : ι, ((1 + taggedCount (U_grid j) w.2.2) ^ 4 * ‖z w‖ ^ 2) := by
          funext w
          rw [mul_assoc, Finset.sum_mul]
        rw [hpull, integral_const_mul,
          integral_finsetSum _ fun j _ => hint_ball _ (measurableSet_radialCoreBall S _ b)]
    _ ≤ (4913 : ℝ) ^ 3 * ∑ _j : ι, C_cnt 4 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ =>
            hinp.patch_count_moment_le 4 (y₀ + budgetGrid (b / 2) ⌈(4 * b) / (b / 2)⌉₊ j))
          (by positivity)
    _ = (4913 : ℝ) ^ 4 * C_cnt 4 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        ring

/-! ## 2. Shifted packet-avoiding collar-strip selectors and dyadic `(2 : ℝ) ^ j` IMS -/

def stripWidth (b : ℝ) (J : ℕ) : ℝ :=
  b / (64 * (J : ℝ))

def stripRadius (lo b : ℝ) {J : ℕ} (m : Fin J) : ℝ :=
  lo + (4 * (m.val : ℝ) + 2) * stripWidth b J

theorem stripWidth_pos {b : ℝ} {J : ℕ} (hb : 0 < b) (hJ : 0 < J) :
    0 < stripWidth b J := by
  unfold stripWidth
  positivity

theorem stripRadius_bounds {lo b : ℝ} {J : ℕ} (hb : 0 < b)
    (hlo1 : b ≤ lo) (hlo2 : lo + b / 4 ≤ (7 / 4 : ℝ) * b) (m : Fin J) :
    b ≤ stripRadius lo b m ∧
      stripRadius lo b m + stripWidth b J ≤ lo + b / 4 ∧
      stripRadius lo b m + stripWidth b J ≤ (7 / 4 : ℝ) * b ∧
      stripWidth b J < stripRadius lo b m ∧
      lo ≤ stripRadius lo b m - stripWidth b J := by
  have hJ : 0 < J := Nat.zero_lt_of_lt m.isLt
  have hw := stripWidth_pos hb hJ
  have hm_le : (m.val : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast m.isLt
  have hmass : 16 * (J : ℝ) * stripWidth b J = b / 4 := by
    unfold stripWidth
    have hJr : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
    field_simp [hJr]
    ring
  unfold stripRadius
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (Nat.cast_nonneg m.val) hw.le]
  · nlinarith [mul_le_mul_of_nonneg_right hm_le hw.le]
  · nlinarith [mul_le_mul_of_nonneg_right hm_le hw.le]
  · nlinarith [mul_nonneg (Nat.cast_nonneg m.val) hw.le]
  · nlinarith [mul_nonneg (Nat.cast_nonneg m.val) hw.le]

private theorem disjoint_strip_intervals {lo b : ℝ} {J : ℕ} (hb : 0 < b)
    {m₁ m₂ : Fin J} {t : ℝ}
    (h₁ : |t - stripRadius lo b m₁| < stripWidth b J)
    (h₂ : |t - stripRadius lo b m₂| < stripWidth b J) : m₁ = m₂ := by
  have hw := stripWidth_pos hb (Nat.zero_lt_of_lt m₁.isLt)
  obtain ⟨h₁a, h₁b⟩ := abs_lt.mp h₁
  obtain ⟨h₂a, h₂b⟩ := abs_lt.mp h₂
  unfold stripRadius at *
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (m₁.val : ℝ) + 1 ≤ (m₂.val : ℝ) := by exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_right h' hw.le, h₁b, h₂a, hw]
  · have h' : (m₂.val : ℝ) + 1 ≤ (m₁.val : ℝ) := by exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_right h' hw.le, h₂b, h₁a, hw]

private def stripBump (S : Lattice) (y₀ : Phys) {lo b : ℝ} (hb : 0 < b)
    (hlo1 : b ≤ lo) (hlo2 : lo + b / 4 ≤ (7 / 4 : ℝ) * b) {J : ℕ} (m : Fin J) :
    WardPilot.Profile S :=
  bumpProfile S y₀ (stripWidth_pos hb (Nat.zero_lt_of_lt m.isLt))
    (stripRadius_bounds hb hlo1 hlo2 m).2.2.2.1

private def stripHole (S : Lattice) (y₀ : Phys) {lo b : ℝ} (hb : 0 < b)
    (hlo1 : b ≤ lo) (hlo2 : lo + b / 4 ≤ (7 / 4 : ℝ) * b) {J : ℕ} (m : Fin J) :
    WardPilot.Profile S :=
  excise (stripBump S y₀ hb hlo1 hlo2 m)

private theorem stripHole_zero_on_collar (S : Lattice) (y₀ : Phys) {lo b : ℝ} (hb : 0 < b)
    (hlo1 : b ≤ lo) (hlo2 : lo + b / 4 ≤ (7 / 4 : ℝ) * b)
    (L : Cell → Phys) (hleft : ∀ x ∈ closedBall y₀ (4 * b), L (greenProjection S x) = x)
    {J : ℕ} (m : Fin J) {pos : Phys}
    (hcol : |‖pos - y₀‖ - stripRadius lo b m| ≤ stripWidth b J / 2) :
    (stripHole S y₀ hb hlo1 hlo2 m).val (S.lift id pos) = 0 := by
  have hbounds := stripRadius_bounds hb hlo1 hlo2 m
  have hw := stripWidth_pos hb (Nat.zero_lt_of_lt m.isLt)
  have hpos_in : pos ∈ closedBall y₀ (4 * b) := by
    rw [mem_closedBall, dist_eq_norm]
    linarith [(abs_le.mp hcol).2, hbounds.2.2.1]
  have hch := (bumpProfile_chart S y₀ hw hbounds.2.2.2.1
    (by linarith [hbounds.2.2.1] : stripRadius lo b m + stripWidth b J ≤ 4 * b)
    L hleft (greenProjection S pos) 0).1
  have hec : (stripBump S y₀ hb hlo1 hlo2 m).val (greenProjection S pos) = 1 := by
    unfold stripBump
    rw [hch, indicator_of_mem (mem_image_of_mem _ hpos_in), hleft pos hpos_in]
    exact annulusBump_core y₀ hw hcol
  change 1 - (stripBump S y₀ hb hlo1 hlo2 m).val (greenProjection S pos) *
    (stripBump S y₀ hb hlo1 hlo2 m).val (greenProjection S pos) = 0
  rw [hec]
  norm_num

private theorem stripHole_deficit (S : Lattice) (y₀ : Phys) {lo b : ℝ} (hb : 0 < b)
    (hlo1 : b ≤ lo) (hlo2 : lo + b / 4 ≤ (7 / 4 : ℝ) * b)
    (L : Cell → Phys) (hleft : ∀ x ∈ closedBall y₀ (4 * b), L (greenProjection S x) = x)
    (J : ℕ) (θ : Cell) :
    (∑ m : Fin J, (1 - ((stripHole S y₀ hb hlo1 hlo2 m).val θ) ^ 2)) ≤
      (physicalCountProfile S y₀ (show 0 < 2 * b by positivity)).val θ := by
  classical
  have hb2 : 0 < 2 * b := by positivity
  have hleft' : ∀ x ∈ closedBall y₀ (2 * (2 * b)), L (greenProjection S x) = x := by
    simpa only [show 2 * (2 * b) = 4 * b by ring] using hleft
  let V := greenProjection S '' closedBall y₀ (2 * (2 * b))
  let H := stripHole S y₀ hb hlo1 hlo2 (J := J)
  let P := stripBump S y₀ hb hlo1 hlo2 (J := J)
  have hC := (countProfile_chart S y₀ hb2 L hleft' θ 0).1
  have hloc (m : Fin J) :
      (P m).val θ = V.indicator
        (fun t => annulusBump y₀ (stripRadius lo b m) (stripWidth b J) (L t)) θ := by
    have hbounds := stripRadius_bounds hb hlo1 hlo2 m
    have hw := stripWidth_pos hb (Nat.zero_lt_of_lt m.isLt)
    exact (bumpProfile_chart S y₀ hw hbounds.2.2.2.1
      (by linarith [hbounds.2.2.1] : stripRadius lo b m + stripWidth b J ≤ 2 * (2 * b))
      L hleft' θ 0).1
  have hzero (m : Fin J) (h : (P m).val θ = 0) : 1 - ((H m).val θ) ^ 2 = 0 := by
    change 1 - (1 - (P m).val θ * (P m).val θ) ^ 2 = 0
    simp [h]
  change (∑ m : Fin J, (1 - ((H m).val θ) ^ 2)) ≤ _
  rw [hC]
  by_cases hinside : θ ∈ V
  · rw [indicator_of_mem hinside]
    have hact (m : Fin J) (hh : (P m).val θ ≠ 0) :
        |‖L θ - y₀‖ - stripRadius lo b m| < stripWidth b J := by
      apply lt_of_not_ge
      intro hge
      exact hh ((hloc m).trans (by
        rw [indicator_of_mem hinside]
        exact annulusBump_zero y₀ (stripWidth_pos hb (Nat.zero_lt_of_lt m.isLt)) hge))
    by_cases hex : ∃ m : Fin J, (P m).val θ ≠ 0
    · obtain ⟨m₀, hm₀⟩ := hex
      rw [Finset.sum_eq_single m₀]
      · have hm_act := hact m₀ hm₀
        have hd : L θ ∈ closedBall y₀ (2 * b) := by
          rw [mem_closedBall, dist_eq_norm]
          linarith [(abs_lt.mp hm_act).2, (stripRadius_bounds hb hlo1 hlo2 m₀).2.2.1]
        rw [ballCount_plateau y₀ hb2 hd]
        nlinarith [sq_nonneg ((H m₀).val θ)]
      · intro m _ hmm₀
        apply hzero
        by_contra hne
        exact hmm₀ (disjoint_strip_intervals hb (hact m hne) (hact m₀ hm₀))
      · simp
    · push Not at hex
      simp only [fun m => hzero m (hex m), Finset.sum_const_zero]
      exact (ballCount_range y₀ (2 * b) (L θ)).1
  · rw [indicator_of_notMem hinside]
    have he (m : Fin J) : (P m).val θ = 0 := by rw [hloc, indicator_of_notMem hinside]
    simp only [fun m => hzero m (he m), Finset.sum_const_zero, le_refl]

private theorem stripHole_grad_bounds :
    ∃ C_sh : ℝ, 0 ≤ C_sh ∧
      ∀ (S : Lattice) (y₀ : Phys) {lo b : ℝ} (hb : 0 < b)
        (hlo1 : b ≤ lo) (hlo2 : lo + b / 4 ≤ (7 / 4 : ℝ) * b),
        4 * b < greenInjectivityRadius S →
        ∀ {J : ℕ} (m : Fin J) (θ : Cell),
          let H := stripHole S y₀ hb hlo1 hlo2 m
          0 ≤ H.val θ ∧ H.val θ ≤ 1 ∧
            (∑ a : Fin 3, (H.d a θ) ^ 2) ≤
              (C_sh / b ^ 2) * (J : ℝ) ^ 2 * (1 - (H.val θ) ^ 2) := by
  obtain ⟨C, hC, hcost⟩ := shell_cost
  refine ⟨4096 * C, by positivity, ?_⟩
  intro S y₀ lo b hb hlo1 hlo2 hfit J m θ H
  obtain ⟨_, L, _, hleft, _⟩ := BlobBudget.windowGate_lift S y₀ (by positivity : 0 ≤ 4 * b) hfit
  have hJ : 0 < J := Nat.zero_lt_of_lt m.isLt
  have hw := stripWidth_pos hb hJ
  have hbounds := stripRadius_bounds hb hlo1 hlo2 m
  obtain ⟨h0, h1, hder⟩ := hcost S y₀ hw hbounds.2.2.2.1
    (by linarith [hbounds.2.2.1] : stripRadius lo b m + stripWidth b J ≤ 4 * b) L hleft θ
  refine ⟨h0, h1, ?_⟩
  change (∑ a : Fin 3, (stripWidth b J * H.d a θ) ^ 2) ≤ C * (1 - (H.val θ) ^ 2) at hder
  simp only [mul_pow, ← Finset.mul_sum] at hder
  have hJr : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  calc (∑ a : Fin 3, (H.d a θ) ^ 2)
      ≤ C * (1 - (H.val θ) ^ 2) / (stripWidth b J) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hw)).2 (by linarith)
    _ = (4096 * C / b ^ 2) * (J : ℝ) ^ 2 * (1 - (H.val θ) ^ 2) := by
        unfold stripWidth
        field_simp [hb.ne', hJr.ne']
        ring

private theorem dyadic_weighted_raw_lower {n : ℕ} {k : ℝ} (hk : 0 ≤ k) (hn : k ≤ n)
    (h : ShellSelection.Index n → Fin n → ℝ)
    (hbox : ∀ α l, 0 ≤ h α l ∧ h α l ≤ 1)
    (hspoiled : ∀ j : ShellSelection.Window n,
      (∑ l : Fin n, ∑ m : Fin (ShellSelection.shellCount j.val), (1 - h ⟨j, m⟩ l ^ 2)) ≤ k) :
    (1 + k) / 8 ≤ ∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (ShellSelection.raw k h α) ^ 2 := by
  classical
  obtain ⟨j0, h1⟩ := shellGate_covers hk
  have hpad : padded j0 k := by
    by_contra h'
    rw [shellGate_off h'] at h1
    norm_num at h1
  have hjs : (2 : ℝ) ^ j0 ≤ ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [hpad.1]
  have hjNat : 2 ^ j0 ≤ 2 * n + 2 := by exact_mod_cast hjs
  let j : ShellSelection.Window n :=
    ⟨j0, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hjNat)⟩
  let J := ShellSelection.shellCount j.val
  have hJpos : 0 < (J : ℝ) := by exact_mod_cast ShellSelection.shellCount_pos j.val
  have hJsize : k ≤ (J : ℝ) / 2 := by
    change k ≤ (ShellSelection.shellCount j0 : ℝ) / 2
    simp only [ShellSelection.shellCount, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    linarith [hpad.2]
  have h1_sub (m : Fin J) :
      1 - (∏ l : Fin n, h ⟨j, m⟩ l) ^ 2 ≤ ∑ l : Fin n, (1 - h ⟨j, m⟩ l ^ 2) := by
    rw [← Finset.prod_pow]
    exact ShellSelection.one_sub_product_le _ _ fun l =>
      ⟨sq_nonneg _, pow_le_one₀ (hbox _ l).1 (hbox _ l).2⟩
  have hpp : (J : ℝ) - (∑ m : Fin J, (∏ l : Fin n, h ⟨j, m⟩ l) ^ 2) ≤ k := by
    calc (J : ℝ) - (∑ m : Fin J, (∏ l : Fin n, h ⟨j, m⟩ l) ^ 2)
        = ∑ m : Fin J, (1 - (∏ l : Fin n, h ⟨j, m⟩ l) ^ 2) := by simp [Finset.sum_sub_distrib]
      _ ≤ ∑ l : Fin n, ∑ m : Fin J, (1 - h ⟨j, m⟩ l ^ 2) :=
          (Finset.sum_le_sum fun m _ => h1_sub m).trans (Finset.sum_comm ..).le
      _ ≤ k := hspoiled j
  have heach (m : Fin J) :
      (ShellSelection.raw k h ⟨j, m⟩) ^ 2 = (∏ l : Fin n, h ⟨j, m⟩ l) ^ 2 / (J : ℝ) := by
    simp only [ShellSelection.raw, show shellGate j.val k = 1 from h1, one_mul, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    rfl
  have hhalf : (1 / 2 : ℝ) ≤ ∑ m : Fin J, (ShellSelection.raw k h ⟨j, m⟩) ^ 2 := by
    simp_rw [heach]
    rw [← Finset.sum_div, le_div_iff₀ hJpos]
    linarith
  have hpow_ge : (1 + k) / 4 ≤ (2 : ℝ) ^ j.val := by
    change (1 + k) / 4 ≤ (2 : ℝ) ^ j0
    linarith [hpad.2]
  rw [Fintype.sum_sigma]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j' : ShellSelection.Window n =>
      ∑ m : Fin (ShellSelection.shellCount j'.val),
        (2 : ℝ) ^ j'.val * (ShellSelection.raw k h ⟨j', m⟩) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ j))
  rw [← Finset.mul_sum]
  calc (1 + k) / 8 = ((1 + k) / 4) * (1 / 2 : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ j.val * ∑ m : Fin J, (ShellSelection.raw k h ⟨j, m⟩) ^ 2 :=
        mul_le_mul hpow_ge hhalf (by norm_num) (by positivity)

private theorem dyadic_weighted_raw_sum_le {n : ℕ} {k : ℝ} (hk : 0 ≤ k)
    (h : ShellSelection.Index n → Fin n → ℝ)
    (hbox : ∀ α l, 0 ≤ h α l ∧ h α l ≤ 1) :
    (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (ShellSelection.raw k h α) ^ 2) ≤
      10 * (1 + k) := by
  classical
  have hlevel (j : ShellSelection.Window n) :
      (∑ m : Fin (ShellSelection.shellCount j.val),
        (2 : ℝ) ^ j.val * (ShellSelection.raw k h ⟨j, m⟩) ^ 2) ≤
      2 * (1 + k) * (if padded j.val k then (1 : ℝ) else 0) := by
    by_cases hpad : padded j.val k
    · simp only [hpad, ↓reduceIte, mul_one]
      let J := ShellSelection.shellCount j.val
      have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast ShellSelection.shellCount_pos j.val
      have hraw_le (m : Fin J) : (ShellSelection.raw k h ⟨j, m⟩) ^ 2 ≤ 1 / (J : ℝ) := by
        unfold ShellSelection.raw
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        refine div_le_div_of_nonneg_right ?_ hJpos.le
        have hg := shellProfile_range ((1 + k) / (2 : ℝ) ^ j.val)
        have hp0 : 0 ≤ ∏ l : Fin n, h ⟨j, m⟩ l := Finset.prod_nonneg fun l _ => (hbox _ l).1
        have hp1 : ∏ l : Fin n, h ⟨j, m⟩ l ≤ 1 :=
          Finset.prod_le_one₀ (fun l _ => (hbox _ l).1) (fun l _ => (hbox _ l).2)
        have hmul1 : shellGate j.val k * (∏ l : Fin n, h ⟨j, m⟩ l) ≤ 1 :=
          (mul_le_of_le_one_right hg.1 hp1).trans hg.2
        have hmul0 : 0 ≤ shellGate j.val k * (∏ l : Fin n, h ⟨j, m⟩ l) := mul_nonneg hg.1 hp0
        exact pow_le_one₀ hmul0 hmul1
      rw [← Finset.mul_sum]
      have hsum_m : (∑ m : Fin J, (ShellSelection.raw k h ⟨j, m⟩) ^ 2) ≤ 1 := by
        calc (∑ m : Fin J, (ShellSelection.raw k h ⟨j, m⟩) ^ 2)
            ≤ ∑ _m : Fin J, (1 / (J : ℝ)) := Finset.sum_le_sum fun m _ => hraw_le m
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hJpos.ne']
      have h2j : (2 : ℝ) ^ j.val ≤ 2 * (1 + k) := by linarith [hpad.1]
      calc (2 : ℝ) ^ j.val * (∑ m : Fin J, (ShellSelection.raw k h ⟨j, m⟩) ^ 2)
          ≤ (2 : ℝ) ^ j.val * 1 := mul_le_mul_of_nonneg_left hsum_m (by positivity)
        _ ≤ 2 * (1 + k) := by linarith
    · simp only [hpad, ↓reduceIte, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun m _ => ?_)
      simp [ShellSelection.raw, shellGate_off hpad]
  have hov : (∑ j : ShellSelection.Window n, (if padded j.val k then (1 : ℝ) else 0)) ≤ 5 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if padded j k then (1 : ℝ) else 0)]
    exact padded_sum_le hk _
  rw [Fintype.sum_sigma]
  refine (Finset.sum_le_sum fun j _ => hlevel j).trans ?_
  rw [← Finset.mul_sum]
  nlinarith

private theorem dyadic_weighted_raw_ims :
    ∃ C_dims : ℝ, 0 ≤ C_dims ∧
      ∀ {n : ℕ} {k : ℝ}, 0 ≤ k →
        ∀ (h : ShellSelection.Index n → Fin n → ℝ)
          (dk : Fin n → Fin 3 → ℝ)
          (dh : ShellSelection.Index n → Fin n → Fin 3 → ℝ),
          (∀ α l, 0 ≤ h α l ∧ h α l ≤ 1) →
          ∀ {U D : ℝ}, 0 ≤ U → 0 ≤ D →
            (∑ l : Fin n, ∑ a : Fin 3, (dk l a) ^ 2 ≤ U) →
            (∀ α l, ∑ a : Fin 3, (dh α l a) ^ 2 ≤
              D * (ShellSelection.shellCount α.1.val : ℝ) ^ 2 * (1 - (h α l) ^ 2)) →
            (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
              ∑ l : Fin n, ∑ a : Fin 3, (ShellSelection.rawD k h dk dh α l a) ^ 2) ≤
              C_dims * (U + D * (1 + k) ^ 3) := by
  classical
  obtain ⟨B, hB, hder⟩ := shellGate_derivatives
  refine ⟨10 * (B ^ 2 + 512), by positivity, ?_⟩
  intro n k hk h dk dh hbox U D hU hD hud hhd
  let E_bnd : ℝ := B ^ 2 * U + 512 * (D * (1 + k) ^ 3)
  have hE_nn : 0 ≤ E_bnd := by dsimp [E_bnd]; positivity
  have hlevel (j : ShellSelection.Window n) :
      (∑ m : Fin (ShellSelection.shellCount j.val),
        (2 : ℝ) ^ j.val * ∑ l : Fin n, ∑ a : Fin 3,
          (ShellSelection.rawD k h dk dh ⟨j, m⟩ l a) ^ 2) ≤
        2 * E_bnd * (if padded j.val k then (1 : ℝ) else 0) := by
    let J : ℝ := ShellSelection.shellCount j.val
    have hJ : 0 < J := by dsimp [J]; exact_mod_cast ShellSelection.shellCount_pos j.val
    let g := shellGate j.val k
    let dg := deriv (shellGate j.val) k
    have heach (m : Fin (ShellSelection.shellCount j.val)) :
        (∑ l : Fin n, ∑ a : Fin 3, (ShellSelection.rawD k h dk dh ⟨j, m⟩ l a) ^ 2) ≤
          (2 / J) * (dg ^ 2 * U + g ^ 2 * (D * J ^ 2)) := by
      let α : ShellSelection.Index n := ⟨j, m⟩
      let p := ∏ u : Fin n, h α u
      have hp0 : 0 ≤ p := Finset.prod_nonneg fun u _ => (hbox α u).1
      have hp1 : p ≤ 1 := Finset.prod_le_one₀ (fun u _ => (hbox α u).1) (fun u _ => (hbox α u).2)
      have hpe := ShellSelection.productD_energy (h α) (dh α) (hbox α)
        (mul_nonneg hD (sq_nonneg J)) (hhd α)
      have hpt (l : Fin n) (a : Fin 3) :
          (ShellSelection.rawD k h dk dh α l a) ^ 2 ≤
            (2 / J) * ((dg * p) ^ 2 * (dk l a) ^ 2 +
              g ^ 2 * (ShellSelection.productD (h α) (dh α) l a) ^ 2) := by
        unfold ShellSelection.rawD
        rw [div_pow, Real.sq_sqrt hJ.le]
        have hpos := sq_nonneg ((dg * p) * dk l a - g * ShellSelection.productD (h α) (dh α) l a)
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hJ]
        nlinarith only [hpos]
      calc (∑ l : Fin n, ∑ a : Fin 3, (ShellSelection.rawD k h dk dh α l a) ^ 2)
          ≤ ∑ l : Fin n, ∑ a : Fin 3,
              (2 / J) * ((dg * p) ^ 2 * (dk l a) ^ 2 +
                g ^ 2 * (ShellSelection.productD (h α) (dh α) l a) ^ 2) :=
            Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => hpt l a
        _ = (2 / J) * ((dg * p) ^ 2 * (∑ l : Fin n, ∑ a : Fin 3, (dk l a) ^ 2) +
              g ^ 2 * (∑ l : Fin n, ∑ a : Fin 3,
                (ShellSelection.productD (h α) (dh α) l a) ^ 2)) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (2 / J) * (dg ^ 2 * U + g ^ 2 * (D * J ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hpe (sq_nonneg g))
            rw [mul_pow]
            have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
            calc (dg ^ 2 * p ^ 2) * (∑ l : Fin n, ∑ a : Fin 3, (dk l a) ^ 2)
                ≤ (dg ^ 2 * p ^ 2) * U :=
                  mul_le_mul_of_nonneg_left hud (mul_nonneg (sq_nonneg dg) (sq_nonneg p))
              _ ≤ dg ^ 2 * U := by
                  nlinarith [mul_nonneg (sq_nonneg dg) hU]
    have hsum_m :
        (∑ m : Fin (ShellSelection.shellCount j.val),
          ∑ l : Fin n, ∑ a : Fin 3, (ShellSelection.rawD k h dk dh ⟨j, m⟩ l a) ^ 2) ≤
          2 * (dg ^ 2 * U + g ^ 2 * (D * J ^ 2)) := by
      refine (Finset.sum_le_sum fun m _ => heach m).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change J * ((2 / J) * (dg ^ 2 * U + g ^ 2 * (D * J ^ 2))) ≤ _
      exact le_of_eq (by field_simp [hJ.ne'])
    rw [← Finset.mul_sum]
    have hdd := (hder j.val k).1
    by_cases hpad : padded j.val k
    · simp only [hpad, ↓reduceIte, mul_one] at hdd ⊢
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j.val := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j.val := by positivity
      have hd_sq : (2 : ℝ) ^ j.val * dg ^ 2 ≤ B ^ 2 := by
        have h1 : |dg| ≤ B / (2 : ℝ) ^ j.val := hdd
        have h2 : dg ^ 2 ≤ (B / (2 : ℝ) ^ j.val) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc (2 : ℝ) ^ j.val * dg ^ 2
            ≤ (2 : ℝ) ^ j.val * (B ^ 2 / ((2 : ℝ) ^ j.val) ^ 2) := by
              rw [div_pow] at h2
              exact mul_le_mul_of_nonneg_left h2 hpow_pos.le
          _ = B ^ 2 / (2 : ℝ) ^ j.val := by field_simp [hpow_pos.ne']
          _ ≤ B ^ 2 := div_le_self (sq_nonneg B) hpow_ge1
      have hg2 : g ^ 2 ≤ 1 := pow_le_one₀
        (shellProfile_range ((1 + k) / (2 : ℝ) ^ j.val)).1
        (shellProfile_range ((1 + k) / (2 : ℝ) ^ j.val)).2
      have hJ_le : J ≤ 16 * (1 + k) := by
        dsimp only [J]
        simp only [ShellSelection.shellCount, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        linarith [hpad.1]
      have hJ2_le : J ^ 2 ≤ 256 * (1 + k) ^ 2 := by
        have := pow_le_pow_left₀ hJ.le hJ_le 2
        nlinarith only [this]
      have h2j_le : (2 : ℝ) ^ j.val ≤ 2 * (1 + k) := by linarith [hpad.1]
      have hterm2 : (2 : ℝ) ^ j.val * (g ^ 2 * (D * J ^ 2)) ≤ 512 * (D * (1 + k) ^ 3) := by
        have h1 : g ^ 2 * (D * J ^ 2) ≤ 256 * (D * (1 + k) ^ 2) := by
          calc g ^ 2 * (D * J ^ 2)
              ≤ 1 * (D * J ^ 2) := mul_le_mul_of_nonneg_right hg2 (mul_nonneg hD (sq_nonneg J))
            _ ≤ 256 * (D * (1 + k) ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left hJ2_le hD]
        calc (2 : ℝ) ^ j.val * (g ^ 2 * (D * J ^ 2))
            ≤ (2 * (1 + k)) * (256 * (D * (1 + k) ^ 2)) :=
              mul_le_mul h2j_le h1 (mul_nonneg (sq_nonneg g) (mul_nonneg hD (sq_nonneg J)))
                (by linarith)
          _ = 512 * (D * (1 + k) ^ 3) := by ring
      calc (2 : ℝ) ^ j.val *
            (∑ m : Fin (ShellSelection.shellCount j.val),
              ∑ l : Fin n, ∑ a : Fin 3, (ShellSelection.rawD k h dk dh ⟨j, m⟩ l a) ^ 2)
          ≤ (2 : ℝ) ^ j.val * (2 * (dg ^ 2 * U + g ^ 2 * (D * J ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_m hpow_pos.le
        _ = 2 * (((2 : ℝ) ^ j.val * dg ^ 2) * U + (2 : ℝ) ^ j.val * (g ^ 2 * (D * J ^ 2))) := by
            ring
        _ ≤ 2 * E_bnd := by
            dsimp only [E_bnd]
            nlinarith [mul_le_mul_of_nonneg_right hd_sq hU, hterm2]
    · simp only [hpad, ↓reduceIte, mul_zero] at hdd ⊢
      have hdz : dg = 0 := abs_nonpos_iff.mp hdd
      have hgz : g = 0 := shellGate_off hpad
      refine (mul_le_mul_of_nonneg_left hsum_m (by positivity)).trans ?_
      simp [hdz, hgz]
  have hov : (∑ j : ShellSelection.Window n, (if padded j.val k then (1 : ℝ) else 0)) ≤ 5 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if padded j k then (1 : ℝ) else 0)]
    exact padded_sum_le hk _
  rw [Fintype.sum_sigma]
  refine (Finset.sum_le_sum fun j _ => hlevel j).trans ?_
  rw [← Finset.mul_sum]
  have hov' := mul_le_mul_of_nonneg_left hov (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE_nn)
  dsimp only [E_bnd] at hov'
  nlinarith [hov', mul_nonneg (sq_nonneg B) (mul_nonneg hD (pow_nonneg (by linarith : 0 ≤ 1 + k) 3)),
    hU]

/-! ## 3. Empty-hole antisymmetric packet reinsertion transfer (`N = n + 1`) -/

private theorem insertMode_tail_gradient {S : Lattice} {n : ℕ}
    (f : OneMode S) (hf : sectorMemH2 S (oneElectron S f))
    (u : SpaceSpinL2 S n) (hu : sectorMemH2 S u) (i : Fin n) (d : Fin 3) :
    hardySectorGradient S (insertMode S n f u) i.succ d =
      insertMode S n f (hardySectorGradient S u i d) := by
  obtain ⟨hΨ, _⟩ := insertMode_graph S f hf u hu
  apply sector_ext_coeff S
  intro s k
  rw [sectorCoeff_hardySectorGradient S _ hΨ.memH1,
    insertMode_coeff, insertMode_coeff,
    sectorCoeff_hardySectorGradient S _ hu.memH1]
  dsimp only [sectorGradFactor, Function.comp_apply]
  ring

private theorem radialCoreBall_displace_mem {S : Lattice} {c : Phys} {r₁ r₂ t : ℝ}
    (hθ : θ ∈ radialCoreBall S c r₁) (ht : |t| ≤ r₂) (d : Fin 3) :
    toCell (toCoord S (t • EuclideanSpace.single d (1 : ℝ))) + θ ∈
      radialCoreBall S c (r₁ + r₂) := by
  obtain ⟨v, hv, rfl⟩ := hθ
  refine ⟨v + t • EuclideanSpace.single d (1 : ℝ), ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hv ⊢
    calc ‖v + t • EuclideanSpace.single d (1 : ℝ) - c‖
        = ‖(v - c) + t • EuclideanSpace.single d (1 : ℝ)‖ := by congr 1; abel
      _ ≤ ‖v - c‖ + ‖t • EuclideanSpace.single d (1 : ℝ)‖ := norm_add_le _ _
      _ ≤ r₁ + r₂ := by
          rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
          linarith
  · change toCell (toCoord S (v + t • EuclideanSpace.single d (1 : ℝ))) =
      toCell (toCoord S (t • EuclideanSpace.single d (1 : ℝ))) + toCell (toCoord S v)
    have hlin : toCoord S (v + t • EuclideanSpace.single d (1 : ℝ)) =
        toCoord S (t • EuclideanSpace.single d (1 : ℝ)) + toCoord S v := by
      unfold toCoord
      rw [WithLp.ofLp_add, Matrix.mulVec_add, add_comm]
    rw [hlin]
    funext m
    exact AddCircle.coe_add _ _ _

theorem shellPacketCore_subset_radialCoreBall {S : Lattice} {c : Phys} {r : ℝ}
    {A : Set Phys} (hA : A ⊆ ball (0 : Phys) r) {spin : Fin 2} {p : Cell × Fin 2}
    (hp : p ∈ shellPacketCore S (cellPoint S c) spin A) :
    p.1 ∈ radialCoreBall S c r := by
  obtain ⟨_, v, hvA, hv_eq⟩ := hp
  have hv_ball := hA hvA
  rw [mem_ball_zero_iff] at hv_ball
  refine ⟨c - v, ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hv_ball.le
  · change greenProjection S (c - v) = p.1
    rw [PhysicalBoundary.greenProjection_sub]
    change cellPoint S c - greenProjection S v = p.1
    rw [hv_eq]
    abel

/-- Symmetric bounded potential transfer under empty-hole packet reinsertion: if `W` is measurable,
nonnegative, bounded, and permutation-invariant on `SectorConfig (n + 1)`, then
`∫ W ‖P (f ⊗ u)‖ ^ 2 = (n + 1)⁻¹ ∫ W ‖f ⊗ u‖ ^ 2`. -/
private theorem symmetric_weight_projection_eq {S : Lattice} {n : ℕ}
    (f : OneMode S) (u : SpaceSpinL2 S n) (huF : u ∈ FermionSpace S n)
    (C_core : Set (Cell × Fin 2))
    (hfC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C_core → f p = 0)
    (huC : ∀ᵐ q ∂fermionConfigMeasure S n, (∃ j, q j ∈ C_core) → u q = 0)
    (W : SectorConfig (n + 1) → ℝ) (hW_meas : Measurable W)
    {B_W : ℝ} (_hB_nn : 0 ≤ B_W) (hW_bdd : ∀ x, |W x| ≤ B_W)
    (hW_perm : ∀ (σ : Equiv.Perm (Fin (n + 1))) x, W (x ∘ σ) = W x) :
    let Ψ := insertMode S n f u
    let Φ := (((FermionSpace S (n + 1)).orthogonalProjectionOnto Ψ :
      FermionSpace S (n + 1)) : SpaceSpinL2 S (n + 1))
    (∫ x, W x * ‖Φ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1)) =
      ((n : ℝ) + 1)⁻¹ * ∫ x, W x * ‖Ψ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1) := by
  intro Ψ Φ
  let P := (FermionSpace S (n + 1)).orthogonalProjectionOnto
  let Z : SpaceSpinL2 S (n + 1) := weightMul S W hW_meas B_W hW_bdd Ψ
  have hZ_ae : Z =ᵐ[fermionConfigMeasure S (n + 1)] fun x => (W x : ℂ) * Ψ x :=
    weightMul_ae S W hW_meas B_W hW_bdd Ψ
  have hPZ_ae : ((P Z : FermionSpace S (n + 1)) : SpaceSpinL2 S (n + 1)) =ᵐ[
      fermionConfigMeasure S (n + 1)] fun x => (W x : ℂ) * Φ x :=
    projection_mul_ae W (fun σ => ae_of_all _ (hW_perm σ)) Ψ Z hZ_ae
  have hhead : QuasiMeasurePreserving (fun q : SectorConfig (n + 1) => q 0)
      (fermionConfigMeasure S (n + 1)) (spaceSpinMeasure S) :=
    Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => spaceSpinMeasure S) 0).quasiMeasurePreserving
  have hZC : ∀ᵐ x ∂fermionConfigMeasure S (n + 1), x 0 ∉ C_core → Z x = 0 := by
    filter_upwards [hZ_ae, insertMode_ae S f u, hhead.ae hfC] with x hZx hΨx hfx hx0
    rw [hZx, hΨx, hfx hx0, zero_mul, mul_zero]
  have hinner_Φ : (inner ℂ Φ ((P Z : FermionSpace S (n + 1)) : SpaceSpinL2 S (n + 1))).re =
      ∫ x, W x * ‖Φ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1) := by
    rw [L2.inner_def]
    change RCLike.re (∫ x, inner ℂ (Φ x)
      (((P Z : FermionSpace S (n + 1)) : SpaceSpinL2 S (n + 1)) x)
      ∂fermionConfigMeasure S (n + 1)) = _
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) Φ ((P Z : FermionSpace S (n + 1)) : _))]
    refine integral_congr_ae ?_
    filter_upwards [hPZ_ae] with x hx
    change (inner ℂ (Φ x) (((P Z : FermionSpace S (n + 1)) : SpaceSpinL2 S (n + 1)) x)).re = _
    rw [hx, show (W x : ℂ) * Φ x = (W x : ℂ) • Φ x from rfl, inner_smul_right,
      Complex.re_ofReal_mul]
    change W x * RCLike.re (inner ℂ (Φ x) (Φ x)) = _
    rw [inner_self_eq_norm_sq (𝕜 := ℂ) (Φ x)]
  have hinner_Ψ : (inner ℂ Ψ Z).re =
      ∫ x, W x * ‖Ψ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1) := by
    rw [L2.inner_def]
    change RCLike.re (∫ x, inner ℂ (Ψ x) (Z x) ∂fermionConfigMeasure S (n + 1)) = _
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) Ψ Z)]
    refine integral_congr_ae ?_
    filter_upwards [hZ_ae] with x hx
    change (inner ℂ (Ψ x) (Z x)).re = _
    rw [hx, show (W x : ℂ) * Ψ x = (W x : ℂ) • Ψ x from rfl, inner_smul_right,
      Complex.re_ofReal_mul]
    change W x * RCLike.re (inner ℂ (Ψ x) (Ψ x)) = _
    rw [inner_self_eq_norm_sq (𝕜 := ℂ) (Ψ x)]
  have hadj : inner ℂ Φ ((P Z : FermionSpace S (n + 1)) : SpaceSpinL2 S (n + 1)) =
      inner ℂ Ψ ((P Z : FermionSpace S (n + 1)) : SpaceSpinL2 S (n + 1)) :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (P Z) Ψ
  have hproj := inner_insert_projection f ⟨u, huF⟩ C_core huC Z hZC
  rw [← hinner_Φ, ← hinner_Ψ, hadj, hproj,
    show ((n : ℂ) + 1)⁻¹ = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]

private theorem inner_self_ofReal' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private theorem sectorDisplace_fst_eq {S : Lattice} {N : ℕ} (i : Fin N) (d : Fin 3) (r : ℝ)
    (x : SectorConfig N) :
    (sectorDisplace S (sectorAxis i d r) x i).1 =
      toCell (toCoord S (r • EuclideanSpace.single d (1 : ℝ))) + (x i).1 := by
  simp [sectorDisplace, sectorAxis]

private theorem sectorDisplace_fst_of_ne {S : Lattice} {N : ℕ} {i m : Fin N} (hne : m ≠ i)
    (d : Fin 3) (r : ℝ) (x : SectorConfig N) :
    (sectorDisplace S (sectorAxis i d r) x m).1 = (x m).1 := by
  have hz : toCell (toCoord S (0 : Phys)) = (0 : Cell) := by
    change toCell (S.A⁻¹.mulVec (0 : Fin 3 → ℝ)) = 0
    rw [Matrix.mulVec_zero]
    rfl
  change toCell (toCoord S (sectorAxis i d r m)) + (x m).1 = (x m).1
  rw [sectorAxis, Pi.single_eq_of_ne hne, hz, zero_add]

/-- Inside spectator gradient lower bound under empty-hole antisymmetric packet reinsertion:
because `f` is supported in `radialCoreBall S c (b / 32)` and `u` vanishes when any spectator lies
in `radialCoreBall S c b`, the `n + 1` pairwise-disjoint single-occupancy chambers `Ω_p` around `c`
have zero cross-gradient interference (`hardySectorGradient_eq_zero_of_buffered_vanish`), yielding
`(n + 1)⁻¹ ∑_{i, d} ∫_U |∇_{i, d} u| ^ 2 ≤ ∑_{l, d} ∫_U |∇_{l, d} (P (f ⊗ u))| ^ 2`. -/
private theorem reinsertion_inside_gradient_lower {S : Lattice} {n : ℕ}
    {c : Phys} {b : ℝ} (hb : 0 < b)
    (f : OneMode S) (hf : sectorMemH2 S (oneElectron S f)) (hf_norm : ‖f‖ = 1)
    {C_core : Set (Cell × Fin 2)}
    (hC_sub : ∀ p ∈ C_core, p.1 ∈ radialCoreBall S c (b / 32))
    (hfC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C_core → f p = 0)
    (u : SpaceSpinL2 S n) (huF : u ∈ FermionSpace S n) (hu2 : sectorMemH2 S u)
    (hu_hole : ∀ᵐ q ∂fermionConfigMeasure S n,
      u q ≠ 0 → taggedCount (radialCoreBall S c b) q = 0)
    {U : Set Cell} (hU : MeasurableSet U) :
    let Ψ := insertMode S n f u
    let Φ := (((FermionSpace S (n + 1)).orthogonalProjectionOnto Ψ :
      FermionSpace S (n + 1)) : SpaceSpinL2 S (n + 1))
    ((n : ℝ) + 1)⁻¹ * (∑ i : Fin n, ∑ d : Fin 3,
        ∫ q, U.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ‖hardySectorGradient S u i d q‖ ^ 2 ∂fermionConfigMeasure S n) ≤
      ∑ l : Fin (n + 1), ∑ d : Fin 3,
        ∫ x, U.indicator (fun _ => (1 : ℝ)) (x l).1 *
          ‖hardySectorGradient S Φ l d x‖ ^ 2 ∂fermionConfigMeasure S (n + 1) := by
  classical
  intro Ψ Φ
  let μ₁ := spaceSpinMeasure S
  let μ_n := fermionConfigMeasure S n
  let ρ := fermionConfigMeasure S (n + 1)
  obtain ⟨hΨ2, _⟩ := insertMode_graph S f hf u hu2
  obtain ⟨hΦ2, _⟩ := fermionProjection_graph S Ψ hΨ2
  let B4 : Set Cell := radialCoreBall S c (b / 4)
  have hB4_meas : MeasurableSet B4 := measurableSet_radialCoreBall S c (b / 4)
  let Ω (p : Fin (n + 1)) : Set (SectorConfig (n + 1)) :=
    {x | (x p).1 ∈ B4 ∧ ∀ q : Fin (n + 1), q ≠ p → (x q).1 ∉ B4}
  have hΩ_meas (p : Fin (n + 1)) : MeasurableSet (Ω p) := by
    have h1 : MeasurableSet {x : SectorConfig (n + 1) | (x p).1 ∈ B4} :=
      (measurable_fst.comp (measurable_pi_apply p)) hB4_meas
    have h2 : MeasurableSet {x : SectorConfig (n + 1) |
        ∀ q : Fin (n + 1), q ≠ p → (x q).1 ∉ B4} := by
      have heq : {x : SectorConfig (n + 1) | ∀ q : Fin (n + 1), q ≠ p → (x q).1 ∉ B4} =
          ⋂ q : Fin (n + 1), if q = p then Set.univ
            else {x : SectorConfig (n + 1) | (x q).1 ∉ B4} := by
        ext x
        simp only [mem_iInter]
        constructor
        · intro hx q
          split_ifs with hqp
          · trivial
          · exact hx q hqp
        · intro hx q hqp
          have hq := hx q
          simp only [hqp, ↓reduceIte] at hq
          exact hq
      rw [heq]
      refine MeasurableSet.iInter fun q => ?_
      split_ifs
      · exact MeasurableSet.univ
      · exact ((measurable_fst.comp (measurable_pi_apply q)) hB4_meas).compl
    exact h1.inter h2
  have hΩ_disj : Pairwise (fun p₁ p₂ : Fin (n + 1) => Disjoint (Ω p₁) (Ω p₂)) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact (hx₁.2 p₂ hne.symm) hx₂.1
  -- Antisymmetry of `Φ` implies every `Ω p` carries the exact same inside gradient energy as `Ω 0`
  let G_tot : SectorConfig (n + 1) → ℝ := fun x =>
    ∑ l : Fin (n + 1), U.indicator (fun _ => (1 : ℝ)) (x l).1 *
      ∑ d : Fin 3, ‖hardySectorGradient S Φ l d x‖ ^ 2
  have hG_int : Integrable G_tot ρ := by
    refine integrable_finsetSum _ fun l _ => ?_
    have hs : Integrable (fun x => ∑ d : Fin 3, ‖hardySectorGradient S Φ l d x‖ ^ 2) ρ :=
      integrable_finsetSum _ fun d _ =>
        (memLp_two_iff_integrable_sq_norm
          (Lp.aestronglyMeasurable (hardySectorGradient S Φ l d))).1
          (Lp.memLp (hardySectorGradient S Φ l d))
    refine hs.mono'
      (((measurable_const.indicator hU).comp
        (measurable_fst.comp (measurable_pi_apply l))).aestronglyMeasurable.mul hs.1)
      (ae_of_all _ fun x => ?_)
    have hi0 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (x l).1 :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have hi1 : U.indicator (fun _ => (1 : ℝ)) (x l).1 ≤ 1 :=
      indicator_le_self' (fun _ _ => zero_le_one) _
    have hsnn : 0 ≤ ∑ d : Fin 3, ‖hardySectorGradient S Φ l d x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi0 hsnn)]
    exact mul_le_of_le_one_left hsnn hi1
  have hΩ_perm_eq (p : Fin (n + 1)) :
      (∫ x in Ω p, G_tot x ∂ρ) = ∫ x in Ω 0, G_tot x ∂ρ := by
    let π := Equiv.swap (0 : Fin (n + 1)) p
    have hpres := perm_measurePreserving S π
    have hΦ_perm : fermionPerm S π Φ = ((Equiv.Perm.sign π : ℤ) : ℂ) • Φ :=
      (mem_fermionSpace Φ).mp ((FermionSpace S (n + 1)).orthogonalProjectionOnto Ψ).2 π
    have hgrad_norm_ae : ∀ (l : Fin (n + 1)) (d : Fin 3), ∀ᵐ x ∂ρ,
        ‖hardySectorGradient S Φ l d (x ∘ π)‖ ^ 2 =
          ‖hardySectorGradient S Φ (π l) d x‖ ^ 2 := by
      intro l d
      have hid := hardySectorGradient_perm π Φ hΦ2.memH1 l d
      rw [hΦ_perm, hardySectorGradient_smul _ hΦ2.memH1 (π l) d] at hid
      have hid_ae : ⇑(((Equiv.Perm.sign π : ℤ) : ℂ) • hardySectorGradient S Φ (π l) d) =ᵐ[ρ]
          ⇑(fermionPerm S π (hardySectorGradient S Φ l d)) := by rw [hid]
      filter_upwards [hid_ae, Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ) : ℂ)
          (hardySectorGradient S Φ (π l) d),
        fermionPerm_apply_ae π (hardySectorGradient S Φ l d)] with x h1 h2 h3
      have hsign_norm : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
      have hval : hardySectorGradient S Φ l d (x ∘ π) =
          ((Equiv.Perm.sign π : ℤ) : ℂ) * hardySectorGradient S Φ (π l) d x := by
        rw [← h3, ← h1, h2, Pi.smul_apply, smul_eq_mul]
      rw [hval, norm_mul, hsign_norm, one_mul]
    have hG_comp_ae : ∀ᵐ x ∂ρ,
        (Ω p).indicator G_tot (x ∘ π) = (Ω 0).indicator G_tot x := by
      have hall : ∀ᵐ x ∂ρ, ∀ (l : Fin (n + 1)) (d : Fin 3),
          ‖hardySectorGradient S Φ l d (x ∘ π)‖ ^ 2 =
            ‖hardySectorGradient S Φ (π l) d x‖ ^ 2 := by
        rw [ae_all_iff]; intro l; rw [ae_all_iff]; exact hgrad_norm_ae l
      filter_upwards [hall] with x hx
      have hmem : x ∘ π ∈ Ω p ↔ x ∈ Ω 0 := by
        have hp0 : π p = 0 := Equiv.swap_apply_right 0 p
        change ((x (π p)).1 ∈ B4 ∧ ∀ q : Fin (n + 1), q ≠ p → (x (π q)).1 ∉ B4) ↔
          ((x 0).1 ∈ B4 ∧ ∀ q : Fin (n + 1), q ≠ 0 → (x q).1 ∉ B4)
        rw [hp0]
        refine and_congr_right fun _ => ?_
        constructor
        · intro h q hq0
          have hπq : π q ≠ p := fun heq => hq0 (by simpa [π] using congrArg π heq)
          simpa only [π, Equiv.swap_apply_self] using h (π q) hπq
        · intro h q hqp
          have hπq : π q ≠ 0 := fun heq => hqp (by simpa [π] using congrArg π heq)
          exact h (π q) hπq
      by_cases hx0 : x ∈ Ω 0
      · have hxp : x ∘ π ∈ Ω p := hmem.mpr hx0
        rw [indicator_of_mem hxp, indicator_of_mem hx0]
        dsimp only [G_tot, Function.comp_apply]
        rw [← Equiv.sum_comp π (fun m => U.indicator (fun _ => (1 : ℝ)) (x m).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S Φ m d x‖ ^ 2)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_congr rfl fun d _ => hx l d]
      · have hxp : x ∘ π ∉ Ω p := fun h => hx0 (hmem.mp h)
        rw [indicator_of_notMem hxp, indicator_of_notMem hx0]
    have hemb_π : MeasurableEmbedding (fun x : SectorConfig (n + 1) => x ∘ π) :=
      (MeasurableEquiv.arrowCongr' π.symm (MeasurableEquiv.refl (Cell × Fin 2))).measurableEmbedding
    rw [← integral_indicator (hΩ_meas p), ← integral_indicator (hΩ_meas 0),
      ← hpres.integral_comp hemb_π ((Ω p).indicator G_tot)]
    exact integral_congr_ae hG_comp_ae
  -- Sum over the `n + 1` pairwise-disjoint chambers `Ω p`
  have hsum_Ω_le :
      ((n : ℝ) + 1) * (∫ x in Ω 0, G_tot x ∂ρ) ≤ ∫ x, G_tot x ∂ρ := by
    have hind_sum_le : ∀ x, (∑ p : Fin (n + 1), (Ω p).indicator G_tot x) ≤ G_tot x := by
      intro x
      have hG_nn : 0 ≤ G_tot x := Finset.sum_nonneg fun l _ =>
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      by_cases hex : ∃ p : Fin (n + 1), x ∈ Ω p
      · obtain ⟨p₀, hp₀⟩ := hex
        rw [Finset.sum_eq_single p₀]
        · rw [indicator_of_mem hp₀]
        · intro p _ hne
          have hnot : x ∉ Ω p := Set.disjoint_left.mp (hΩ_disj hne.symm) hp₀
          exact indicator_of_notMem hnot _
        · simp
      · push Not at hex
        simp only [fun p => indicator_of_notMem (hex p) G_tot, Finset.sum_const_zero]
        exact hG_nn
    calc ((n : ℝ) + 1) * (∫ x in Ω 0, G_tot x ∂ρ)
        = ∑ p : Fin (n + 1), ∫ x in Ω p, G_tot x ∂ρ := by
            simp_rw [hΩ_perm_eq]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
      _ = ∫ x, (∑ p : Fin (n + 1), (Ω p).indicator G_tot x) ∂ρ := by
            simp_rw [← integral_indicator (hΩ_meas _)]
            exact (integral_finsetSum _ fun p _ => hG_int.indicator (hΩ_meas p)).symm
      _ ≤ ∫ x, G_tot x ∂ρ :=
            integral_mono (integrable_finsetSum _ fun p _ => hG_int.indicator (hΩ_meas p))
              hG_int hind_sum_le
  -- Now evaluate `∫ x in Ω 0, G_tot x` via `insertion_projection_slots` and buffered vanishing!
  have hslots : Φ = ((n + 1 : ℂ)⁻¹) •
      ∑ p : Fin (n + 1), signedRelabel S (Equiv.swap 0 p) Ψ :=
    insertion_projection_slots S f ⟨u, huF⟩
  let Ψ_slot (p : Fin (n + 1)) : SpaceSpinL2 S (n + 1) :=
    signedRelabel S (Equiv.swap 0 p) Ψ
  have hΨ_slot_H1 (p : Fin (n + 1)) : sectorMemH1 S (Ψ_slot p) :=
    sectorMemH1_smul _ (sectorMemH1_perm S (Equiv.swap 0 p) hΨ2.memH1)
  have hu_hole_mem : ∀ᵐ q ∂μ_n, (∃ r : Fin n, (q r).1 ∈ radialCoreBall S c b) → u q = 0 := by
    filter_upwards [hu_hole] with q hq ⟨r, hr⟩
    by_contra hne
    have hcnt := hq hne
    rw [LocalBudget.taggedCount_eq_sum] at hcnt
    have hpos : (1 : ℝ) ≤ ∑ j : Fin n, (radialCoreBall S c b).indicator (fun _ => (1 : ℝ)) (q j).1 := by
      calc (1 : ℝ) = (radialCoreBall S c b).indicator (fun _ => (1 : ℝ)) (q r).1 :=
            (indicator_of_mem hr (fun _ => (1 : ℝ))).symm
        _ ≤ _ := Finset.single_le_sum
            (f := fun j : Fin n => (radialCoreBall S c b).indicator (fun _ => (1 : ℝ)) (q j).1)
            (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ r)
    linarith
  have hhead : QuasiMeasurePreserving (fun q : SectorConfig (n + 1) => q 0) ρ μ₁ :=
    Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) 0).quasiMeasurePreserving
  have htail : QuasiMeasurePreserving (fun q : SectorConfig (n + 1) => q ∘ Fin.succ) ρ μ_n :=
    Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) 0).quasiMeasurePreserving
  -- For `p ≠ 0`, `Ψ_slot p` vanishes on a `b / 8`-buffer of `Ω 0`, so its gradient vanishes on `Ω 0`
  have hΨ_other_grad_zero (p : Fin (n + 1)) (hp : p ≠ 0) (i : Fin n) (d : Fin 3) :
      ∀ᵐ x ∂ρ, x ∈ Ω 0 → hardySectorGradient S (Ψ_slot p) i.succ d x = 0 := by
    refine hardySectorGradient_eq_zero_of_buffered_vanish S (Ψ_slot p) (hΨ_slot_H1 p)
      i.succ d (hΩ_meas 0) (show 0 < b / 8 by positivity) fun r hr => ?_
    let disp := sectorDisplace S (sectorAxis i.succ d r)
    have hdisp_pres := sectorDisplace_preserving (N := n + 1) S (sectorAxis i.succ d r)
    let π := Equiv.swap (0 : Fin (n + 1)) p
    have hπ_pres := perm_measurePreserving S π
    have hΨ_ae_zero : ∀ᵐ y ∂ρ,
        ((y 0).1 ∉ radialCoreBall S c (b / 32) ∨
          ∃ m : Fin n, (y m.succ).1 ∈ radialCoreBall S c b) → Ψ y = 0 := by
      filter_upwards [insertMode_ae S f u, hhead.ae hfC, htail.ae hu_hole_mem]
        with y hΨy hfy huy hor
      rw [hΨy]
      rcases hor with hout | hin
      · have hnotC : y 0 ∉ C_core := fun hmem => hout (hC_sub (y 0) hmem)
        rw [hfy hnotC, zero_mul]
      · rw [huy hin, mul_zero]
    have hslot_ae : ∀ᵐ y ∂ρ,
        ((y p).1 ∉ radialCoreBall S c (b / 32) ∨
          (y 0).1 ∈ radialCoreBall S c b) → Ψ_slot p y = 0 := by
      obtain ⟨m_p, hm_p⟩ := Fin.exists_succ_eq.mpr hp
      filter_upwards [Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ) : ℂ) (fermionPerm S π Ψ),
        fermionPerm_apply_ae π Ψ, hπ_pres.quasiMeasurePreserving.ae hΨ_ae_zero]
        with y hsm hperm hΨπ hor
      change (((Equiv.Perm.sign π : ℤ) : ℂ) • fermionPerm S π Ψ) y = 0
      rw [hsm, Pi.smul_apply, smul_eq_mul, hperm]
      have hor' : ((y ∘ π) 0).1 ∉ radialCoreBall S c (b / 32) ∨
          ∃ m : Fin n, ((y ∘ π) m.succ).1 ∈ radialCoreBall S c b := by
        rcases hor with hout | hin
        · left
          simpa only [Function.comp_apply, π, Equiv.swap_apply_left] using hout
        · right
          refine ⟨m_p, ?_⟩
          simpa only [Function.comp_apply, hm_p, π, Equiv.swap_apply_right] using hin
      rw [hΨπ hor', mul_zero]
    filter_upwards [hdisp_pres.quasiMeasurePreserving.ae hslot_ae] with x hx hxΩ
    apply hx
    right
    have hx0_in : (x 0).1 ∈ radialCoreBall S c (b / 4) := hxΩ.1
    have hdisp0 : (disp x 0).1 = (x 0).1 :=
      sectorDisplace_fst_of_ne (Fin.succ_ne_zero i).symm d r x
    rw [hdisp0]
    exact radialCoreBall_mono S (by simp; linarith) hx0_in
  -- On `Ω 0`, `hardySectorGradient S Φ i.succ d` reduces to `((n + 1 : ℂ)⁻¹) * (f ⊗ ∇_{i, d} u)`
  have hΦ_grad_on_Ω0 (i : Fin n) (d : Fin 3) :
      ∀ᵐ x ∂ρ, x ∈ Ω 0 →
        hardySectorGradient S Φ i.succ d x =
          ((n + 1 : ℂ)⁻¹) * (insertMode S n f (hardySectorGradient S u i d)) x := by
    have hsum_H1 : ∀ s : Finset (Fin (n + 1)),
        sectorMemH1 S (∑ p ∈ s, Ψ_slot p) ∧
        hardySectorGradient S (∑ p ∈ s, Ψ_slot p) i.succ d =
          ∑ p ∈ s, hardySectorGradient S (Ψ_slot p) i.succ d := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨by intro sp; simp [sectorCoeff], ?_⟩
        apply sector_ext_coeff S
        intro sp k
        simp [hardySectorGradient_eq, sectorCoeff]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 : sectorMemH1 S (Ψ_slot a + ∑ p ∈ s, Ψ_slot p) := by
          intro sp
          have hs1 := hΨ_slot_H1 a sp
          have hs2 := ih.1 sp
          refine Summable.of_nonneg_of_le
            (fun k => mul_nonneg (by linarith [sectorSymbol_nonneg S k]) (sq_nonneg _))
            (fun k => ?_) ((hs1.add hs2).mul_left 2)
          have hc : sectorCoeff S (Ψ_slot a + ∑ p ∈ s, Ψ_slot p) sp k =
              sectorCoeff S (Ψ_slot a) sp k + sectorCoeff S (∑ p ∈ s, Ψ_slot p) sp k :=
            inner_add_right _ _ _
          rw [hc]
          have htri := norm_add_le (sectorCoeff S (Ψ_slot a) sp k)
            (sectorCoeff S (∑ p ∈ s, Ψ_slot p) sp k)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          have hsym_nn : 0 ≤ 1 + 2 * sectorSymbol S k := by linarith [sectorSymbol_nonneg S k]
          nlinarith [sq_nonneg (‖sectorCoeff S (Ψ_slot a) sp k‖ -
            ‖sectorCoeff S (∑ p ∈ s, Ψ_slot p) sp k‖)]
        refine ⟨h1, ?_⟩
        apply sector_ext_coeff S
        intro sp k
        rw [sectorCoeff_hardySectorGradient S _ h1,
          show sectorCoeff S (Ψ_slot a + ∑ p ∈ s, Ψ_slot p) sp k =
            sectorCoeff S (Ψ_slot a) sp k + sectorCoeff S (∑ p ∈ s, Ψ_slot p) sp k from
            inner_add_right _ _ _,
          show sectorCoeff S (hardySectorGradient S (Ψ_slot a) i.succ d +
              ∑ p ∈ s, hardySectorGradient S (Ψ_slot p) i.succ d) sp k =
            sectorCoeff S (hardySectorGradient S (Ψ_slot a) i.succ d) sp k +
              sectorCoeff S (∑ p ∈ s, hardySectorGradient S (Ψ_slot p) i.succ d) sp k from
            inner_add_right _ _ _,
          ← ih.2,
          sectorCoeff_hardySectorGradient S _ (hΨ_slot_H1 a),
          sectorCoeff_hardySectorGradient S _ ih.1]
        ring
    have hgrad_eq : hardySectorGradient S Φ i.succ d =
        ((n + 1 : ℂ)⁻¹) • ∑ p : Fin (n + 1), hardySectorGradient S (Ψ_slot p) i.succ d := by
      rw [hslots, hardySectorGradient_smul _ (hsum_H1 Finset.univ).1, (hsum_H1 Finset.univ).2]
    have hΨ0 : Ψ_slot 0 = Ψ := by
      change (((Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) 0) : ℤ) : ℂ) •
        fermionPerm S (Equiv.swap 0 0) Ψ) = Ψ
      rw [Equiv.swap_self, show (Equiv.refl (Fin (n + 1)) : Equiv.Perm (Fin (n + 1))) = 1 from rfl,
        fermionPerm_one, Equiv.Perm.sign_one]
      simp
    have hΨ0_grad : hardySectorGradient S (Ψ_slot 0) i.succ d =
        insertMode S n f (hardySectorGradient S u i d) := by
      rw [hΨ0, insertMode_tail_gradient f hf u hu2 i d]
    have hall_other : ∀ᵐ x ∂ρ, ∀ p : Fin (n + 1), p ≠ 0 →
        x ∈ Ω 0 → hardySectorGradient S (Ψ_slot p) i.succ d x = 0 := by
      rw [ae_all_iff]; intro p
      by_cases hp : p = 0
      · exact ae_of_all _ fun _ hne => (hne hp).elim
      · exact (hΨ_other_grad_zero p hp i d).mono fun x hx _ => hx
    have hgrad_ae : ⇑(hardySectorGradient S Φ i.succ d) =ᵐ[ρ]
        ⇑(((n + 1 : ℂ)⁻¹) • ∑ p : Fin (n + 1), hardySectorGradient S (Ψ_slot p) i.succ d) := by
      rw [hgrad_eq]
    filter_upwards [hgrad_ae,
      Lp.coeFn_smul ((n + 1 : ℂ)⁻¹)
        (∑ p : Fin (n + 1), hardySectorGradient S (Ψ_slot p) i.succ d),
      Lp.coeFn_finsetSum Finset.univ (fun p => hardySectorGradient S (Ψ_slot p) i.succ d),
      hall_other] with x heq hsm hsum hoth hxΩ
    rw [heq, hsm, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_apply,
      Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [hΨ0_grad]
    · intro p _ hp0
      exact hoth p hp0 hxΩ
    · simp
  -- Moreover, `insertMode S n f (hardySectorGradient S u i d)` vanishes a.e. OFF `Ω 0`!
  have hΨ_grad_off_Ω0 (i : Fin n) (d : Fin 3) :
      ∀ᵐ x ∂ρ, x ∉ Ω 0 → (insertMode S n f (hardySectorGradient S u i d)) x = 0 := by
    let Ω_bad_n : Set (SectorConfig n) := {q | ∃ m : Fin n, (q m).1 ∈ B4}
    have hΩ_bad_meas : MeasurableSet Ω_bad_n := by
      have heq : Ω_bad_n = ⋃ m : Fin n, {q : SectorConfig n | (q m).1 ∈ B4} := by
        ext q; simp [Ω_bad_n]
      rw [heq]
      exact MeasurableSet.iUnion fun m => (measurable_fst.comp (measurable_pi_apply m)) hB4_meas
    have hu_grad_bad : ∀ᵐ q ∂μ_n, q ∈ Ω_bad_n → hardySectorGradient S u i d q = 0 := by
      refine hardySectorGradient_eq_zero_of_buffered_vanish S u hu2.memH1 i d hΩ_bad_meas
        (show 0 < b / 4 by positivity) fun r hr => ?_
      have hdisp_n := sectorDisplace_preserving (N := n) S (sectorAxis i d r)
      filter_upwards [hdisp_n.quasiMeasurePreserving.ae hu_hole_mem] with q hq ⟨m, hm⟩
      apply hq
      refine ⟨m, ?_⟩
      by_cases hmi : m = i
      · subst hmi
        rw [sectorDisplace_fst_eq m d r q]
        exact radialCoreBall_mono S (by simp; linarith)
          (radialCoreBall_displace_mem hm hr.le d)
      · rw [sectorDisplace_fst_of_ne hmi d r q]
        exact radialCoreBall_mono S (by simp; linarith) hm
    filter_upwards [insertMode_ae S f (hardySectorGradient S u i d),
      hhead.ae hfC, htail.ae hu_grad_bad] with x hins hfx hux hnotΩ
    rw [hins]
    by_cases hx0 : (x 0).1 ∈ B4
    · have hex : ∃ q : Fin (n + 1), q ≠ 0 ∧ (x q).1 ∈ B4 := by
        by_contra hno
        push Not at hno
        exact hnotΩ ⟨hx0, hno⟩
      obtain ⟨q, hq0, hqB4⟩ := hex
      obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.mpr hq0
      have hbad : (x ∘ Fin.succ) ∈ Ω_bad_n := ⟨m, hqB4⟩
      rw [hux hbad, mul_zero]
    · have hnotC : x 0 ∉ C_core := fun hmem =>
        hx0 (radialCoreBall_mono S (by simp; linarith) (hC_sub (x 0) hmem))
      rw [hfx hnotC, zero_mul]
  -- Combine on `Ω 0` for each `(i, d)`
  have heach_id (i : Fin n) (d : Fin 3) :
      (((n : ℝ) + 1)⁻¹ ^ 2) *
          (∫ q, U.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S u i d q‖ ^ 2 ∂μ_n) =
        ∫ x in Ω 0, U.indicator (fun _ => (1 : ℝ)) (x i.succ).1 *
          ‖hardySectorGradient S Φ i.succ d x‖ ^ 2 ∂ρ := by
    let gu := hardySectorGradient S u i d
    have hf_sq_int : Integrable (fun p₁ => ‖f p₁‖ ^ 2) μ₁ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
    have hf_sq_eq1 : (∫ p₁, ‖f p₁‖ ^ 2 ∂μ₁) = 1 := by
      have h := norm_sq_toLp (Lp.memLp f)
      rw [Lp.toLp_coeFn, hf_norm, one_pow] at h
      exact h.symm
    have hgu_sq_int : Integrable (fun q => ‖gu q‖ ^ 2) μ_n :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable gu)).1 (Lp.memLp gu)
    have hgu_ind_int : Integrable
        (fun q => U.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖gu q‖ ^ 2) μ_n := by
      refine hgu_sq_int.mono'
        (((measurable_const.indicator hU).comp
          (measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable.mul hgu_sq_int.1)
        (ae_of_all _ fun q => ?_)
      have hi0 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (q i).1 :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hi1 : U.indicator (fun _ => (1 : ℝ)) (q i).1 ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi0 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hi1
    have hprod_eq :
        (∫ q, U.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖gu q‖ ^ 2 ∂μ_n) =
          ∫ x, U.indicator (fun _ => (1 : ℝ)) (x i.succ).1 *
            ‖(insertMode S n f gu) x‖ ^ 2 ∂ρ := by
      have hd_pres := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) 0
      calc (∫ q, U.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖gu q‖ ^ 2 ∂μ_n)
          = (∫ p₁, ‖f p₁‖ ^ 2 ∂μ₁) *
              (∫ q, U.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖gu q‖ ^ 2 ∂μ_n) := by
            rw [hf_sq_eq1, one_mul]
        _ = ∫ p, ‖f p.1‖ ^ 2 * (U.indicator (fun _ => (1 : ℝ)) (p.2 i).1 * ‖gu p.2‖ ^ 2)
              ∂(μ₁.prod μ_n) := (integral_prod_mul _ _).symm
        _ = ∫ x, ‖f (x 0)‖ ^ 2 *
              (U.indicator (fun _ => (1 : ℝ)) ((x ∘ Fin.succ) i).1 * ‖gu (x ∘ Fin.succ)‖ ^ 2)
              ∂ρ := (hd_pres.integral_comp'
              (fun p : (Cell × Fin 2) × SectorConfig n =>
                ‖f p.1‖ ^ 2 * (U.indicator (fun _ => (1 : ℝ)) (p.2 i).1 * ‖gu p.2‖ ^ 2))).symm
        _ = ∫ x, U.indicator (fun _ => (1 : ℝ)) (x i.succ).1 *
              ‖(insertMode S n f gu) x‖ ^ 2 ∂ρ := by
            refine integral_congr_ae ?_
            filter_upwards [insertMode_ae S f gu] with x hx
            dsimp only [Function.comp_apply]
            rw [hx, norm_mul, mul_pow]
            ring
    rw [hprod_eq, ← integral_const_mul, ← integral_indicator (hΩ_meas 0)]
    refine integral_congr_ae ?_
    filter_upwards [hΦ_grad_on_Ω0 i d, hΨ_grad_off_Ω0 i d] with x hon hoff
    by_cases hx : x ∈ Ω 0
    · rw [indicator_of_mem hx, hon hx, norm_mul, mul_pow]
      have hinv : ‖((n + 1 : ℂ)⁻¹)‖ = ((n : ℝ) + 1)⁻¹ := by
        rw [show ((n + 1 : ℂ)⁻¹) = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hinv]
      ring
    · rw [indicator_of_notMem hx, hoff hx, norm_zero]
      ring
  -- Drop the `l = 0` slot on `Ω 0` and sum over `i : Fin n`, `d : Fin 3`
  have hΩ0_lower :
      (((n : ℝ) + 1)⁻¹ ^ 2) * (∑ i : Fin n, ∑ d : Fin 3,
          ∫ q, U.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S u i d q‖ ^ 2 ∂μ_n) ≤
        ∫ x in Ω 0, G_tot x ∂ρ := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, heach_id]
    have hΦ_ind_int (l : Fin (n + 1)) (d : Fin 3) :
        Integrable (fun x => U.indicator (fun _ => (1 : ℝ)) (x l).1 *
          ‖hardySectorGradient S Φ l d x‖ ^ 2) (ρ.restrict (Ω 0)) := by
      have hs := (memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (hardySectorGradient S Φ l d))).1
        (Lp.memLp (hardySectorGradient S Φ l d))
      refine hs.integrableOn.mono'
        (((measurable_const.indicator hU).comp
          (measurable_fst.comp (measurable_pi_apply l))).aestronglyMeasurable.mul
          hs.integrableOn.1)
        (ae_of_all _ fun x => ?_)
      have hi0 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (x l).1 :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hi1 : U.indicator (fun _ => (1 : ℝ)) (x l).1 ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi0 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hi1
    have hG_expand :
        (∫ x in Ω 0, G_tot x ∂ρ) =
          ∑ l : Fin (n + 1), ∑ d : Fin 3,
            ∫ x in Ω 0, U.indicator (fun _ => (1 : ℝ)) (x l).1 *
              ‖hardySectorGradient S Φ l d x‖ ^ 2 ∂ρ := by
      dsimp only [G_tot]
      rw [integral_finsetSum _ fun l _ => by
        simp_rw [Finset.mul_sum]
        exact integrable_finsetSum _ fun d _ => hΦ_ind_int l d]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [Finset.mul_sum]
      exact integral_finsetSum _ fun d _ => hΦ_ind_int l d
    rw [hG_expand, Fin.sum_univ_succ]
    have h0_nn : 0 ≤ ∑ d : Fin 3,
        ∫ x in Ω 0, U.indicator (fun _ => (1 : ℝ)) (x 0).1 *
          ‖hardySectorGradient S Φ 0 d x‖ ^ 2 ∂ρ :=
      Finset.sum_nonneg fun d _ => integral_nonneg fun x =>
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
    linarith
  have hG_full_expand :
      (∫ x, G_tot x ∂ρ) =
        ∑ l : Fin (n + 1), ∑ d : Fin 3,
          ∫ x, U.indicator (fun _ => (1 : ℝ)) (x l).1 *
            ‖hardySectorGradient S Φ l d x‖ ^ 2 ∂ρ := by
    have hΦ_full_int (l : Fin (n + 1)) (d : Fin 3) :
        Integrable (fun x => U.indicator (fun _ => (1 : ℝ)) (x l).1 *
          ‖hardySectorGradient S Φ l d x‖ ^ 2) ρ := by
      have hs := (memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (hardySectorGradient S Φ l d))).1
        (Lp.memLp (hardySectorGradient S Φ l d))
      refine hs.mono'
        (((measurable_const.indicator hU).comp
          (measurable_fst.comp (measurable_pi_apply l))).aestronglyMeasurable.mul hs.1)
        (ae_of_all _ fun x => ?_)
      have hi0 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (x l).1 :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hi1 : U.indicator (fun _ => (1 : ℝ)) (x l).1 ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi0 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hi1
    dsimp only [G_tot]
    rw [integral_finsetSum _ fun l _ => by
      simp_rw [Finset.mul_sum]
      exact integrable_finsetSum _ fun d _ => hΦ_full_int l d]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ fun d _ => hΦ_full_int l d
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ((n : ℝ) + 1)⁻¹ * (∑ i : Fin n, ∑ d : Fin 3,
        ∫ q, U.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ‖hardySectorGradient S u i d q‖ ^ 2 ∂μ_n)
      = ((n : ℝ) + 1) * ((((n : ℝ) + 1)⁻¹ ^ 2) * (∑ i : Fin n, ∑ d : Fin 3,
          ∫ q, U.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S u i d q‖ ^ 2 ∂μ_n)) := by
        field_simp [hpos.ne']
    _ ≤ ((n : ℝ) + 1) * (∫ x in Ω 0, G_tot x ∂ρ) :=
        mul_le_mul_of_nonneg_left hΩ0_lower hpos.le
    _ ≤ ∫ x, G_tot x ∂ρ := hsum_Ω_le
    _ = ∑ l : Fin (n + 1), ∑ d : Fin 3,
          ∫ x, U.indicator (fun _ => (1 : ℝ)) (x l).1 *
            ‖hardySectorGradient S Φ l d x‖ ^ 2 ∂ρ := hG_full_expand

/-- Parameterized `{N n : ℕ} (hN : N = n + 1)` empty-hole reinsertion transfer: transfers the
`N`-electron `ket_insideKinetic_le_excess` bound directly onto any `n`-spectator gated vector `u`
vanishing on the `b`-hole around `c` and on the spherical collar `|‖pos - y₀‖ - t| ≤ ℓ`. -/
theorem reinsertion_transfer_of_eq {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    {c y₀ : Phys} {b t ℓ K_cap E₀ C_trial C_osc C_ins B_F : ℝ}
    (hb : 0 < b) (_hK : 0 ≤ K_cap) (_hC_osc : 0 ≤ C_osc) (_hBF_nn : 0 ≤ B_F)
    (V : SectorConfig N → ℝ)
    (hV_perm : ∀ σ : Equiv.Perm (Fin N), ∀ᵐ x ∂fermionConfigMeasure S N, V (x ∘ σ) = V x)
    (F_loc : SectorConfig N → ℝ) (hF_meas : Measurable F_loc)
    (hF_bounds : ∀ x, 0 ≤ F_loc x ∧ F_loc x ≤ B_F)
    (hF_perm : ∀ (σ : Equiv.Perm (Fin N)) x, F_loc (x ∘ σ) = F_loc x)
    (hket : ∀ Φ : SpaceSpinL2 S N,
      Φ ∈ FermionSpace S N →
      sectorMemH1 S Φ →
      (∀ᵐ x ∂fermionConfigMeasure S N, ∀ (p : Fin N) (pos : Phys),
        S.lift id pos = (x p).1 → |‖pos - y₀‖ - t| ≤ ℓ → Φ x = 0) →
      (∀ᵐ x ∂fermionConfigMeasure S N,
        Φ x ≠ 0 → taggedCount (radialCoreBall S y₀ t) x ≤ K_cap) →
      (1 / 4 : ℝ) * (∑ p : Fin N, ∑ d : Fin 3,
          ∫ x, (radialCoreBall S y₀ t).indicator (fun _ => (1 : ℝ)) (x p).1 *
            ‖hardySectorGradient S Φ p d x‖ ^ 2 ∂fermionConfigMeasure S N) ≤
        ((sectorKin S Φ Φ).re + (∫ x, V x * ‖Φ x‖ ^ 2 ∂fermionConfigMeasure S N) -
          E₀ * ‖Φ‖ ^ 2) +
          C_trial * ((1 + K_cap) ^ 3) * ‖Φ‖ ^ 2 +
          C_osc * K_cap *
            ∫ x, Real.sqrt (F_loc x) * ‖Φ x‖ ^ 2 ∂fermionConfigMeasure S N)
    (hno_pkt_collar : ∀ pos ∈ closedBall y₀ (3 * b),
      cellPoint S pos ∈ radialCoreBall S c (b / 32) → ¬ |‖pos - y₀‖ - t| ≤ ℓ)
    (ht3 : t + ℓ ≤ 3 * b)
    (f : OneMode S) (hf : sectorMemH2 S (oneElectron S f)) (hf_norm : ‖f‖ = 1)
    {C_core : Set (Cell × Fin 2)}
    (hC_sub : ∀ p ∈ C_core, p.1 ∈ radialCoreBall S c (b / 32))
    (hfC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C_core → f p = 0)
    (hKfC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C_core → probeKinOp S f hf p = 0)
    (u : SpaceSpinL2 S n) (huF : u ∈ FermionSpace S n) (hu2 : sectorMemH2 S u)
    (hu_hole : ∀ᵐ q ∂fermionConfigMeasure S n,
      u q ≠ 0 → taggedCount (radialCoreBall S c b) q = 0)
    (hu_collar : ∀ᵐ q ∂fermionConfigMeasure S n, ∀ (r : Fin n) (pos : Phys),
      S.lift id pos = (q r).1 → |‖pos - y₀‖ - t| ≤ ℓ → u q = 0)
    (hu_cap : ∀ᵐ q ∂fermionConfigMeasure S n,
      u q ≠ 0 → taggedCount (radialCoreBall S y₀ t) q + 1 ≤ K_cap)
    (Y : SpaceSpinL2 S (n + 1))
    (hY : Y =ᵐ[fermionConfigMeasure S (n + 1)]
      fun q => (V (q ∘ Fin.cast hN) : ℂ) * insertMode S n f u q)
    (U_hole : SectorConfig n → ℝ)
    (hU_int : Integrable (fun q => (U_hole q - E₀) * ‖u q‖ ^ 2) (fermionConfigMeasure S n))
    (hpack : (inner ℂ f (probeKinOp S f hf)).re * ‖u‖ ^ 2 +
        (inner ℂ (insertMode S n f u) Y).re ≤
      (∫ q, U_hole q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) + C_ins * ‖u‖ ^ 2) :
    (1 / 4 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3,
        ∫ q, (radialCoreBall S y₀ t).indicator (fun _ => (1 : ℝ)) (q i).1 *
          ‖hardySectorGradient S u i d q‖ ^ 2 ∂fermionConfigMeasure S n) ≤
      ((sectorKin S u u).re +
        (∫ q, (U_hole q - E₀) * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n)) +
        (C_ins + C_trial * ((1 + K_cap) ^ 3)) * ‖u‖ ^ 2 +
        C_osc * K_cap *
          ∫ x, Real.sqrt (F_loc (x ∘ Fin.cast hN)) * ‖(insertMode S n f u) x‖ ^ 2
            ∂fermionConfigMeasure S (n + 1) := by
  subst hN
  have hcast : ∀ x : SectorConfig (n + 1), x ∘ Fin.cast rfl = x := fun x => by funext i; rfl
  simp only [hcast] at hY ⊢
  let Ψ := insertMode S n f u
  let P := (FermionSpace S (n + 1)).orthogonalProjectionOnto
  let Φ : SpaceSpinL2 S (n + 1) := (P Ψ : SpaceSpinL2 S (n + 1))
  obtain ⟨hΨ2, hKΨ⟩ := insertMode_graph S f hf u hu2
  obtain ⟨hΦ2, hKΦ⟩ := fermionProjection_graph S Ψ hΨ2
  have huC : ∀ᵐ q ∂fermionConfigMeasure S n, (∃ r, q r ∈ C_core) → u q = 0 := by
    filter_upwards [hu_hole] with q hq ⟨r, hr⟩
    by_contra hne
    have hcnt := hq hne
    have hr_b : (q r).1 ∈ radialCoreBall S c b :=
      radialCoreBall_mono S (by simp; linarith) (hC_sub (q r) hr)
    rw [LocalBudget.taggedCount_eq_sum] at hcnt
    have h1 : (1 : ℝ) ≤ ∑ j : Fin n, (radialCoreBall S c b).indicator (fun _ => (1 : ℝ)) (q j).1 := by
      calc (1 : ℝ) = (radialCoreBall S c b).indicator (fun _ => (1 : ℝ)) (q r).1 :=
            (indicator_of_mem hr_b (fun _ => (1 : ℝ))).symm
        _ ≤ _ := Finset.single_le_sum
            (f := fun j : Fin n => (radialCoreBall S c b).indicator (fun _ => (1 : ℝ)) (q j).1)
            (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ r)
    linarith
  -- Pointwise slot decomposition of `Φ` for collar vanishing and inside count cap
  have hslots : Φ = ((n + 1 : ℂ)⁻¹) •
      ∑ p : Fin (n + 1), signedRelabel S (Equiv.swap 0 p) Ψ :=
    insertion_projection_slots S f ⟨u, huF⟩
  have hhead : QuasiMeasurePreserving (fun q : SectorConfig (n + 1) => q 0)
      (fermionConfigMeasure S (n + 1)) (spaceSpinMeasure S) :=
    Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => spaceSpinMeasure S) 0).quasiMeasurePreserving
  have htail : QuasiMeasurePreserving (fun q : SectorConfig (n + 1) => q ∘ Fin.succ)
      (fermionConfigMeasure S (n + 1)) (fermionConfigMeasure S n) :=
    Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => spaceSpinMeasure S) 0).quasiMeasurePreserving
  have hslot_props : ∀ p : Fin (n + 1), ∀ᵐ x ∂fermionConfigMeasure S (n + 1),
      let π := Equiv.swap (0 : Fin (n + 1)) p
      ((signedRelabel S π Ψ) x =
        ((Equiv.Perm.sign π : ℤ) : ℂ) * (f (x p) * u ((x ∘ π) ∘ Fin.succ))) ∧
      (x p ∉ C_core → f (x p) = 0) ∧
      (∀ (r : Fin n) (pos : Phys),
        S.lift id pos = (((x ∘ π) ∘ Fin.succ) r).1 → |‖pos - y₀‖ - t| ≤ ℓ →
          u ((x ∘ π) ∘ Fin.succ) = 0) ∧
      (u ((x ∘ π) ∘ Fin.succ) ≠ 0 →
        taggedCount (radialCoreBall S y₀ t) ((x ∘ π) ∘ Fin.succ) + 1 ≤ K_cap) := by
    intro p
    let π := Equiv.swap (0 : Fin (n + 1)) p
    have hπ := (perm_measurePreserving S π).quasiMeasurePreserving
    filter_upwards [Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ) : ℂ) (fermionPerm S π Ψ),
      fermionPerm_apply_ae π Ψ,
      hπ.ae (insertMode_ae S f u),
      hπ.ae (hhead.ae hfC),
      hπ.ae (htail.ae hu_collar),
      hπ.ae (htail.ae hu_cap)] with x hsm hfp hins hfx hcol hcap
    have hp0 : (x ∘ π) 0 = x p := by simp [π]
    refine ⟨?_, ?_, hcol, hcap⟩
    · change (((Equiv.Perm.sign π : ℤ) : ℂ) • fermionPerm S π Ψ) x = _
      rw [hsm, Pi.smul_apply, smul_eq_mul, hfp, hins, hp0]
    · simpa only [hp0] using hfx
  have hall_slots : ∀ᵐ x ∂fermionConfigMeasure S (n + 1),
      (Φ x = ((n + 1 : ℂ)⁻¹) * ∑ p : Fin (n + 1),
        ((Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) p) : ℤ) : ℂ) *
          (f (x p) * u ((x ∘ Equiv.swap 0 p) ∘ Fin.succ))) ∧
      ∀ p : Fin (n + 1),
        (x p ∉ C_core → f (x p) = 0) ∧
        (∀ (r : Fin n) (pos : Phys),
          S.lift id pos = (((x ∘ Equiv.swap 0 p) ∘ Fin.succ) r).1 →
            |‖pos - y₀‖ - t| ≤ ℓ → u ((x ∘ Equiv.swap 0 p) ∘ Fin.succ) = 0) ∧
        (u ((x ∘ Equiv.swap 0 p) ∘ Fin.succ) ≠ 0 →
          taggedCount (radialCoreBall S y₀ t) ((x ∘ Equiv.swap 0 p) ∘ Fin.succ) + 1 ≤ K_cap) := by
    have hΦ_eq_ae : ⇑Φ =ᵐ[fermionConfigMeasure S (n + 1)]
        ⇑(((n + 1 : ℂ)⁻¹) • ∑ p : Fin (n + 1), signedRelabel S (Equiv.swap 0 p) Ψ) := by
      rw [hslots]
    have hall_p : ∀ᵐ x ∂fermionConfigMeasure S (n + 1), ∀ p : Fin (n + 1), _ :=
      ae_all_iff.mpr hslot_props
    filter_upwards [hΦ_eq_ae,
      Lp.coeFn_smul ((n + 1 : ℂ)⁻¹)
        (∑ p : Fin (n + 1), signedRelabel S (Equiv.swap 0 p) Ψ),
      Lp.coeFn_finsetSum Finset.univ (fun p => signedRelabel S (Equiv.swap 0 p) Ψ),
      hall_p] with x heq hsm hsum hp
    refine ⟨?_, fun p => (hp p).2⟩
    rw [heq, hsm, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_apply]
    exact congrArg (((n + 1 : ℂ)⁻¹) * ·) (Finset.sum_congr rfl fun p _ => (hp p).1)
  -- Collar vanishing of `Φ`
  have hΦ_collar : ∀ᵐ x ∂fermionConfigMeasure S (n + 1),
      ∀ (l : Fin (n + 1)) (pos : Phys),
        S.lift id pos = (x l).1 → |‖pos - y₀‖ - t| ≤ ℓ → Φ x = 0 := by
    filter_upwards [hall_slots] with x ⟨hΦx, hprops⟩ l pos hlift hcol
    rw [hΦx]
    suffices h0 : (∑ p : Fin (n + 1),
        ((Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) p) : ℤ) : ℂ) *
          (f (x p) * u ((x ∘ Equiv.swap 0 p) ∘ Fin.succ))) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hlp : l = p
    · subst hlp
      have hpos_3b : pos ∈ closedBall y₀ (3 * b) := by
        rw [mem_closedBall, dist_eq_norm]
        linarith [(abs_le.mp hcol).2, ht3]
      have hnot_pkt : cellPoint S pos ∉ radialCoreBall S c (b / 32) := fun hpkt =>
        hno_pkt_collar pos hpos_3b hpkt hcol
      have hnotC : x l ∉ C_core := fun hmem => by
        have hin := hC_sub (x l) hmem
        rw [← hlift] at hin
        exact hnot_pkt hin
      rw [(hprops l).1 hnotC, zero_mul, mul_zero]
    · have hswap_ne0 : Equiv.swap (0 : Fin (n + 1)) p l ≠ 0 := by
        intro heq
        have := congrArg (Equiv.swap (0 : Fin (n + 1)) p) heq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact hlp this
      obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hswap_ne0
      have hlift_r : S.lift id pos = (((x ∘ Equiv.swap 0 p) ∘ Fin.succ) r).1 := by
        dsimp only [Function.comp_apply]
        rw [hr, Equiv.swap_apply_self, hlift]
      rw [(hprops p).2.1 r pos hlift_r hcol, mul_zero, mul_zero]
  -- Count cap on `Φ`
  have hΦ_cap : ∀ᵐ x ∂fermionConfigMeasure S (n + 1),
      Φ x ≠ 0 → taggedCount (radialCoreBall S y₀ t) x ≤ K_cap := by
    filter_upwards [hall_slots] with x ⟨hΦx, hprops⟩ hne
    have hex : ∃ p : Fin (n + 1), u ((x ∘ Equiv.swap 0 p) ∘ Fin.succ) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hne
      rw [hΦx]
      have hs : (∑ p : Fin (n + 1),
          ((Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) p) : ℤ) : ℂ) *
            (f (x p) * u ((x ∘ Equiv.swap 0 p) ∘ Fin.succ))) = 0 :=
        Finset.sum_eq_zero fun p _ => by rw [hno p, mul_zero, mul_zero]
      rw [hs, mul_zero]
    obtain ⟨p, hup⟩ := hex
    have htail_cap := (hprops p).2.2 hup
    let U_t := radialCoreBall S y₀ t
    let π := Equiv.swap (0 : Fin (n + 1)) p
    have hcnt_perm : taggedCount U_t x =
        U_t.indicator (fun _ => (1 : ℝ)) (x p).1 + taggedCount U_t ((x ∘ π) ∘ Fin.succ) := by
      rw [LocalBudget.taggedCount_eq_sum, LocalBudget.taggedCount_eq_sum,
        ← Equiv.sum_comp π (fun m => U_t.indicator (fun _ => (1 : ℝ)) (x m).1),
        Fin.sum_univ_succ]
      simp [π]
    have hi1 : U_t.indicator (fun _ => (1 : ℝ)) (x p).1 ≤ 1 :=
      indicator_le_self' (fun _ _ => zero_le_one) _
    linarith
  -- Apply `hket` to `Φ`!
  have hket_Φ := hket Φ (P Ψ).2 hΦ2.memH1 hΦ_collar hΦ_cap
  -- Evaluate `‖Φ‖ ^ 2`, `(sectorKin S Φ Φ).re + ∫ V ‖Φ‖^2`, and `∫ √F_loc ‖Φ‖^2`
  have hΨC : ∀ᵐ x ∂fermionConfigMeasure S (n + 1), x 0 ∉ C_core → Ψ x = 0 := by
    filter_upwards [insertMode_ae S f u, hhead.ae hfC] with x h1 h2 hx0
    rw [h1, h2 hx0, zero_mul]
  have hKΨC : ∀ᵐ x ∂fermionConfigMeasure S (n + 1), x 0 ∉ C_core →
      sectorKinOp S Ψ hΨ2 x = 0 := by
    rw [hKΨ]
    filter_upwards [Lp.coeFn_add (insertMode S n (probeKinOp S f hf) u)
        (insertMode S n f (sectorKinOp S u hu2)),
      insertMode_ae S (probeKinOp S f hf) u,
      insertMode_ae S f (sectorKinOp S u hu2),
      hhead.ae hfC, hhead.ae hKfC] with x h0 h1 h2 h3 h4 hx0
    rw [h0, Pi.add_apply, h1, h2, h3 hx0, h4 hx0, zero_mul, zero_mul, add_zero]
  have hYC : ∀ᵐ x ∂fermionConfigMeasure S (n + 1), x 0 ∉ C_core → Y x = 0 := by
    filter_upwards [hY, hΨC] with x h1 h2 hx0
    rw [h1, h2 hx0, mul_zero]
  have hΨ_norm : ‖Ψ‖ ^ 2 = ‖u‖ ^ 2 := by
    have h := inner_insertMode f f u u
    rw [inner_self_ofReal', inner_self_ofReal', inner_self_ofReal', hf_norm, one_pow,
      Complex.ofReal_one, one_mul] at h
    exact Complex.ofReal_injective h
  have hΦ_norm : ‖Φ‖ ^ 2 = ((n : ℝ) + 1)⁻¹ * ‖u‖ ^ 2 := by
    have h1 : inner ℂ Φ Φ = inner ℂ Ψ Φ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (P Ψ) Ψ
    rw [inner_insert_projection f ⟨u, huF⟩ C_core huC Ψ hΨC,
      inner_self_ofReal', inner_self_ofReal'] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.ofReal_re] at h2
    rw [h2, show ((n : ℂ) + 1)⁻¹ = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.ofReal_re, hΨ_norm]
  let H_op : SpaceSpinL2 S (n + 1) :=
    (P (sectorKinOp S Ψ hΨ2) : SpaceSpinL2 S (n + 1)) + (P Y : SpaceSpinL2 S (n + 1))
  have hH_ae : ∀ᵐ x ∂fermionConfigMeasure S (n + 1),
      H_op x = sectorKinOp S Φ hΦ2 x + (V x : ℂ) * Φ x := by
    filter_upwards [Lp.coeFn_add (P (sectorKinOp S Ψ hΨ2) : SpaceSpinL2 S (n + 1))
        (P Y : SpaceSpinL2 S (n + 1)),
      projection_mul_ae V hV_perm Ψ Y hY] with x h1 h2
    rw [h1, Pi.add_apply, h2, hKΦ]
  obtain ⟨_, hsplit_Φ⟩ := graph_form_split V Φ H_op hΦ2 hH_ae
  have henergy_Φ : (inner ℂ Φ H_op).re =
      ((n : ℝ) + 1)⁻¹ * ((inner ℂ f (probeKinOp S f hf)).re * ‖u‖ ^ 2 +
        (sectorKin S u u).re + (inner ℂ Ψ Y).re) := by
    have a1 : inner ℂ Φ (P (sectorKinOp S Ψ hΨ2) : SpaceSpinL2 S (n + 1)) =
        inner ℂ Ψ (P (sectorKinOp S Ψ hΨ2) : SpaceSpinL2 S (n + 1)) :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ Ψ
    have a2 : inner ℂ Φ (P Y : SpaceSpinL2 S (n + 1)) =
        inner ℂ Ψ (P Y : SpaceSpinL2 S (n + 1)) :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ Ψ
    have hH_in : inner ℂ Φ H_op =
        ((n : ℂ) + 1)⁻¹ * (inner ℂ Ψ (sectorKinOp S Ψ hΨ2) + inner ℂ Ψ Y) := by
      dsimp only [H_op]
      rw [inner_add_right, a1, a2,
        inner_insert_projection f ⟨u, huF⟩ C_core huC _ hKΨC,
        inner_insert_projection f ⟨u, huF⟩ C_core huC Y hYC, mul_add]
    have hKΨ_re : (inner ℂ Ψ (sectorKinOp S Ψ hΨ2)).re =
        (inner ℂ f (probeKinOp S f hf)).re * ‖u‖ ^ 2 + (sectorKin S u u).re := by
      rw [hKΨ, inner_add_right, inner_insertMode, inner_insertMode,
        inner_self_ofReal', inner_self_ofReal', hf_norm, one_pow, Complex.ofReal_one,
        one_mul, mul_comm _ (((‖u‖ ^ 2 : ℝ) : ℂ)), Complex.add_re,
        Complex.re_ofReal_mul, ← re_sectorKin_eq u hu2]
      ring
    rw [hH_in, show ((n : ℂ) + 1)⁻¹ = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.add_re, hKΨ_re]
  have hu_sq_int : Integrable (fun q => ‖u q‖ ^ 2) (fermionConfigMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have hu_norm_int : ‖u‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂fermionConfigMeasure S n := by
    have h := norm_sq_toLp (Lp.memLp u)
    rwa [Lp.toLp_coeFn] at h
  have hU_split : (∫ q, U_hole q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) - E₀ * ‖u‖ ^ 2 =
      ∫ q, (U_hole q - E₀) * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n := by
    have hU_only : Integrable (fun q => U_hole q * ‖u q‖ ^ 2) (fermionConfigMeasure S n) := by
      refine (hU_int.add (hu_sq_int.const_mul E₀)).congr (ae_of_all _ fun q => ?_)
      change (U_hole q - E₀) * ‖u q‖ ^ 2 + E₀ * ‖u q‖ ^ 2 = U_hole q * ‖u q‖ ^ 2
      ring
    rw [hu_norm_int, ← integral_const_mul, ← integral_sub hU_only (hu_sq_int.const_mul E₀)]
    exact integral_congr_ae (ae_of_all _ fun q => by
      change U_hole q * ‖u q‖ ^ 2 - E₀ * ‖u q‖ ^ 2 = (U_hole q - E₀) * ‖u q‖ ^ 2
      ring)
  have hexcess_le :
      (sectorKin S Φ Φ).re + (∫ x, V x * ‖Φ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1)) -
          E₀ * ‖Φ‖ ^ 2 ≤
        ((n : ℝ) + 1)⁻¹ * ((sectorKin S u u).re +
          (∫ q, (U_hole q - E₀) * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) +
          C_ins * ‖u‖ ^ 2) := by
    rw [hsplit_Φ, henergy_Φ, hΦ_norm]
    have hinv_pos : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have hinner_le : ((inner ℂ f (probeKinOp S f hf)).re * ‖u‖ ^ 2 +
          (sectorKin S u u).re + (inner ℂ Ψ Y).re) - E₀ * ‖u‖ ^ 2 ≤
        (sectorKin S u u).re +
          (∫ q, (U_hole q - E₀) * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) +
          C_ins * ‖u‖ ^ 2 := by
      linarith [hpack, hU_split]
    calc ((n : ℝ) + 1)⁻¹ * ((inner ℂ f (probeKinOp S f hf)).re * ‖u‖ ^ 2 +
            (sectorKin S u u).re + (inner ℂ Ψ Y).re) -
          E₀ * (((n : ℝ) + 1)⁻¹ * ‖u‖ ^ 2)
        = ((n : ℝ) + 1)⁻¹ * (((inner ℂ f (probeKinOp S f hf)).re * ‖u‖ ^ 2 +
            (sectorKin S u u).re + (inner ℂ Ψ Y).re) - E₀ * ‖u‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner_le hinv_pos
  -- Symmetric potential transfer for `√F_loc`
  have hsqrtF_eq :
      (∫ x, Real.sqrt (F_loc x) * ‖Φ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1)) =
        ((n : ℝ) + 1)⁻¹ *
          ∫ x, Real.sqrt (F_loc x) * ‖Ψ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1) :=
    symmetric_weight_projection_eq f u huF C_core hfC huC
      (fun x => Real.sqrt (F_loc x)) (Real.continuous_sqrt.measurable.comp hF_meas)
      (Real.sqrt_nonneg B_F)
      (fun x => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hF_bounds x).2)
      (fun σ x => by rw [hF_perm σ x])
  -- Inside gradient lower bound
  have hgrad_low := reinsertion_inside_gradient_lower hb f hf hf_norm hC_sub hfC
    u huF hu2 hu_hole (measurableSet_radialCoreBall S y₀ t)
  -- Cancel `((n : ℝ) + 1)⁻¹ > 0`
  have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hscaled :
      ((n : ℝ) + 1)⁻¹ * ((1 / 4 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3,
          ∫ q, (radialCoreBall S y₀ t).indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S u i d q‖ ^ 2 ∂fermionConfigMeasure S n)) ≤
        ((n : ℝ) + 1)⁻¹ * (((sectorKin S u u).re +
          (∫ q, (U_hole q - E₀) * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n)) +
          (C_ins + C_trial * ((1 + K_cap) ^ 3)) * ‖u‖ ^ 2 +
          C_osc * K_cap *
            ∫ x, Real.sqrt (F_loc x) * ‖Ψ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1)) := by
    have h1 : ((n : ℝ) + 1)⁻¹ * ((1 / 4 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3,
          ∫ q, (radialCoreBall S y₀ t).indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S u i d q‖ ^ 2 ∂fermionConfigMeasure S n)) ≤
        (1 / 4 : ℝ) * (∑ p : Fin (n + 1), ∑ d : Fin 3,
          ∫ x, (radialCoreBall S y₀ t).indicator (fun _ => (1 : ℝ)) (x p).1 *
            ‖hardySectorGradient S Φ p d x‖ ^ 2 ∂fermionConfigMeasure S (n + 1)) := by
      linarith [mul_le_mul_of_nonneg_left hgrad_low (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
    refine h1.trans (hket_Φ.trans ?_)
    rw [hΦ_norm, hsqrtF_eq]
    have hring :
        C_trial * (1 + K_cap) ^ 3 * (((n : ℝ) + 1)⁻¹ * ‖u‖ ^ 2) +
          C_osc * K_cap *
            (((n : ℝ) + 1)⁻¹ *
              ∫ x, Real.sqrt (F_loc x) * ‖Ψ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1)) =
        ((n : ℝ) + 1)⁻¹ * (C_trial * (1 + K_cap) ^ 3 * ‖u‖ ^ 2 +
          C_osc * K_cap *
            ∫ x, Real.sqrt (F_loc x) * ‖Ψ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1)) := by ring
    have hcomb :
        ((n : ℝ) + 1)⁻¹ * ((sectorKin S u u).re +
            (∫ q, (U_hole q - E₀) * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) +
            C_ins * ‖u‖ ^ 2) +
          ((n : ℝ) + 1)⁻¹ * (C_trial * (1 + K_cap) ^ 3 * ‖u‖ ^ 2 +
            C_osc * K_cap *
              ∫ x, Real.sqrt (F_loc x) * ‖Ψ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1)) =
        ((n : ℝ) + 1)⁻¹ * (((sectorKin S u u).re +
            (∫ q, (U_hole q - E₀) * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n)) +
          (C_ins + C_trial * ((1 + K_cap) ^ 3)) * ‖u‖ ^ 2 +
          C_osc * K_cap *
            ∫ x, Real.sqrt (F_loc x) * ‖Ψ x‖ ^ 2 ∂fermionConfigMeasure S (n + 1)) := by ring
    rw [hΦ_norm] at hexcess_le
    linarith [hexcess_le, hring, hcomb]
  exact le_of_mul_le_mul_left hscaled hinv_pos

/-! ## 4. Main Layer A fixed-patch `(1 + N_b)`-weighted kinetic bound -/

theorem fieldEnergy_chargeList_properties {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {l : ℕ} (hl : 1 ≤ l) (E : GroundCell M l hl)
    {b B_nuc b_self : ℝ} (hb : 0 < b) (hb_self : 0 ≤ b_self)
    (hfit : ChartFits (Λ.supercell l hl) (8 * b))
    (hBnuc_bound : ∀ θ : Cell,
      ‖neutralField (Λ.supercell l hl) E.cell.green η (clampedCharges M l hl) θ‖ ≤ B_nuc)
    (hK0_le : symmetricSmearPair (Λ.supercell l hl) E.cell.green η 0 ≤ b_self)
    (c y₀ : Phys) :
    let S := Λ.supercell l hl
    let N := M.q * l ^ 3
    let n := spectators M l
    let hN := particles_succ M hl
    let z₀ := cellPoint S c
    let F_loc : SectorConfig N → ℝ := fun x =>
      WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
        (smearChart S E.cell.green η (chargeList M hl x) (toCoord S y₀))
    let F_rest : SectorConfig n → ℝ := fun q =>
      WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
        (smearChart S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) (toCoord S y₀))
    let B_F : ℝ :=
      2 * B_nuc ^ 2 * volume.real (closedBall (0 : Phys) (4 * b)) +
        2 * ((N : ℝ) ^ 2 * (4 * Real.pi * b_self))
    0 ≤ B_F ∧
      Measurable F_loc ∧
      Measurable F_rest ∧
      (∀ x, 0 ≤ F_loc x ∧ F_loc x ≤ B_F) ∧
      (∀ (π : Equiv.Perm (Fin N)) x, F_loc (x ∘ π) = F_loc x) ∧
      (∀ x : SectorConfig (n + 1),
        F_loc (x ∘ Fin.cast hN) ≤ 3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self) := by
  intro S N n hN z₀ F_loc F_rest B_F
  have hBF_nn : 0 ≤ B_F := by
    have : 0 ≤ volume.real (closedBall (0 : Phys) (4 * b)) := measureReal_nonneg
    dsimp [B_F]
    positivity
  have hF_meas : Measurable F_loc := by
    have hEq : F_loc = fun x =>
        WardShell.fieldEnergy (closedBall (y₀ - c) (4 * b))
          (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) :=
      funext fun x => fieldEnergy_smearChart_shift S E.cell.green_eq η (chargeList M hl x) c y₀ (4 * b)
    rw [hEq]
    exact fieldEnergy_measurable_chargeList M η hl E.cell.green_eq c (y₀ - c) (4 * b)
  have hF_rest_meas : Measurable F_rest :=
    hF_meas.comp ((tagJoin hN).measurable.comp (measurable_const.prodMk measurable_id))
  have hchart_cont : Continuous fun w : Phys => toCell (toCoord S y₀ + toCoord S w) := by
    have hred : Continuous (toCoord S) :=
      (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    exact (continuous_pi fun d => (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_apply d)).comp (continuous_const.add hred)
  have hint_L (L : List (ℝ × Cell)) :
      IntegrableOn (fun v => ‖gradient (smearChart S E.cell.green η L (toCoord S y₀)) v‖ ^ 2)
        (closedBall (0 : Phys) (4 * b)) volume := by
    have hEq : (fun v : Phys =>
          ‖gradient (smearChart S E.cell.green η L (toCoord S y₀)) v‖ ^ 2) =
        fun v : Phys =>
          ‖neutralField S E.cell.green η L (toCell (toCoord S y₀ + toCoord S v))‖ ^ 2 := by
      funext v
      change ‖gradient (fun r => smearedPotential S E.cell.green η L
        (toCell (toCoord S y₀ + toCoord S r))) v‖ ^ 2 = _
      rw [smeared_chart_gradient S E.cell.green_eq η L (toCoord S y₀) v, norm_neg]
    rw [hEq]
    exact (show Continuous (fun v : Phys =>
        ‖neutralField S E.cell.green η L (toCell (toCoord S y₀ + toCoord S v))‖ ^ 2) from
      (((neutralField_continuous S E.cell.green_eq η L).comp hchart_cont).norm).pow
        2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Phys) (4 * b))
  have hF_bounds (x : SectorConfig N) : 0 ≤ F_loc x ∧ F_loc x ≤ B_F := by
    refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
    have hnuc_le : WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
        (smearChart S E.cell.green η (clampedCharges M l hl) (toCoord S y₀)) ≤
        B_nuc ^ 2 * volume.real (closedBall (0 : Phys) (4 * b)) := by
      unfold WardShell.fieldEnergy
      calc (∫ v in closedBall (0 : Phys) (4 * b),
            ‖gradient (smearChart S E.cell.green η (clampedCharges M l hl) (toCoord S y₀)) v‖ ^ 2)
          ≤ ∫ _v in closedBall (0 : Phys) (4 * b), B_nuc ^ 2 := by
            refine setIntegral_mono_on (hint_L _)
              (integrableOn_const (isCompact_closedBall (0 : Phys) (4 * b)).measure_lt_top.ne)
              measurableSet_closedBall fun v _ => ?_
            change ‖gradient (fun r => smearedPotential S E.cell.green η (clampedCharges M l hl)
              (toCell (toCoord S y₀ + toCoord S r))) v‖ ^ 2 ≤ B_nuc ^ 2
            rw [smeared_chart_gradient S E.cell.green_eq η (clampedCharges M l hl)
              (toCoord S y₀) v, norm_neg]
            exact pow_le_pow_left₀ (norm_nonneg _) (hBnuc_bound _) 2
        _ = B_nuc ^ 2 * volume.real (closedBall (0 : Phys) (4 * b)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hel_le : WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
        (smearChart S E.cell.green η (electronCharges x) (toCoord S y₀)) ≤
        (N : ℝ) ^ 2 * (4 * Real.pi * b_self) := by
      refine (fieldEnergy_closedBall_le_torus_of_chartFits hfit (by linarith)
        E.cell.green_eq η (electronCharges x) (toCoord S y₀) 0).trans ?_
      have hlist_sum (θ : Cell) :
          neutralField S E.cell.green η (electronCharges x) θ =
            ∑ p : Fin N, neutralField S E.cell.green η [((-1 : ℝ), (x p).1)] θ := by
        unfold electronCharges
        rw [neutralField_list_eq_sum S E.cell.green_eq η, List.map_ofFn, List.sum_ofFn]
        rfl
      have hpt_el (θ : Cell) :
          ‖neutralField S E.cell.green η (electronCharges x) θ‖ ^ 2 ≤
            (N : ℝ) * ∑ p : Fin N,
              ‖neutralField S E.cell.green η [((-1 : ℝ), (x p).1)] θ‖ ^ 2 := by
        rw [hlist_sum θ]
        have htri := norm_sum_le Finset.univ
          (fun p : Fin N => neutralField S E.cell.green η [((-1 : ℝ), (x p).1)] θ)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
          (f := fun p => ‖neutralField S E.cell.green η [((-1 : ℝ), (x p).1)] θ‖)
        rw [Finset.card_univ, Fintype.card_fin] at hcs
        exact hsq.trans hcs
      have hsingle_int (p : Fin N) :
          Integrable (fun θ : Cell =>
            ‖neutralField S E.cell.green η [((-1 : ℝ), (x p).1)] θ‖ ^ 2) (cellMeasure S) :=
        (show Continuous (fun θ : Cell =>
          ‖neutralField S E.cell.green η [((-1 : ℝ), (x p).1)] θ‖ ^ 2) from
          ((neutralField_continuous S E.cell.green_eq η _).norm).pow
            2).integrable_of_hasCompactSupport (.of_compactSpace _)
      calc (∫ θ, ‖neutralField S E.cell.green η (electronCharges x) θ‖ ^ 2 ∂cellMeasure S)
          ≤ ∫ θ, ((N : ℝ) * ∑ p : Fin N,
              ‖neutralField S E.cell.green η [((-1 : ℝ), (x p).1)] θ‖ ^ 2) ∂cellMeasure S :=
            integral_mono
              ((show Continuous (fun θ : Cell =>
                ‖neutralField S E.cell.green η (electronCharges x) θ‖ ^ 2) from
                ((neutralField_continuous S E.cell.green_eq η _).norm).pow
                  2).integrable_of_hasCompactSupport (.of_compactSpace _))
              ((integrable_finsetSum _ fun p _ => hsingle_int p).const_mul (N : ℝ))
              hpt_el
        _ = (N : ℝ) * ∑ p : Fin N,
              (∫ θ, ‖neutralField S E.cell.green η [((-1 : ℝ), (x p).1)] θ‖ ^ 2
                ∂cellMeasure S) := by
            rw [integral_const_mul, integral_finsetSum _ fun p _ => hsingle_int p]
        _ ≤ (N : ℝ) * ∑ _p : Fin N, (4 * Real.pi * b_self) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (Nat.cast_nonneg N)
            rw [single_source_torus_fieldEnergy_eq S E.cell.green_eq η (-1) (x p).1]
            nlinarith [Real.pi_pos, hK0_le]
        _ = (N : ℝ) ^ 2 * (4 * Real.pi * b_self) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hsplit_F : F_loc x ≤
        2 * WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
            (smearChart S E.cell.green η (clampedCharges M l hl) (toCoord S y₀)) +
          2 * WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
            (smearChart S E.cell.green η (electronCharges x) (toCoord S y₀)) := by
      dsimp only [F_loc]
      unfold WardShell.fieldEnergy
      refine (setIntegral_mono_on (hint_L _)
        (Integrable.add ((hint_L (clampedCharges M l hl)).const_mul 2)
          ((hint_L (electronCharges x)).const_mul 2))
        measurableSet_closedBall fun v _ => ?_).trans_eq ?_
      · change ‖gradient (fun r => smearedPotential S E.cell.green η (chargeList M hl x)
            (toCell (toCoord S y₀ + toCoord S r))) v‖ ^ 2 ≤
          2 * ‖gradient (fun r => smearedPotential S E.cell.green η (clampedCharges M l hl)
            (toCell (toCoord S y₀ + toCoord S r))) v‖ ^ 2 +
          2 * ‖gradient (fun r => smearedPotential S E.cell.green η (electronCharges x)
            (toCell (toCoord S y₀ + toCoord S r))) v‖ ^ 2
        rw [smeared_chart_gradient S E.cell.green_eq η (chargeList M hl x) (toCoord S y₀) v,
          smeared_chart_gradient S E.cell.green_eq η (clampedCharges M l hl) (toCoord S y₀) v,
          smeared_chart_gradient S E.cell.green_eq η (electronCharges x) (toCoord S y₀) v,
          norm_neg, norm_neg, norm_neg]
        have hcl : chargeList M hl x = clampedCharges M l hl ++ electronCharges x := rfl
        rw [hcl, congrFun (neutralField_superpose S E.cell.green_eq η _ _) _, Pi.add_apply]
        have htri := norm_add_le
          (neutralField S E.cell.green η (clampedCharges M l hl)
            (toCell (toCoord S y₀ + toCoord S v)))
          (neutralField S E.cell.green η (electronCharges x)
            (toCell (toCoord S y₀ + toCoord S v)))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg
          (‖neutralField S E.cell.green η (clampedCharges M l hl)
            (toCell (toCoord S y₀ + toCoord S v))‖ -
            ‖neutralField S E.cell.green η (electronCharges x)
              (toCell (toCoord S y₀ + toCoord S v))‖)]
      · change (∫ v in closedBall (0 : Phys) (4 * b),
            (2 * ‖gradient (smearChart S E.cell.green η (clampedCharges M l hl) (toCoord S y₀)) v‖ ^ 2 +
              2 * ‖gradient (smearChart S E.cell.green η (electronCharges x) (toCoord S y₀)) v‖ ^ 2)) = _
        rw [integral_add ((hint_L (clampedCharges M l hl)).const_mul 2)
          ((hint_L (electronCharges x)).const_mul 2), integral_const_mul, integral_const_mul]
    dsimp only [B_F]
    linarith
  have hF_perm (π : Equiv.Perm (Fin N)) (x : SectorConfig N) : F_loc (x ∘ π) = F_loc x := by
    dsimp only [F_loc]
    unfold WardShell.fieldEnergy
    refine setIntegral_congr_fun measurableSet_closedBall fun v _ => ?_
    change ‖gradient (fun r => smearedPotential S E.cell.green η (chargeList M hl (x ∘ π))
        (toCell (toCoord S y₀ + toCoord S r))) v‖ ^ 2 =
      ‖gradient (fun r => smearedPotential S E.cell.green η (chargeList M hl x)
        (toCell (toCoord S y₀ + toCoord S r))) v‖ ^ 2
    rw [smeared_chart_gradient S E.cell.green_eq η (chargeList M hl (x ∘ π)) (toCoord S y₀) v,
      smeared_chart_gradient S E.cell.green_eq η (chargeList M hl x) (toCoord S y₀) v,
      norm_neg, norm_neg]
    have hcl_eq (θ : Cell) :
        smearedCharge S η (chargeList M hl (x ∘ π)) θ =
          smearedCharge S η (chargeList M hl x) θ := by
      unfold smearedCharge chargeList
      simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
        Function.comp_apply]
      rw [Equiv.sum_comp π (fun p : Fin N => (-1 : ℝ) * periodizedSmear S η.profile (θ - (x p).1))]
    have hpot_eq :
        smearedPotential S E.cell.green η (chargeList M hl (x ∘ π)) =
          smearedPotential S E.cell.green η (chargeList M hl x) := by
      funext y
      unfold smearedPotential
      simp_rw [hcl_eq]
    have hnf_eq (θ : Cell) :
        neutralField S E.cell.green η (chargeList M hl (x ∘ π)) θ =
          neutralField S E.cell.green η (chargeList M hl x) θ := by
      unfold neutralField
      rw [hpot_eq]
    rw [hnf_eq]
  have hF_loc_le_rest (x : SectorConfig (n + 1)) :
      F_loc (x ∘ Fin.cast hN) ≤ 3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self := by
    have hx_tag : x ∘ Fin.cast hN = tagJoin hN ((x 0), x ∘ Fin.succ) :=
      (tagJoin_head_tail hN x).symm
    rw [hx_tag]
    let q := x ∘ Fin.succ
    let p_y := toCoord S y₀
    have h3_split :
        F_loc (tagJoin hN ((x 0), q)) ≤
          3 * F_rest q +
            3 * WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
              (smearChart S E.cell.green η [((-1 : ℝ), (x 0).1)] p_y) +
            3 * WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
              (smearChart S E.cell.green η [((-1 : ℝ), z₀)] p_y) := by
      dsimp only [F_loc, F_rest]
      unfold WardShell.fieldEnergy
      refine (setIntegral_mono_on (hint_L _)
        (Integrable.add
          (Integrable.add ((hint_L (chargeList M hl (tagJoin hN ((z₀, 0), q)))).const_mul 3)
            ((hint_L [((-1 : ℝ), (x 0).1)]).const_mul 3))
          ((hint_L [((-1 : ℝ), z₀)]).const_mul 3))
        measurableSet_closedBall fun v _ => ?_).trans_eq ?_
      · let θ := toCell (p_y + toCoord S v)
        change ‖gradient (fun r => smearedPotential S E.cell.green η
            (chargeList M hl (tagJoin hN ((x 0), q))) (toCell (p_y + toCoord S r))) v‖ ^ 2 ≤
          3 * ‖gradient (fun r => smearedPotential S E.cell.green η
            (chargeList M hl (tagJoin hN ((z₀, 0), q))) (toCell (p_y + toCoord S r))) v‖ ^ 2 +
          3 * ‖gradient (fun r => smearedPotential S E.cell.green η [((-1 : ℝ), (x 0).1)]
            (toCell (p_y + toCoord S r))) v‖ ^ 2 +
          3 * ‖gradient (fun r => smearedPotential S E.cell.green η [((-1 : ℝ), z₀)]
            (toCell (p_y + toCoord S r))) v‖ ^ 2
        rw [smeared_chart_gradient S E.cell.green_eq η (chargeList M hl (tagJoin hN ((x 0), q))) p_y v,
          smeared_chart_gradient S E.cell.green_eq η (chargeList M hl (tagJoin hN ((z₀, 0), q))) p_y v,
          smeared_chart_gradient S E.cell.green_eq η [((-1 : ℝ), (x 0).1)] p_y v,
          smeared_chart_gradient S E.cell.green_eq η [((-1 : ℝ), z₀)] p_y v,
          norm_neg, norm_neg, norm_neg, norm_neg]
        have hnf1 := neutralField_chargeList_tagJoin M η hl E.cell.green_eq (x 0).1 (x 0).2 q θ
        have hnf2 := neutralField_chargeList_tagJoin M η hl E.cell.green_eq z₀ 0 q θ
        have hdiff : neutralField S E.cell.green η (chargeList M hl (tagJoin hN ((x 0), q))) θ =
            neutralField S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) θ +
              neutralField S E.cell.green η [((-1 : ℝ), (x 0).1)] θ -
              neutralField S E.cell.green η [((-1 : ℝ), z₀)] θ := by
          rw [hnf1, hnf2]
          abel
        rw [hdiff]
        let a1 := ‖neutralField S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) θ‖
        let a2 := ‖neutralField S E.cell.green η [((-1 : ℝ), (x 0).1)] θ‖
        let a3 := ‖neutralField S E.cell.green η [((-1 : ℝ), z₀)] θ‖
        have htri1 := norm_sub_le
          (neutralField S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) θ +
            neutralField S E.cell.green η [((-1 : ℝ), (x 0).1)] θ)
          (neutralField S E.cell.green η [((-1 : ℝ), z₀)] θ)
        have htri2 := norm_add_le
          (neutralField S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) θ)
          (neutralField S E.cell.green η [((-1 : ℝ), (x 0).1)] θ)
        have htri : ‖neutralField S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) θ +
              neutralField S E.cell.green η [((-1 : ℝ), (x 0).1)] θ -
              neutralField S E.cell.green η [((-1 : ℝ), z₀)] θ‖ ≤ a1 + a2 + a3 := by
          dsimp only [a1, a2, a3]
          linarith
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
      · have h12 : IntegrableOn
            (fun v =>
              3 * ‖gradient (smearChart S E.cell.green η
                (chargeList M hl (tagJoin hN ((z₀, 0), q))) (toCoord S y₀)) v‖ ^ 2 +
              3 * ‖gradient (smearChart S E.cell.green η [((-1 : ℝ), (x 0).1)] (toCoord S y₀)) v‖ ^ 2)
            (closedBall (0 : Phys) (4 * b)) volume :=
          ((hint_L (chargeList M hl (tagJoin hN ((z₀, 0), q)))).const_mul 3).add
            ((hint_L [((-1 : ℝ), (x 0).1)]).const_mul 3)
        change (∫ v in closedBall (0 : Phys) (4 * b),
            ((3 * ‖gradient (smearChart S E.cell.green η
                (chargeList M hl (tagJoin hN ((z₀, 0), q))) (toCoord S y₀)) v‖ ^ 2 +
              3 * ‖gradient (smearChart S E.cell.green η [((-1 : ℝ), (x 0).1)] (toCoord S y₀)) v‖ ^ 2) +
              3 * ‖gradient (smearChart S E.cell.green η [((-1 : ℝ), z₀)] (toCoord S y₀)) v‖ ^ 2)) = _
        rw [integral_add h12 ((hint_L [((-1 : ℝ), z₀)]).const_mul 3),
          integral_add ((hint_L (chargeList M hl (tagJoin hN ((z₀, 0), q)))).const_mul 3)
            ((hint_L [((-1 : ℝ), (x 0).1)]).const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
    have hs1 := single_source_fieldEnergy_le_of_chartFits (R := 4 * b) hfit (by linarith)
      E.cell.green_eq η (-1) (x 0).1 p_y 0
    have hs2 := single_source_fieldEnergy_le_of_chartFits (R := 4 * b) hfit (by linarith)
      E.cell.green_eq η (-1) z₀ p_y 0
    nlinarith [Real.pi_pos, hK0_le]
  exact ⟨hBF_nn, hF_meas, hF_rest_meas, hF_bounds, hF_perm, hF_loc_le_rest⟩

theorem slice_weighted_kinetic_product_step {S : Lattice} {n : ℕ}
    {b lo : ℝ} (hb : 0 < b) (y₀ : Phys)
    (hlo1 : b ≤ lo) (hlo2 : lo + b / 4 ≤ (7 / 4 : ℝ) * b)
    (g_fam : ShellSelection.Index n → Rep n)
    (G_fam : ∀ α : ShellSelection.Index n, Derivatives S (g_fam α))
    (hraw_lower_q : ∀ q : SectorConfig n,
      (1 + taggedCount (radialCoreBall S y₀ b) q) / 8 ≤
        ∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2)
    (w : SpaceSpinL2 S n) (hw2 : sectorMemH2 S w) :
    let μ_n := fermionConfigMeasure S n
    let U_b : Set Cell := radialCoreBall S y₀ b
    let lhs_fn (q : SectorConfig n) : ℝ :=
      (1 + taggedCount U_b q) *
        ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2
    (∀ q, 0 ≤ lhs_fn q) ∧
      Integrable lhs_fn μ_n ∧
      (1 / 8 : ℝ) * (∫ q, lhs_fn q ∂μ_n) ≤
        2 * (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          (∑ i : Fin n, ∑ d : Fin 3,
            ∫ q, (radialCoreBall S y₀ (stripRadius lo b α.2)).indicator
              (fun _ => (1 : ℝ)) (q i).1 *
              ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2 ∂μ_n)) +
        2 * (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) := by
  intro μ_n U_b lhs_fn
  have hUb_meas : MeasurableSet U_b := measurableSet_radialCoreBall S y₀ b
  have hlhs_nn (q : SectorConfig n) : 0 ≤ lhs_fn q :=
    mul_nonneg (by linarith [LocalBudget.taggedCount_nonneg U_b q])
      (Finset.sum_nonneg fun i _ =>
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hlhs_int : Integrable lhs_fn μ_n := by
    have hgrad_sum_int : Integrable
        (fun q => ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2) μ_n := by
      refine integrable_finsetSum _ fun i _ => ?_
      have hs : Integrable (fun q => ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2) μ_n :=
        integrable_finsetSum _ fun d _ =>
          (memLp_two_iff_integrable_sq_norm
            (Lp.aestronglyMeasurable (hardySectorGradient S w i d))).1
            (Lp.memLp (hardySectorGradient S w i d))
      refine hs.mono'
        (((measurable_const.indicator hUb_meas).comp
          (measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable.mul hs.1)
        (ae_of_all _ fun q => ?_)
      have hi0 : 0 ≤ U_b.indicator (fun _ => (1 : ℝ)) (q i).1 :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hi1 : U_b.indicator (fun _ => (1 : ℝ)) (q i).1 ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) _
      have hsnn : 0 ≤ ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi0 hsnn)]
      exact mul_le_of_le_one_left hsnn hi1
    refine hgrad_sum_int.bdd_mul (c := 1 + (n : ℝ))
      ((measurable_taggedCount hUb_meas).const_add 1).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [LocalBudget.taggedCount_nonneg U_b q])]
    linarith [LocalBudget.taggedCount_le_card U_b q]
  have hprod_ae : ∀ (α : ShellSelection.Index n) (i : Fin n) (d : Fin 3),
      ∀ᵐ q ∂μ_n,
        (g_fam α q) ^ 2 * (U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S w i d q‖ ^ 2) ≤
          2 * ((radialCoreBall S y₀ (stripRadius lo b α.2)).indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2) +
          2 * (((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2) := by
    intro α i d
    have hdir : hardySectorGradient S (mult S (g_fam α) w) i d =
        mult S ((G_fam α).d i d) w + mult S (g_fam α) (hardySectorGradient S w i d) :=
      (GateKinetic.directional_product S (G_fam α) w hw2 i d).1
    have hdir_ae : ⇑(hardySectorGradient S (mult S (g_fam α) w) i d) =ᵐ[μ_n]
        ⇑(mult S ((G_fam α).d i d) w + mult S (g_fam α) (hardySectorGradient S w i d)) := by
      rw [hdir]
    filter_upwards [hdir_ae,
      Lp.coeFn_add (mult S ((G_fam α).d i d) w)
        (mult S (g_fam α) (hardySectorGradient S w i d)),
      mult_ae S ((G_fam α).d i d) w,
      mult_ae S (g_fam α) (hardySectorGradient S w i d)] with q h1 h2 h3 h4
    have hsub_eq : (g_fam α q : ℂ) * hardySectorGradient S w i d q =
        hardySectorGradient S (mult S (g_fam α) w) i d q -
          ((G_fam α).d i d q : ℂ) * w q := by
      rw [h1, h2, Pi.add_apply, h3, h4]
      ring
    have hnorm_le : (g_fam α q) ^ 2 * ‖hardySectorGradient S w i d q‖ ^ 2 ≤
        2 * ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2 +
          2 * (((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2) := by
      have hlhs : ‖(g_fam α q : ℂ) * hardySectorGradient S w i d q‖ ^ 2 =
          (g_fam α q) ^ 2 * ‖hardySectorGradient S w i d q‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hrhs2 : ‖((G_fam α).d i d q : ℂ) * w q‖ ^ 2 =
          ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [← hlhs, hsub_eq, ← hrhs2]
      have htri := norm_sub_le (hardySectorGradient S (mult S (g_fam α) w) i d q)
        (((G_fam α).d i d q : ℂ) * w q)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ -
        ‖((G_fam α).d i d q : ℂ) * w q‖)]
    have hUb_sub : U_b ⊆ radialCoreBall S y₀ (stripRadius lo b α.2) :=
      radialCoreBall_mono S (by simp only [dist_self, add_zero]; linarith [(stripRadius_bounds hb hlo1 hlo2 α.2).1])
    have hi0 : 0 ≤ U_b.indicator (fun _ => (1 : ℝ)) (q i).1 :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have hi_mono : U_b.indicator (fun _ => (1 : ℝ)) (q i).1 ≤
        (radialCoreBall S y₀ (stripRadius lo b α.2)).indicator (fun _ => (1 : ℝ)) (q i).1 :=
      indicator_le_indicator_of_subset hUb_sub (fun _ => zero_le_one) _
    have hmul := mul_le_mul_of_nonneg_left hnorm_le hi0
    calc (g_fam α q) ^ 2 * (U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S w i d q‖ ^ 2)
        = U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ((g_fam α q) ^ 2 * ‖hardySectorGradient S w i d q‖ ^ 2) := by ring
      _ ≤ U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
            (2 * ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2 +
              2 * (((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2)) := hmul
      _ ≤ 2 * ((radialCoreBall S y₀ (stripRadius lo b α.2)).indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2) +
          2 * (((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2) := by
          have hi1 : U_b.indicator (fun _ => (1 : ℝ)) (q i).1 ≤ 1 :=
            indicator_le_self' (fun _ _ => zero_le_one) _
          nlinarith [mul_le_mul_of_nonneg_right hi_mono
            (sq_nonneg ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖),
            mul_nonneg (sq_nonneg ((G_fam α).d i d q)) (sq_nonneg ‖w q‖)]
  have hgrad_u_int (α : ShellSelection.Index n) (i : Fin n) (d : Fin 3) :
      Integrable (fun q =>
        (radialCoreBall S y₀ (stripRadius lo b α.2)).indicator (fun _ => (1 : ℝ)) (q i).1 *
          ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2) μ_n := by
    have hs := (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (hardySectorGradient S (mult S (g_fam α) w) i d))).1
      (Lp.memLp (hardySectorGradient S (mult S (g_fam α) w) i d))
    refine hs.mono'
      (((measurable_const.indicator (measurableSet_radialCoreBall S y₀ _)).comp
        (measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable.mul hs.1)
      (ae_of_all _ fun q => ?_)
    have hi0 : 0 ≤ (radialCoreBall S y₀ (stripRadius lo b α.2)).indicator (fun _ => (1 : ℝ))
        (q i).1 := indicator_nonneg (fun _ _ => zero_le_one) _
    have hi1 : (radialCoreBall S y₀ (stripRadius lo b α.2)).indicator (fun _ => (1 : ℝ))
        (q i).1 ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi0 (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) hi1
  refine ⟨hlhs_nn, hlhs_int, ?_⟩
  have hall_prod : ∀ᵐ q ∂μ_n, ∀ (α : ShellSelection.Index n) (i : Fin n) (d : Fin 3),
      (g_fam α q) ^ 2 * (U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ‖hardySectorGradient S w i d q‖ ^ 2) ≤
        2 * ((radialCoreBall S y₀ (stripRadius lo b α.2)).indicator (fun _ => (1 : ℝ)) (q i).1 *
          ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2) +
        2 * (((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2) := by
    rw [ae_all_iff]; intro α; rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro d
    exact hprod_ae α i d
  let rhs1 (q : SectorConfig n) : ℝ :=
    ∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
      ∑ i : Fin n, ∑ d : Fin 3,
        (2 * ((radialCoreBall S y₀ (stripRadius lo b α.2)).indicator
            (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2) +
          2 * (((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2))
  have hrhs1_int : Integrable rhs1 μ_n :=
    integrable_finsetSum _ fun α _ =>
      (integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun d _ =>
          integrable_add_fn ((hgrad_u_int α i d).const_mul 2)
            ((integrable_gate_sq ((G_fam α).d i d) w).const_mul 2)).const_mul _
  have hae_le : (fun q => (1 / 8 : ℝ) * lhs_fn q) ≤ᵐ[μ_n] rhs1 := by
    filter_upwards [hall_prod] with q hq
    have hsum_w_nn : 0 ≤ ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
        ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2 :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc (1 / 8 : ℝ) * lhs_fn q
        = ((1 + taggedCount U_b q) / 8) *
            (∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
              ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2) := by
          dsimp only [lhs_fn]; ring
      _ ≤ (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
            (∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
              ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hraw_lower_q q) hsum_w_nn
      _ = ∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            ∑ i : Fin n, ∑ d : Fin 3,
              ((g_fam α q) ^ 2 * (U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                ‖hardySectorGradient S w i d q‖ ^ 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [mul_assoc, Finset.mul_sum]
          refine congrArg ((2 : ℝ) ^ α.1.val * ·) (Finset.sum_congr rfl fun i _ => ?_)
          rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => mul_assoc _ _ _
      _ ≤ rhs1 q :=
          Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hq α i d)
            (by positivity)
  rw [← integral_const_mul]
  refine (integral_mono_ae (hlhs_int.const_mul (1 / 8)) hrhs1_int hae_le).trans_eq ?_
  dsimp only [rhs1]
  rw [integral_finsetSum _ fun α _ =>
    (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun d _ =>
        integrable_add_fn ((hgrad_u_int α i d).const_mul 2)
          ((integrable_gate_sq ((G_fam α).d i d) w).const_mul 2)).const_mul _]
  have hsplit_α (α : ShellSelection.Index n) :
      (∫ q, (2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3,
            (2 * ((radialCoreBall S y₀ (stripRadius lo b α.2)).indicator
                (fun _ => (1 : ℝ)) (q i).1 *
                ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2) +
              2 * (((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2)) ∂μ_n) =
        2 * ((2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3,
            ∫ q, (radialCoreBall S y₀ (stripRadius lo b α.2)).indicator
              (fun _ => (1 : ℝ)) (q i).1 *
              ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2 ∂μ_n) +
        2 * ((2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) := by
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun d _ =>
          integrable_add_fn ((hgrad_u_int α i d).const_mul 2)
            ((integrable_gate_sq ((G_fam α).d i d) w).const_mul 2)]
    simp_rw [norm_sq_mult]
    have hi_eq (i : Fin n) :
        (∫ q, (∑ d : Fin 3,
            (2 * ((radialCoreBall S y₀ (stripRadius lo b α.2)).indicator
                (fun _ => (1 : ℝ)) (q i).1 *
                ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2) +
              2 * (((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2))) ∂μ_n) =
          2 * (∑ d : Fin 3,
            ∫ q, (radialCoreBall S y₀ (stripRadius lo b α.2)).indicator
              (fun _ => (1 : ℝ)) (q i).1 *
              ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2 ∂μ_n) +
          2 * (∑ d : Fin 3, ∫ q, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n) := by
      rw [integral_finsetSum _ fun d _ =>
        integrable_add_fn ((hgrad_u_int α i d).const_mul 2)
          ((integrable_gate_sq ((G_fam α).d i d) w).const_mul 2)]
      have hd_eq (d : Fin 3) :
          (∫ q, (2 * ((radialCoreBall S y₀ (stripRadius lo b α.2)).indicator
                (fun _ => (1 : ℝ)) (q i).1 *
                ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2) +
              2 * (((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2)) ∂μ_n) =
            2 * (∫ q, (radialCoreBall S y₀ (stripRadius lo b α.2)).indicator
                (fun _ => (1 : ℝ)) (q i).1 *
                ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2 ∂μ_n) +
            2 * (∫ q, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n) := by
        rw [integral_add ((hgrad_u_int α i d).const_mul 2)
          ((integrable_gate_sq ((G_fam α).d i d) w).const_mul 2),
          integral_const_mul, integral_const_mul]
      simp_rw [hd_eq]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [hi_eq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp_rw [hsplit_α]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem slice_weighted_kinetic_of_gateFamily {S : Lattice} {n : ℕ}
    {b lo C_ins C_trial C_osc C_dims C_cnt_grad C_sh b_self B_F : ℝ}
    (hb : 0 < b) (hC_ins : 0 ≤ C_ins) (hC_trial : 0 ≤ C_trial) (hC_osc : 0 ≤ C_osc)
    (hC_dims : 0 ≤ C_dims) (hC_cnt_grad : 0 ≤ C_cnt_grad) (hC_sh : 0 ≤ C_sh)
    (hb_self : 0 ≤ b_self) (_hBF_nn : 0 ≤ B_F)
    (y₀ : Phys) (hlo1 : b ≤ lo) (hlo2 : lo + b / 4 ≤ (7 / 4 : ℝ) * b)
    (g_fam : ShellSelection.Index n → Rep n)
    (G_fam : ∀ α : ShellSelection.Index n, Derivatives S (g_fam α))
    (hraw_lower_q : ∀ q : SectorConfig n,
      (1 + taggedCount (radialCoreBall S y₀ b) q) / 8 ≤
        ∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2)
    (hraw_sum_10_q : ∀ q : SectorConfig n,
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) ≤
        10 * (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q))
    (hims_q : ∀ q : SectorConfig n,
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2) ≤
        C_dims * ((C_cnt_grad + C_sh) / b ^ 2) *
          (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 3)
    (hactive : ∀ (α : ShellSelection.Index n) (q : SectorConfig n),
      g_fam α q ≠ 0 →
        (2 : ℝ) ^ α.1.val ≤ 2 * (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q))
    (F_rest : SectorConfig n → ℝ) (hF_rest_meas : Measurable F_rest)
    (hF_rest_bounds : ∀ q : SectorConfig n, 0 ≤ F_rest q ∧ F_rest q ≤ B_F)
    (w R_w : SpaceSpinL2 S n) (hw2 : sectorMemH2 S w)
    (hα_bound : ∀ α : ShellSelection.Index n,
      (∑ i : Fin n, ∑ d : Fin 3,
        ∫ q, (radialCoreBall S y₀ (stripRadius lo b α.2)).indicator
          (fun _ => (1 : ℝ)) (q i).1 *
          ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2
          ∂fermionConfigMeasure S n) ≤
        4 * ((∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖) ∂fermionConfigMeasure S n) +
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) +
          (C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) * ‖mult S (g_fam α) w‖ ^ 2 +
          C_osc * (4 * (2 : ℝ) ^ α.1.val) *
            ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
              ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂fermionConfigMeasure S n)) :
    let K_cnt4 : ℝ :=
      64 * (5 + 10 * C_ins + 7290 * C_trial + 40 * C_osc +
        6 * C_dims * ((C_cnt_grad + C_sh) / b ^ 2))
    let K_res : ℝ := 320
    let K_self : ℝ := 64 * (40 * C_osc * (24 * Real.pi * b_self))
    let K_fld : ℝ := 64 * (120 * C_osc)
    (∫⁻ q, ENNReal.ofReal
        ((1 + taggedCount (radialCoreBall S y₀ b) q) *
          ∑ i : Fin n, (radialCoreBall S y₀ b).indicator (fun _ => (1 : ℝ)) (q i).1 *
            ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2)
        ∂fermionConfigMeasure S n) ≤
      ENNReal.ofReal (K_cnt4 *
        ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 4) * ‖w q‖ ^ 2
          ∂fermionConfigMeasure S n) +
      ENNReal.ofReal (K_res * ‖R_w‖ ^ 2) +
      ENNReal.ofReal (K_self * ‖w‖ ^ 2) +
      ENNReal.ofReal K_fld *
        ∫⁻ q, ENNReal.ofReal (‖w q‖ ^ 2) * ENNReal.ofReal (F_rest q)
          ∂fermionConfigMeasure S n := by
  intro K_cnt4 K_res K_self K_fld
  let μ_n := fermionConfigMeasure S n
  let U_b : Set Cell := radialCoreBall S y₀ b
  let lhs_fn (q : SectorConfig n) : ℝ :=
    (1 + taggedCount U_b q) *
      ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
        ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2
  obtain ⟨hlhs_nn', hlhs_int', hstep1'⟩ :=
    slice_weighted_kinetic_product_step hb y₀ hlo1 hlo2 g_fam G_fam hraw_lower_q w hw2
  have hlhs_nn : ∀ q, 0 ≤ lhs_fn q := hlhs_nn'
  have hlhs_int : Integrable lhs_fn μ_n := hlhs_int'
  have hstep1 :
      (1 / 8 : ℝ) * (∫ q, lhs_fn q ∂μ_n) ≤
        2 * (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          (∑ i : Fin n, ∑ d : Fin 3,
            ∫ q, (radialCoreBall S y₀ (stripRadius lo b α.2)).indicator
              (fun _ => (1 : ℝ)) (q i).1 *
              ‖hardySectorGradient S (mult S (g_fam α) w) i d q‖ ^ 2 ∂μ_n)) +
        2 * (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) := hstep1'
  have hK_cnt4 : 0 ≤ K_cnt4 := by dsimp [K_cnt4]; positivity
  have hK_res : 0 ≤ K_res := by dsimp [K_res]; positivity
  have hK_self : 0 ≤ K_self := by dsimp [K_self]; positivity
  have hK_fld : 0 ≤ K_fld := by dsimp [K_fld]; positivity
  have hw_sq_int : Integrable (fun q => ‖w q‖ ^ 2) μ_n :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  have hRw_sq_int' : Integrable (fun q => ‖R_w q‖ ^ 2) μ_n :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable R_w)).1 (Lp.memLp R_w)
  let N_4b (q : SectorConfig n) : ℝ := taggedCount (radialCoreBall S y₀ (4 * b)) q
  have hN4b_nn (q : SectorConfig n) : 0 ≤ N_4b q :=
    LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ (4 * b)) q
  have hcnt4_slice_int : Integrable (fun q => (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2) μ_n := by
    refine hw_sq_int.bdd_mul (c := (1 + (n : ℝ)) ^ 4)
      (((measurable_taggedCount
        (measurableSet_radialCoreBall S y₀ (4 * b))).const_add 1).pow_const
        4).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    have hnn : 0 ≤ 1 + N_4b q := by
      linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ (4 * b)) q]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 4)]
    dsimp only [N_4b]
    exact pow_le_pow_left₀ hnn
      (by linarith [LocalBudget.taggedCount_le_card (radialCoreBall S y₀ (4 * b)) q]) 4
  have hF_rest_slice_int : Integrable (fun q => F_rest q * ‖w q‖ ^ 2) μ_n := by
    refine hw_sq_int.bdd_mul (c := B_F) hF_rest_meas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    have hfb := hF_rest_bounds q
    rw [Real.norm_eq_abs, abs_of_nonneg hfb.1]
    exact hfb.2
  have hsum_res :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        ∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖) ∂μ_n) ≤
        5 * (∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) + 5 * ‖R_w‖ ^ 2 := by
    have hwr_int : Integrable (fun q => ‖w q‖ * ‖R_w q‖) μ_n := by
      have h1 : Integrable (fun q => (1 / 2 : ℝ) * (‖w q‖ ^ 2 + ‖R_w q‖ ^ 2)) μ_n :=
        (hw_sq_int.add hRw_sq_int').const_mul (1 / 2)
      refine h1.mono'
        ((Lp.aestronglyMeasurable w).norm.mul (Lp.aestronglyMeasurable R_w).norm)
        (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hsq := sq_nonneg (‖w q‖ - ‖R_w q‖)
      have hid : (1 / 2 : ℝ) * (‖w q‖ ^ 2 + ‖R_w q‖ ^ 2) - ‖w q‖ * ‖R_w q‖ =
          (1 / 2 : ℝ) * (‖w q‖ - ‖R_w q‖) ^ 2 := by ring
      linarith only [hsq, hid]
    have hg_wr_int (α : ShellSelection.Index n) :
        Integrable (fun q => (2 : ℝ) ^ α.1.val * ((g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖))) μ_n := by
      refine (hwr_int.bdd_mul (c := ‖g_fam α‖ ^ 2)
        ((g_fam α).continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun q => ?_)).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hc := (g_fam α).norm_coe_le_norm q
      rw [Real.norm_eq_abs] at hc
      exact (sq_abs (g_fam α q)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc 2)
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun α _ => hg_wr_int α]
    have hRw_norm_eq : ‖R_w‖ ^ 2 = ∫ q, ‖R_w q‖ ^ 2 ∂μ_n := by
      have h := norm_sq_toLp (Lp.memLp R_w)
      rwa [Lp.toLp_coeFn] at h
    rw [hRw_norm_eq]
    refine (integral_mono (integrable_finsetSum _ fun α _ => hg_wr_int α)
      (integrable_add_fn (hcnt4_slice_int.const_mul 5) (hRw_sq_int'.const_mul 5))
      fun q => ?_).trans_eq
      (by rw [integral_add (hcnt4_slice_int.const_mul 5) (hRw_sq_int'.const_mul 5),
        integral_const_mul, integral_const_mul])
    dsimp only
    have hpull : (∑ α : ShellSelection.Index n,
          (2 : ℝ) ^ α.1.val * ((g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖))) =
        (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
          (‖w q‖ * ‖R_w q‖) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    have h10 := hraw_sum_10_q q
    have hnn_N : 0 ≤ N_4b q := hN4b_nn q
    have h2_le_4 : (1 + N_4b q) ^ 2 ≤ (1 + N_4b q) ^ 4 :=
      pow_le_pow_right₀ (by linarith only [hnn_N]) (by norm_num)
    calc (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) * (‖w q‖ * ‖R_w q‖)
        ≤ (10 * (1 + N_4b q)) * (‖w q‖ * ‖R_w q‖) :=
          mul_le_mul_of_nonneg_right h10 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ 5 * ((1 + N_4b q) ^ 2 * ‖w q‖ ^ 2) + 5 * ‖R_w q‖ ^ 2 := by
          have hsq := sq_nonneg ((1 + N_4b q) * ‖w q‖ - ‖R_w q‖)
          have hid : 5 * ((1 + N_4b q) ^ 2 * ‖w q‖ ^ 2) + 5 * ‖R_w q‖ ^ 2 -
              (10 * (1 + N_4b q)) * (‖w q‖ * ‖R_w q‖) =
              5 * ((1 + N_4b q) * ‖w q‖ - ‖R_w q‖) ^ 2 := by ring
          linarith only [hsq, hid]
      _ ≤ 5 * ((1 + N_4b q) ^ 4 * ‖w q‖ ^ 2) + 5 * ‖R_w q‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right h2_le_4 (sq_nonneg ‖w q‖)
          linarith only [hm]
  have hsum_ims :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        ∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) ≤
        (C_dims * ((C_cnt_grad + C_sh) / b ^ 2)) *
          ∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n := by
    simp_rw [norm_sq_mult]
    have hswap : (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3, ∫ q, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n) =
        ∫ q, (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2) * ‖w q‖ ^ 2 ∂μ_n := by
      have hint_α (α : ShellSelection.Index n) :
          Integrable (fun q => (2 : ℝ) ^ α.1.val *
            (∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2)) μ_n :=
        (integrable_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun d _ =>
            integrable_gate_sq ((G_fam α).d i d) w).const_mul _
      have heq_α (α : ShellSelection.Index n) :
          (2 : ℝ) ^ α.1.val *
            (∑ i : Fin n, ∑ d : Fin 3, ∫ q, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n) =
          ∫ q, (2 : ℝ) ^ α.1.val *
            (∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n := by
        rw [integral_const_mul,
          integral_finsetSum _ fun i _ =>
            integrable_finsetSum _ fun d _ => integrable_gate_sq ((G_fam α).d i d) w]
        refine congrArg ((2 : ℝ) ^ α.1.val * ·) (Finset.sum_congr rfl fun i _ => ?_)
        exact (integral_finsetSum _ fun d _ => integrable_gate_sq ((G_fam α).d i d) w).symm
      simp_rw [heq_α]
      rw [← integral_finsetSum _ fun α _ => hint_α α]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      exact congrArg ((2 : ℝ) ^ α.1.val * ·)
        (Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm)
    rw [hswap, ← integral_const_mul]
    refine integral_mono
      (by
        have hint_α (α : ShellSelection.Index n) :
            Integrable (fun q => ((2 : ℝ) ^ α.1.val *
              ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2) * ‖w q‖ ^ 2) μ_n := by
          have heq : (fun q => ((2 : ℝ) ^ α.1.val *
                ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2) * ‖w q‖ ^ 2) =
              fun q => (2 : ℝ) ^ α.1.val *
                (∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2) := by
            funext q
            rw [mul_assoc, Finset.sum_mul]
            exact congrArg ((2 : ℝ) ^ α.1.val * ·)
              (Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _)
          rw [heq]
          exact (integrable_finsetSum _ fun i _ =>
            integrable_finsetSum _ fun d _ =>
              integrable_gate_sq ((G_fam α).d i d) w).const_mul _
        exact (integrable_finsetSum _ fun α _ => hint_α α).congr
          (ae_of_all _ fun q => (Finset.sum_mul _ _ _).symm))
      (hcnt4_slice_int.const_mul _) fun q => ?_
    dsimp only
    have h3_le_4 : (1 + N_4b q) ^ 3 ≤ (1 + N_4b q) ^ 4 :=
      pow_le_pow_right₀ (by linarith only [hN4b_nn q]) (by norm_num)
    have hims := hims_q q
    calc (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2) * ‖w q‖ ^ 2
        ≤ (C_dims * ((C_cnt_grad + C_sh) / b ^ 2) * (1 + N_4b q) ^ 3) * ‖w q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hims (sq_nonneg _)
      _ = C_dims * ((C_cnt_grad + C_sh) / b ^ 2) * ((1 + N_4b q) ^ 3 * ‖w q‖ ^ 2) := by ring
      _ ≤ C_dims * ((C_cnt_grad + C_sh) / b ^ 2) * ((1 + N_4b q) ^ 4 * ‖w q‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3_le_4 (sq_nonneg ‖w q‖))
            (by positivity)
  have hsum_mass :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        ((C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) * ‖mult S (g_fam α) w‖ ^ 2)) ≤
        (10 * C_ins + 7290 * C_trial) * ∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n := by
    simp_rw [norm_sq_mult, ← integral_const_mul]
    rw [← integral_finsetSum _ fun α _ =>
      ((integrable_gate_sq (g_fam α) w).const_mul _).const_mul _]
    refine integral_mono
      (integrable_finsetSum _ fun α _ =>
        ((integrable_gate_sq (g_fam α) w).const_mul _).const_mul _)
      (hcnt4_slice_int.const_mul _) fun q => ?_
    dsimp only
    have hcap_on_active (α : ShellSelection.Index n) :
        (g_fam α q) ^ 2 * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3) ≤
          (g_fam α q) ^ 2 * (729 * (1 + N_4b q) ^ 3) := by
      by_cases hg0 : g_fam α q = 0
      · simp [hg0]
      · have h2j := hactive α q hg0
        dsimp only [N_4b]
        have hcap1 : 1 + 4 * (2 : ℝ) ^ α.1.val ≤
            9 * (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) := by
          linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ (4 * b)) q]
        have hpow := pow_le_pow_left₀ (by positivity) hcap1 3
        have h729 : (9 * (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q)) ^ 3 =
            729 * (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 3 := by ring
        rw [h729] at hpow
        exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    have hsum_pt :
        (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          ((C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
            ((g_fam α q) ^ 2 * ‖w q‖ ^ 2))) ≤
          (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
            ((C_ins + C_trial * (729 * (1 + N_4b q) ^ 3)) * ‖w q‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun α _ => ?_
      calc (2 : ℝ) ^ α.1.val *
            ((C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
              ((g_fam α q) ^ 2 * ‖w q‖ ^ 2))
          = ((2 : ℝ) ^ α.1.val * ‖w q‖ ^ 2) *
              (C_ins * (g_fam α q) ^ 2 +
                C_trial * ((g_fam α q) ^ 2 * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3))) := by ring
        _ ≤ ((2 : ℝ) ^ α.1.val * ‖w q‖ ^ 2) *
              (C_ins * (g_fam α q) ^ 2 +
                C_trial * ((g_fam α q) ^ 2 * (729 * (1 + N_4b q) ^ 3))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcap_on_active α) hC_trial))
              (mul_nonneg (by positivity) (sq_nonneg _))
        _ = ((2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
              ((C_ins + C_trial * (729 * (1 + N_4b q) ^ 3)) * ‖w q‖ ^ 2) := by ring
    have h10 := hraw_sum_10_q q
    have h1_le_3 : (1 : ℝ) ≤ (1 + N_4b q) ^ 3 := by
      have hnn : 0 ≤ N_4b q := hN4b_nn q
      have h1 : 1 ≤ 1 + N_4b q := by linarith
      have hpow := pow_le_pow_left₀ zero_le_one h1 3
      rwa [one_pow] at hpow
    refine hsum_pt.trans ?_
    calc (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
          ((C_ins + C_trial * (729 * (1 + N_4b q) ^ 3)) * ‖w q‖ ^ 2)
        ≤ (10 * (1 + N_4b q)) *
            ((C_ins * (1 + N_4b q) ^ 3 + C_trial * (729 * (1 + N_4b q) ^ 3)) * ‖w q‖ ^ 2) := by
          have hnn_N : 0 ≤ N_4b q := hN4b_nn q
          have hnn_1N : 0 ≤ 1 + N_4b q := by linarith
          have hnn_rhs : 0 ≤ ((C_ins + C_trial * (729 * (1 + N_4b q) ^ 3)) * ‖w q‖ ^ 2) :=
            mul_nonneg (add_nonneg hC_ins (mul_nonneg hC_trial
              (mul_nonneg (by norm_num) (pow_nonneg hnn_1N 3)))) (sq_nonneg ‖w q‖)
          have hnn_10 : 0 ≤ 10 * (1 + N_4b q) := mul_nonneg (by norm_num) hnn_1N
          refine mul_le_mul h10 ?_ hnn_rhs hnn_10
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖w q‖)
          exact add_le_add (le_mul_of_one_le_right hC_ins h1_le_3) le_rfl
      _ = (10 * C_ins + 7290 * C_trial) * ((1 + N_4b q) ^ 4 * ‖w q‖ ^ 2) := by ring
  have hsum_osc :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        (C_osc * (4 * (2 : ℝ) ^ α.1.val) *
          ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
            ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n)) ≤
        (40 * C_osc) * (∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) +
          (40 * C_osc * (24 * Real.pi * b_self)) * ‖w‖ ^ 2 +
          (120 * C_osc) * ∫ q, F_rest q * ‖w q‖ ^ 2 ∂μ_n := by
    have hF_rest_bdd (q : SectorConfig n) :
        Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) ≤
          Real.sqrt (3 * B_F + 24 * Real.pi * b_self) :=
      Real.sqrt_le_sqrt (by linarith [(hF_rest_bounds q).2])
    have hint_osc_α (α : ShellSelection.Index n) :
        Integrable (fun q => (2 : ℝ) ^ α.1.val *
          (C_osc * (4 * (2 : ℝ) ^ α.1.val) *
            (Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
              ((g_fam α q) ^ 2 * ‖w q‖ ^ 2)))) μ_n := by
      have hsqrt_meas :
          Measurable (fun q => Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self)) :=
        Real.continuous_sqrt.measurable.comp ((hF_rest_meas.const_mul 3).add measurable_const)
      refine (((integrable_gate_sq (g_fam α) w).bdd_mul
        (c := Real.sqrt (3 * B_F + 24 * Real.pi * b_self))
        hsqrt_meas.aestronglyMeasurable
        (ae_of_all _ fun q => ?_)).const_mul _).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hF_rest_bdd q
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun α _ => hint_osc_α α]
    have hw_norm_eq : ‖w‖ ^ 2 = ∫ q, ‖w q‖ ^ 2 ∂μ_n := by
      have h := norm_sq_toLp (Lp.memLp w)
      rwa [Lp.toLp_coeFn] at h
    rw [hw_norm_eq]
    have h12 : Integrable
        (fun q => 40 * C_osc * ((1 + N_4b q) ^ 4 * ‖w q‖ ^ 2) +
          40 * C_osc * (24 * Real.pi * b_self) * ‖w q‖ ^ 2) μ_n :=
      integrable_add_fn (hcnt4_slice_int.const_mul (40 * C_osc))
        (hw_sq_int.const_mul (40 * C_osc * (24 * Real.pi * b_self)))
    refine (integral_mono (integrable_finsetSum _ fun α _ => hint_osc_α α)
      (integrable_add_fn h12 (hF_rest_slice_int.const_mul (120 * C_osc)))
      fun q => ?_).trans_eq
      (by rw [integral_add h12 (hF_rest_slice_int.const_mul (120 * C_osc)),
          integral_add (hcnt4_slice_int.const_mul (40 * C_osc))
            (hw_sq_int.const_mul (40 * C_osc * (24 * Real.pi * b_self))),
          integral_const_mul, integral_const_mul, integral_const_mul])
    dsimp only
    have h4_on_active (α : ShellSelection.Index n) :
        (g_fam α q) ^ 2 * (4 * (2 : ℝ) ^ α.1.val) ≤
          (g_fam α q) ^ 2 * (8 * (1 + N_4b q)) := by
      by_cases hg0 : g_fam α q = 0
      · simp [hg0]
      · have h2j := hactive α q hg0
        dsimp only [N_4b]
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    let S_fld := Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self)
    have hS_nn : 0 ≤ S_fld := Real.sqrt_nonneg _
    have hA_nn : 0 ≤ 3 * F_rest q + 24 * Real.pi * b_self := by
      have hfr := (hF_rest_bounds q).1
      have hpi := Real.pi_pos
      positivity
    have hS_sq : S_fld ^ 2 = 3 * F_rest q + 24 * Real.pi * b_self := Real.sq_sqrt hA_nn
    have hsum_q :
        (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          (C_osc * (4 * (2 : ℝ) ^ α.1.val) * (S_fld * ((g_fam α q) ^ 2 * ‖w q‖ ^ 2)))) ≤
          C_osc * (80 * (1 + N_4b q) ^ 2 * S_fld) * ‖w q‖ ^ 2 := by
      have h1 : (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            (C_osc * (4 * (2 : ℝ) ^ α.1.val) * (S_fld * ((g_fam α q) ^ 2 * ‖w q‖ ^ 2)))) ≤
          (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
            (C_osc * (8 * (1 + N_4b q)) * S_fld * ‖w q‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun α _ => ?_
        calc (2 : ℝ) ^ α.1.val *
              (C_osc * (4 * (2 : ℝ) ^ α.1.val) * (S_fld * ((g_fam α q) ^ 2 * ‖w q‖ ^ 2)))
            = ((2 : ℝ) ^ α.1.val * C_osc * S_fld * ‖w q‖ ^ 2) *
                ((g_fam α q) ^ 2 * (4 * (2 : ℝ) ^ α.1.val)) := by ring
          _ ≤ ((2 : ℝ) ^ α.1.val * C_osc * S_fld * ‖w q‖ ^ 2) *
                ((g_fam α q) ^ 2 * (8 * (1 + N_4b q))) :=
              mul_le_mul_of_nonneg_left (h4_on_active α)
                (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC_osc) hS_nn) (sq_nonneg _))
          _ = ((2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
                (C_osc * (8 * (1 + N_4b q)) * S_fld * ‖w q‖ ^ 2) := by ring
      have h10 := hraw_sum_10_q q
      refine h1.trans ?_
      have hnn_rhs : 0 ≤ C_osc * (8 * (1 + N_4b q)) * S_fld * ‖w q‖ ^ 2 :=
        mul_nonneg
          (mul_nonneg (mul_nonneg hC_osc (mul_nonneg (by norm_num) (by linarith only [hN4b_nn q])))
            hS_nn)
          (sq_nonneg ‖w q‖)
      calc (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
            (C_osc * (8 * (1 + N_4b q)) * S_fld * ‖w q‖ ^ 2)
          ≤ (10 * (1 + N_4b q)) * (C_osc * (8 * (1 + N_4b q)) * S_fld * ‖w q‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h10 hnn_rhs
        _ = C_osc * (80 * (1 + N_4b q) ^ 2 * S_fld) * ‖w q‖ ^ 2 := by ring
    refine hsum_q.trans ?_
    have hamgm : 80 * (1 + N_4b q) ^ 2 * S_fld ≤
        40 * (1 + N_4b q) ^ 4 + 40 * (3 * F_rest q + 24 * Real.pi * b_self) := by
      have hsq : 0 ≤ ((1 + N_4b q) ^ 2 - S_fld) ^ 2 := sq_nonneg _
      have hid :
          40 * (1 + N_4b q) ^ 4 + 40 * S_fld ^ 2 - 80 * (1 + N_4b q) ^ 2 * S_fld =
            40 * ((1 + N_4b q) ^ 2 - S_fld) ^ 2 := by ring
      rw [← hS_sq]
      linarith only [hsq, hid]
    calc C_osc * (80 * (1 + N_4b q) ^ 2 * S_fld) * ‖w q‖ ^ 2
        ≤ C_osc * (40 * (1 + N_4b q) ^ 4 + 40 * (3 * F_rest q + 24 * Real.pi * b_self)) *
            ‖w q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hamgm hC_osc) (sq_nonneg _)
      _ = (40 * C_osc * ((1 + N_4b q) ^ 4 * ‖w q‖ ^ 2) +
            40 * C_osc * (24 * Real.pi * b_self) * ‖w q‖ ^ 2) +
            120 * C_osc * (F_rest q * ‖w q‖ ^ 2) := by ring
  have hsum_α_all := Finset.sum_le_sum (s := Finset.univ) fun (α : ShellSelection.Index n) _ =>
    mul_le_mul_of_nonneg_left (hα_bound α) (show (0 : ℝ) ≤ (2 : ℝ) ^ α.1.val by positivity)
  have hreal_bound :
      (∫ q, lhs_fn q ∂μ_n) ≤
        (K_cnt4 * ∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) +
          (K_res * ‖R_w‖ ^ 2) +
          (K_self * ‖w‖ ^ 2) +
          (K_fld * ∫ q, F_rest q * ‖w q‖ ^ 2 ∂μ_n) := by
    have hexpand :
        (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          (4 * ((∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖) ∂μ_n) +
            (1 / 2 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) +
            (C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
              ‖mult S (g_fam α) w‖ ^ 2 +
            C_osc * (4 * (2 : ℝ) ^ α.1.val) *
              ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n))) =
        4 * (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            ∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖) ∂μ_n) +
          2 * (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            ∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) +
          4 * (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            ((C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
              ‖mult S (g_fam α) w‖ ^ 2)) +
          4 * (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            (C_osc * (4 * (2 : ℝ) ^ α.1.val) *
              ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n)) := by
      have hpt (α : ShellSelection.Index n) :
          (2 : ℝ) ^ α.1.val *
            (4 * ((∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖) ∂μ_n) +
              (1 / 2 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) +
              (C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
                ‖mult S (g_fam α) w‖ ^ 2 +
              C_osc * (4 * (2 : ℝ) ^ α.1.val) *
                ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                  ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n)) =
          4 * ((2 : ℝ) ^ α.1.val * ∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖) ∂μ_n) +
            2 * ((2 : ℝ) ^ α.1.val *
              ∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) +
            4 * ((2 : ℝ) ^ α.1.val *
              ((C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
                ‖mult S (g_fam α) w‖ ^ 2)) +
            4 * ((2 : ℝ) ^ α.1.val *
              (C_osc * (4 * (2 : ℝ) ^ α.1.val) *
                ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                  ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n)) := by ring
      simp_rw [hpt]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [μ_n] at hexpand
    rw [hexpand] at hsum_α_all
    have hK_expand :
        K_cnt4 * (∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) =
          64 * (5 * ∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) +
          64 * ((10 * C_ins + 7290 * C_trial) * ∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) +
          64 * ((40 * C_osc) * ∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) +
          384 * (C_dims * ((C_cnt_grad + C_sh) / b ^ 2) *
            ∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) := by
      dsimp only [K_cnt4]
      ring
    have hK_self_eq :
        K_self * ‖w‖ ^ 2 = 64 * ((40 * C_osc * (24 * Real.pi * b_self)) * ‖w‖ ^ 2) := by
      dsimp only [K_self]
      ring
    have hK_fld_eq :
        K_fld * (∫ q, F_rest q * ‖w q‖ ^ 2 ∂μ_n) =
          64 * ((120 * C_osc) * ∫ q, F_rest q * ‖w q‖ ^ 2 ∂μ_n) := by
      dsimp only [K_fld]
      ring
    have hims_nn :
        0 ≤ C_dims * ((C_cnt_grad + C_sh) / b ^ 2) *
          ∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n :=
      mul_nonneg (mul_nonneg hC_dims (div_nonneg (add_nonneg hC_cnt_grad hC_sh) (sq_nonneg b)))
        (integral_nonneg fun q => mul_nonneg (pow_nonneg (by linarith [hN4b_nn q]) 4) (sq_nonneg _))
    rw [hK_expand, hK_self_eq, hK_fld_eq]
    dsimp only [K_res, μ_n] at hstep1 hsum_res hsum_ims hsum_mass hsum_osc hims_nn ⊢
    linarith only [hstep1, hsum_α_all, hsum_res, hsum_ims, hsum_mass, hsum_osc, hims_nn]
  have hlhs_lint :
      (∫⁻ q, ENNReal.ofReal (lhs_fn q) ∂μ_n) = ENNReal.ofReal (∫ q, lhs_fn q ∂μ_n) :=
    (ofReal_integral_eq_lintegral_ofReal hlhs_int (ae_of_all _ hlhs_nn)).symm
  have hcnt4_nn : 0 ≤ K_cnt4 * ∫ q, (1 + N_4b q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n :=
    mul_nonneg hK_cnt4 (integral_nonneg fun q =>
      mul_nonneg (pow_nonneg (by linarith [hN4b_nn q]) 4) (sq_nonneg _))
  have hres_nn : 0 ≤ K_res * ‖R_w‖ ^ 2 := mul_nonneg hK_res (sq_nonneg _)
  have hself_nn : 0 ≤ K_self * ‖w‖ ^ 2 := mul_nonneg hK_self (sq_nonneg _)
  have hfld_nn : 0 ≤ ∫ q, F_rest q * ‖w q‖ ^ 2 ∂μ_n :=
    integral_nonneg fun q => mul_nonneg (hF_rest_bounds q).1 (sq_nonneg _)
  refine (hlhs_lint.trans_le (ENNReal.ofReal_le_ofReal hreal_bound)).trans_eq ?_
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hcnt4_nn hres_nn) hself_nn)
      (mul_nonneg hK_fld hfld_nn),
    ENNReal.ofReal_add (add_nonneg hcnt4_nn hres_nn) hself_nn,
    ENNReal.ofReal_add hcnt4_nn hres_nn,
    ENNReal.ofReal_mul hK_fld,
    ofReal_integral_eq_lintegral_ofReal hF_rest_slice_int
      (ae_of_all _ fun q => mul_nonneg (hF_rest_bounds q).1 (sq_nonneg _))]
  congr 2
  refine lintegral_congr fun q => ?_
  rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]

theorem exists_rawGate_family_bounds :
    ∃ (C_cnt_grad C_sh C_dims : ℝ),
      0 ≤ C_cnt_grad ∧ 0 ≤ C_sh ∧ 0 ≤ C_dims ∧
      ∀ (S : Lattice) (n : ℕ) {b lo : ℝ},
        0 < b → b ≤ lo → lo + b / 4 ≤ (7 / 4 : ℝ) * b →
        4 * b < greenInjectivityRadius S →
        ∀ (y₀ : Phys),
          ∃ (g_fam : ShellSelection.Index n → Rep n)
            (G_fam : ∀ α : ShellSelection.Index n, Derivatives S (g_fam α)),
            (∀ α (π : Equiv.Perm (Fin n)) q, g_fam α (q ∘ π) = g_fam α q) ∧
            (∀ α (q : SectorConfig n) (r : Fin n) (pos : Phys),
              S.lift id pos = (q r).1 →
              |‖pos - y₀‖ - stripRadius lo b α.2| ≤
                stripWidth b (ShellSelection.shellCount α.1.val) / 2 →
              g_fam α q = 0) ∧
            (∀ α (q : SectorConfig n), g_fam α q ≠ 0 →
              taggedCount (radialCoreBall S y₀ (stripRadius lo b α.2)) q + 1 ≤
                4 * (2 : ℝ) ^ α.1.val) ∧
            (∀ q : SectorConfig n,
              (1 + taggedCount (radialCoreBall S y₀ b) q) / 8 ≤
                ∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) ∧
            (∀ q : SectorConfig n,
              (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) ≤
                10 * (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q)) ∧
            (∀ q : SectorConfig n,
              (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
                ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2) ≤
                C_dims * ((C_cnt_grad + C_sh) / b ^ 2) *
                  (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 3) ∧
            (∀ (α : ShellSelection.Index n) (q : SectorConfig n),
              g_fam α q ≠ 0 →
                (2 : ℝ) ^ α.1.val ≤ 2 * (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q)) := by
  obtain ⟨C_cnt_grad, hC_cnt_grad, hcnt_bounds⟩ := ShellExcision.count_bounds
  obtain ⟨C_sh, hC_sh, hsh_bounds⟩ := stripHole_grad_bounds
  obtain ⟨C_dims, hC_dims, hdims_bound⟩ := dyadic_weighted_raw_ims
  refine ⟨C_cnt_grad, C_sh, C_dims, hC_cnt_grad, hC_sh, hC_dims, ?_⟩
  intro S n b lo hb hlo1 hlo2 h4b_inj y₀
  have hb2 : 0 < 2 * b := by positivity
  have h22b_inj : 2 * (2 * b) < greenInjectivityRadius S := by linarith
  let P_cnt : WardPilot.Profile S := physicalCountProfile S y₀ hb2
  obtain ⟨_, L_chart, _, hleft_4b, _⟩ :=
    BlobBudget.windowGate_lift S y₀ (by positivity : 0 ≤ 4 * b) h4b_inj
  let H_fam (α : ShellSelection.Index n) : WardPilot.Profile S :=
    stripHole S y₀ hb hlo1 hlo2 α.2
  let g_fam (α : ShellSelection.Index n) : Rep n :=
    ShellSelection.rawGate P_cnt (H_fam α) α.1.val (ShellSelection.shellCount α.1.val)
  let G_fam (α : ShellSelection.Index n) : Derivatives S (g_fam α) :=
    ShellSelection.rawGateJet P_cnt (H_fam α) α.1.val (ShellSelection.shellCount α.1.val)
  have hcnt_P_bounds := fun q : SectorConfig n => hcnt_bounds S y₀ hb2 h22b_inj q
  have hcov_2b := fun q : SectorConfig n =>
    physical_ball_count S y₀ L_chart hleft_4b hb2 (by linarith : 2 * (2 * b) ≤ 4 * b) q
  have hbox_fam (α : ShellSelection.Index n) (i : Fin n) (q : SectorConfig n) :
      0 ≤ (H_fam α).val (q i).1 ∧ (H_fam α).val (q i).1 ≤ 1 := by
    have hsh := hsh_bounds S y₀ hb hlo1 hlo2 h4b_inj α.2 (q i).1
    exact ⟨hsh.1, hsh.2.1⟩
  refine ⟨g_fam, G_fam, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α π q
    exact ShellSelection.rawGate_symmetric P_cnt (H_fam α) α.1.val
      (ShellSelection.shellCount α.1.val) π q
  · intro α q r pos hlift hcol
    have hH0 : (H_fam α).val (q r).1 = 0 := by
      rw [← hlift]
      exact stripHole_zero_on_collar S y₀ hb hlo1 hlo2 L_chart hleft_4b α.2 hcol
    dsimp only [g_fam]
    rw [ShellSelection.rawGate_apply,
      Finset.prod_eq_zero (Finset.mem_univ r) hH0, mul_zero, zero_div]
  · intro α q hg_ne
    have hpad : padded α.1.val (profileCount P_cnt.val q) := by
      by_contra hoff
      apply hg_ne
      dsimp only [g_fam]
      rw [ShellSelection.rawGate_apply, ← profileCount_value, shellGate_off hoff,
        zero_mul, zero_div]
    have hbounds_α := stripRadius_bounds hb hlo1 hlo2 α.2
    have hw_α_pos := stripWidth_pos hb (ShellSelection.shellCount_pos α.1.val)
    have hU_sub : radialCoreBall S y₀ (stripRadius lo b α.2) ⊆
        radialCoreBall S y₀ (2 * b) :=
      radialCoreBall_mono S (by simp only [dist_self, add_zero]; linarith [hbounds_α.2.2.1, hw_α_pos])
    have hcnt_le : taggedCount (radialCoreBall S y₀ (stripRadius lo b α.2)) q ≤
        profileCount P_cnt.val q :=
      (LocalBudget.taggedCount_mono hU_sub q).trans (hcov_2b q).1
    linarith [hpad.2]
  · intro q
    have hk_bounds := hcnt_P_bounds q
    have hUb_le_k : taggedCount (radialCoreBall S y₀ b) q ≤ profileCount P_cnt.val q :=
      (LocalBudget.taggedCount_mono (radialCoreBall_mono S (by simp; linarith)) q).trans
        (hcov_2b q).1
    have hlow := dyadic_weighted_raw_lower hk_bounds.1 hk_bounds.2.1
      (fun α i => (H_fam α).val (q i).1)
      (fun α i => hbox_fam α i q)
      (fun j => by
        rw [profileCount_value]
        exact Finset.sum_le_sum fun i _ =>
          stripHole_deficit S y₀ hb hlo1 hlo2 L_chart hleft_4b (ShellSelection.shellCount j.val)
            (q i).1)
    have heq_raw : ∀ α : ShellSelection.Index n,
        ShellSelection.raw (profileCount P_cnt.val q) (fun β i => (H_fam β).val (q i).1) α =
          g_fam α q := fun α => by
      dsimp only [g_fam]
      rw [ShellSelection.rawGate_indexed, profileCount_value]
    simp_rw [← heq_raw]
    linarith
  · intro q
    have hk_bounds := hcnt_P_bounds q
    have hup := dyadic_weighted_raw_sum_le hk_bounds.1
      (fun α i => (H_fam α).val (q i).1) (fun α i => hbox_fam α i q)
    have heq_raw : ∀ α : ShellSelection.Index n,
        ShellSelection.raw (profileCount P_cnt.val q) (fun β i => (H_fam β).val (q i).1) α =
          g_fam α q := fun α => by
      dsimp only [g_fam]
      rw [ShellSelection.rawGate_indexed, profileCount_value]
    simp_rw [← heq_raw]
    have hk_le_4b : profileCount P_cnt.val q ≤
        taggedCount (radialCoreBall S y₀ (4 * b)) q := by
      simpa only [show 2 * (2 * b) = 4 * b by ring] using hk_bounds.2.2.1
    linarith
  · intro q
    have hk_bounds := hcnt_P_bounds q
    let k_q := profileCount P_cnt.val q
    have hk_le_4b : k_q ≤ taggedCount (radialCoreBall S y₀ (4 * b)) q := by
      simpa only [show 2 * (2 * b) = 4 * b by ring] using hk_bounds.2.2.1
    have hdk : (∑ i : Fin n, ∑ d : Fin 3, (P_cnt.d d (q i).1) ^ 2) ≤
        (C_cnt_grad / b ^ 2) * (1 + k_q) := by
      have h1 := hk_bounds.2.2.2
      have hdiv : C_cnt_grad / (2 * b) ^ 2 * k_q ≤ (C_cnt_grad / b ^ 2) * (1 + k_q) := by
        have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb
        have h4 : C_cnt_grad / (2 * b) ^ 2 = (1 / 4 : ℝ) * (C_cnt_grad / b ^ 2) := by ring
        rw [h4]
        nlinarith [div_nonneg hC_cnt_grad hb2_pos.le, hk_bounds.1]
      exact h1.trans hdiv
    have hdh (α : ShellSelection.Index n) (i : Fin n) :
        (∑ d : Fin 3, ((H_fam α).d d (q i).1) ^ 2) ≤
          (C_sh / b ^ 2) * (ShellSelection.shellCount α.1.val : ℝ) ^ 2 *
            (1 - ((H_fam α).val (q i).1) ^ 2) :=
      (hsh_bounds S y₀ hb hlo1 hlo2 h4b_inj α.2 (q i).1).2.2
    have hdims := hdims_bound (k := k_q) hk_bounds.1
      (fun α i => (H_fam α).val (q i).1)
      (fun i d => P_cnt.d d (q i).1)
      (fun α i d => (H_fam α).d d (q i).1)
      (fun α i => hbox_fam α i q)
      (show 0 ≤ (C_cnt_grad / b ^ 2) * (1 + k_q) by have := hk_bounds.1; positivity)
      (show 0 ≤ C_sh / b ^ 2 by positivity)
      hdk hdh
    have heq_d : ∀ (α : ShellSelection.Index n) (i : Fin n) (d : Fin 3),
        ShellSelection.rawD k_q (fun β m => (H_fam β).val (q m).1)
          (fun m a => P_cnt.d a (q m).1) (fun β m a => (H_fam β).d a (q m).1) α i d =
          (G_fam α).d i d q := fun α i d => by
      dsimp only [G_fam, k_q]
      rw [ShellSelection.rawGateJet_indexed_d, profileCount_value]
    simp_rw [heq_d] at hdims
    have h1k_le_3 : 1 + k_q ≤ (1 + k_q) ^ 3 := by
      have h1 : 1 ≤ 1 + k_q := by linarith [hk_bounds.1]
      nlinarith [sq_nonneg (1 + k_q)]
    have h3_mono : (1 + k_q) ^ 3 ≤ (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 3 :=
      pow_le_pow_left₀ (by linarith [hk_bounds.1]) (by linarith) 3
    calc (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2)
        ≤ C_dims * ((C_cnt_grad / b ^ 2) * (1 + k_q) + (C_sh / b ^ 2) * (1 + k_q) ^ 3) := hdims
      _ ≤ C_dims * ((C_cnt_grad / b ^ 2) * (1 + k_q) ^ 3 + (C_sh / b ^ 2) * (1 + k_q) ^ 3) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC_dims
          exact mul_le_mul_of_nonneg_left h1k_le_3 (by positivity)
      _ = C_dims * ((C_cnt_grad + C_sh) / b ^ 2) * (1 + k_q) ^ 3 := by ring
      _ ≤ C_dims * ((C_cnt_grad + C_sh) / b ^ 2) *
            (1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 3 :=
          mul_le_mul_of_nonneg_left h3_mono (by positivity)
  · intro α q hg0
    have hk_le_4b : profileCount P_cnt.val q ≤
        taggedCount (radialCoreBall S y₀ (4 * b)) q := by
      simpa only [show 2 * (2 * b) = 4 * b by ring] using (hcnt_P_bounds q).2.2.1
    have hpad : padded α.1.val (profileCount P_cnt.val q) := by
      by_contra hoff
      apply hg0
      dsimp only [g_fam]
      rw [ShellSelection.rawGate_apply, ← profileCount_value, shellGate_off hoff,
        zero_mul, zero_div]
    linarith [hpad.1]

/-- **Fixed-patch `(1 + N_b)`-weighted and unweighted kinetic bounds (arbitrary
`Z ≥ 0` nuclear or interstitial centre `c : Phys`).**
From `JetPatchMomentInputs` on any masked column `z` with hole `radialCoreBall S c b` (`4 * r_η ≤ b`,
`ChartFits S (8 * b)`), both `jetColumnKineticBudget S (radialCoreBall S y₀ b) z` and the
`(1 + taggedCount (radialCoreBall S y₀ b) q)`-weighted slice gradient energy on
`radialCoreBall S y₀ b` are bounded by `ENNReal.ofReal C_wkin`, with `C_wkin ≥ 0` chosen from
`(Λ, M, η, δ, r_η, b, C_mass, C_res, C_fld, C_cnt)` before `(l, hl, E, c, y₀, z)`. -/
theorem column_patch_weighted_kinetic_le {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {δ r_η b : ℝ} (hη : GreenSmear r_η η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2 * r_η ≤ δ) (hb : 0 < b) (hrb : 4 * r_η ≤ b)
    (C_mass C_res C_fld : ℝ) (C_cnt : ℕ → ℝ)
    (_hC_mass : 0 ≤ C_mass) (_hC_res : 0 ≤ C_res) (hC_fld : 0 ≤ C_fld)
    (hC_cnt : ∀ p, 0 ≤ C_cnt p) :
    ∃ C_wkin : ℝ, 0 ≤ C_wkin ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c y₀ : Phys)
        (z : ColumnSpace (Λ.supercell l hl) (spectators M l)),
        ChartFits (Λ.supercell l hl) (8 * b) →
        JetPatchMomentInputs M η r_η E c b C_mass C_res C_fld C_cnt z →
        jetColumnKineticBudget (Λ.supercell l hl)
            (radialCoreBall (Λ.supercell l hl) y₀ b) z ≤
          ENNReal.ofReal C_wkin ∧
        (∑' k : ℕ, ∑ σ : Fin 2,
          ∫⁻ q, ENNReal.ofReal
              ((1 + taggedCount (radialCoreBall (Λ.supercell l hl) y₀ b) q) *
                ∑ i : Fin (spectators M l),
                  (radialCoreBall (Λ.supercell l hl) y₀ b).indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3,
                    ‖hardySectorGradient (Λ.supercell l hl) (columnSlice z k σ) i d q‖ ^ 2)
            ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) ≤
          ENNReal.ofReal C_wkin := by
  classical
  let _ := M.fintypeSite
  obtain ⟨C_trial, C_osc, hC_trial, hC_osc, htrial⟩ :=
    ket_insideKinetic_le_excess M η hη hδ hsep hrδ hb hrb
  obtain ⟨A_pkt, ψ_pkt, η_pkt, C_ins, hC_ins, hA_closed, hA_sub, hψ_sm, hψ_rad,
    hψ_supp, hψ_unit, _, _, hpkt_bound⟩ := exists_holePacket_profile M hb
  obtain ⟨b_self, hb_self, hshort_data⟩ := short_kernel_uniform_data Λ η hη hδ hsep hrδ
    (show 4 * r_η < 4 * r_η + 1 by linarith) newtonEnclosedMassLaw euclidean_newton_poisson
    (green_off_pole_of_weyl harmonicWeylLaw euclidean_newton_poisson)
  obtain ⟨B_nuc, hB_nuc, hBnuc_bound⟩ := ground_nuclear_field_bound M η
  obtain ⟨C_cnt_grad, C_sh, C_dims, hC_cnt_grad, hC_sh, hC_dims, hraw_fam⟩ :=
    exists_rawGate_family_bounds
  let K_cnt4 : ℝ :=
    64 * (5 + 10 * C_ins + 7290 * C_trial + 40 * C_osc +
      6 * C_dims * ((C_cnt_grad + C_sh) / b ^ 2))
  let K_res : ℝ := 320
  let K_self : ℝ := 64 * (40 * C_osc * (24 * Real.pi * b_self))
  let K_fld : ℝ := 64 * (120 * C_osc)
  let C_wkin : ℝ :=
    K_cnt4 * ((4913 : ℝ) ^ 4 * C_cnt 4) +
      K_res * C_res ^ 2 +
      K_self * C_mass ^ 2 +
      K_fld * (4913 * C_fld)
  have hK_cnt4 : 0 ≤ K_cnt4 := by dsimp [K_cnt4]; positivity
  have hK_res : 0 ≤ K_res := by dsimp [K_res]; positivity
  have hK_self : 0 ≤ K_self := by dsimp [K_self]; positivity
  have hK_fld : 0 ≤ K_fld := by dsimp [K_fld]; positivity
  have hC_wkin : 0 ≤ C_wkin :=
    add_nonneg
      (add_nonneg
        (add_nonneg
          (mul_nonneg hK_cnt4 (mul_nonneg (pow_nonneg (by norm_num) 4) (hC_cnt 4)))
          (mul_nonneg hK_res (sq_nonneg C_res)))
        (mul_nonneg hK_self (sq_nonneg C_mass)))
      (mul_nonneg hK_fld (mul_nonneg (by norm_num) hC_fld))
  refine ⟨C_wkin, hC_wkin, ?_⟩
  intro l hl E c y₀ z hfit hinp
  let S := Λ.supercell l hl
  let n := spectators M l
  let N := M.q * l ^ 3
  have hN : N = n + 1 := particles_succ M hl
  let z₀ : Cell := cellPoint S c
  let μ_n := fermionConfigMeasure S n
  let U_b : Set Cell := radialCoreBall S y₀ b
  have hUb_meas : MeasurableSet U_b := measurableSet_radialCoreBall S y₀ b
  have h16b : 16 * b < greenInjectivityRadius S := greenInjectivityRadius_gt_of_chartFits hfit
  have h4b_inj : 4 * b < greenInjectivityRadius S := by linarith
  have hb32_inj : b / 32 < greenInjectivityRadius S := by linarith
  obtain ⟨R_res, hres, hR_norm⟩ := hinp.exists_residual
  -- Packet `f₀` in `shellPacketCore S z₀ 0 A_pkt` and Avoiding Collar Interval `[lo, lo + b / 4]`
  obtain ⟨f₀, Hf₀, hf₀_rad, hf₀_norm, hf₀_core, hKf₀_core, hf₀_kin⟩ :=
    shellPacket_of_profile (show 0 < b / 32 by positivity) hA_closed hA_sub hψ_sm hψ_rad
      hψ_supp hψ_unit S hb32_inj 0 z₀
  let C_core : Set (Cell × Fin 2) := shellPacketCore S z₀ 0 A_pkt
  have hC_sub : ∀ p ∈ C_core, p.1 ∈ radialCoreBall S c (b / 32) :=
    fun _ hp => shellPacketCore_subset_radialCoreBall hA_sub hp
  obtain ⟨lo, hlo1, hlo2, hno_pkt_band⟩ := exists_packet_avoiding_collar_interval hb hfit c y₀
  obtain ⟨g_fam, G_fam, hsym_fam, hcollar_fam, hcap_fam, hraw_lower_q, hraw_sum_10_q,
    hims_q, hactive_q⟩ := hraw_fam S n hb hlo1 hlo2 h4b_inj y₀
  -- Uniform bound `B_F` and permutation invariance of `F_loc` on `SectorConfig N`
  let F_loc : SectorConfig N → ℝ := fun x =>
    WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
      (smearChart S E.cell.green η (chargeList M hl x) (toCoord S y₀))
  let F_rest (q : SectorConfig n) : ℝ :=
    WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
      (smearChart S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) (toCoord S y₀))
  let B_F : ℝ :=
    2 * B_nuc ^ 2 * volume.real (closedBall (0 : Phys) (4 * b)) +
      2 * ((N : ℝ) ^ 2 * (4 * Real.pi * b_self))
  have hK0_le : symmetricSmearPair S E.cell.green η 0 ≤ b_self :=
    (hshort_data l hl E.cell.green E.cell.green_eq).1
  obtain ⟨hBF_nn, hF_meas, hF_rest_meas, hF_bounds, hF_perm, hF_loc_le_rest⟩ :=
    fieldEnergy_chargeList_properties M η hl E hb hb_self hfit
      (hBnuc_bound l hl E.cell.green E.cell.green_eq) hK0_le c y₀
  -- Slice-by-slice weighted gradient bound!
  have hhole_slice : ∀ (k_lvl : ℕ) (σ : Fin 2),
      ∀ᵐ q ∂μ_n, columnSlice z k_lvl σ q ≠ 0 → taggedCount (radialCoreBall S c b) q = 0 := by
    intro k_lvl σ
    filter_upwards [columnSlice_ae z k_lvl σ, ae_columnMeasure_iff.1 hinp.hasHole k_lvl σ]
      with q hq hhole hne
    rw [hq] at hne
    exact hhole hne
  have hslice_bound (k_lvl : ℕ) (σ : Fin 2) :
      let w := columnSlice z k_lvl σ
      let R_w := columnSlice R_res k_lvl σ
      (∫⁻ q, ENNReal.ofReal
          ((1 + taggedCount U_b q) *
            ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
              ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2) ∂μ_n) ≤
        ENNReal.ofReal (K_cnt4 *
          ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 4) * ‖w q‖ ^ 2 ∂μ_n) +
        ENNReal.ofReal (K_res * ‖R_w‖ ^ 2) +
        ENNReal.ofReal (K_self * ‖w‖ ^ 2) +
        ENNReal.ofReal K_fld *
          ∫⁻ q, ENNReal.ofReal (‖w q‖ ^ 2) * ENNReal.ofReal (F_rest q) ∂μ_n := by
    intro w R_w
    have hwF : w ∈ FermionSpace S n := hinp.opDomain.fermion k_lvl σ
    have hw2 : sectorMemH2 S w := hinp.opDomain.memH2 k_lvl σ
    have hw_hole := hhole_slice k_lvl σ
    have hw_sq_int : Integrable (fun q => ‖w q‖ ^ 2) μ_n :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
    have hRw_sq_int : Integrable (fun q => ‖R_w q‖ ^ 2) μ_n :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable R_w)).1 (Lp.memLp R_w)
    -- Per-selector `α : ShellSelection.Index n` reinsertion + gated residual bound
    have hα_bound (α : ShellSelection.Index n) :
        let u := mult S (g_fam α) w
        let U_α := radialCoreBall S y₀ (stripRadius lo b α.2)
        (∑ i : Fin n, ∑ d : Fin 3,
          ∫ q, U_α.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S u i d q‖ ^ 2 ∂μ_n) ≤
          4 * ((∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖) ∂μ_n) +
            (1 / 2 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) +
            (C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) * ‖u‖ ^ 2 +
            C_osc * (4 * (2 : ℝ) ^ α.1.val) *
              ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n) := by
      intro u U_α
      have huF : u ∈ FermionSpace S n :=
        mult_mem_fermion (g_fam α) (hsym_fam α) hwF
      obtain ⟨hu2, _⟩ := GateKinetic.graph_mult S (G_fam α) w hw2
      obtain ⟨hU_hole_int, hres_id⟩ := slice_holeForm_mult_of_residual E z₀ w R_w hw2
        (hres.slice_residual k_lvl σ) (g_fam α) (G_fam α)
      have hu_hole : ∀ᵐ q ∂μ_n, u q ≠ 0 → taggedCount (radialCoreBall S c b) q = 0 := by
        filter_upwards [mult_ae S (g_fam α) w, hw_hole] with q huq hwq hne
        apply hwq
        intro hw0
        apply hne
        change (mult S (g_fam α) w) q = 0
        rw [huq, hw0, mul_zero]
      let t_α := stripRadius lo b α.2
      let w_α := stripWidth b (ShellSelection.shellCount α.1.val)
      have hbounds_α := stripRadius_bounds hb hlo1 hlo2 α.2
      have hw_α_pos : 0 < w_α := stripWidth_pos hb (ShellSelection.shellCount_pos α.1.val)
      have hℓ_pos : 0 < w_α / 2 := half_pos hw_α_pos
      have hu_collar : ∀ᵐ q ∂μ_n, ∀ (r : Fin n) (pos : Phys),
          S.lift id pos = (q r).1 → |‖pos - y₀‖ - t_α| ≤ w_α / 2 → u q = 0 := by
        filter_upwards [mult_ae S (g_fam α) w] with q huq r pos hlift hcol
        change (mult S (g_fam α) w) q = 0
        rw [huq, hcollar_fam α q r pos hlift hcol, Complex.ofReal_zero, zero_mul]
      let K_cap_α : ℝ := 4 * (2 : ℝ) ^ α.1.val
      have hu_cap : ∀ᵐ q ∂μ_n, u q ≠ 0 → taggedCount U_α q + 1 ≤ K_cap_α := by
        filter_upwards [mult_ae S (g_fam α) w] with q huq hne
        refine hcap_fam α q fun hg0 => hne ?_
        change (mult S (g_fam α) w) q = 0
        rw [huq, hg0, Complex.ofReal_zero, zero_mul]
      have hno_pkt_α : ∀ pos ∈ closedBall y₀ (3 * b),
          cellPoint S pos ∈ radialCoreBall S c (b / 32) → ¬ |‖pos - y₀‖ - t_α| ≤ w_α / 2 := by
        intro pos hpos3 hpkt hcol
        apply hno_pkt_band pos hpos3 hpkt
        obtain ⟨hc1, hc2⟩ := abs_le.mp hcol
        constructor <;> linarith [hbounds_α.2.2.2.2, hbounds_α.2.1, hw_α_pos]
      obtain ⟨hΨ_α, _⟩ := insertMode_graph S f₀ Hf₀ u hu2
      have hmY := memLp_coulomb_cast_mul E.cell.green_eq (insertMode S n f₀ u) hΨ_α
      let Y : SpaceSpinL2 S (n + 1) := hmY.toLp _
      have hpack_α := hpkt_bound l hl E.cell.green_eq z₀ hf₀_rad Hf₀ hf₀_kin u hu2 Y hmY.coeFn_toLp
      have hket_inst : ∀ Φ : SpaceSpinL2 S N,
          Φ ∈ FermionSpace S N → sectorMemH1 S Φ →
          (∀ᵐ x ∂fermionConfigMeasure S N, ∀ (p : Fin N) (pos : Phys),
            S.lift id pos = (x p).1 → |‖pos - y₀‖ - t_α| ≤ w_α / 2 → Φ x = 0) →
          (∀ᵐ x ∂fermionConfigMeasure S N,
            Φ x ≠ 0 → taggedCount (radialCoreBall S y₀ t_α) x ≤ K_cap_α) →
          (1 / 4 : ℝ) * (∑ p : Fin N, ∑ d : Fin 3,
              ∫ x, (radialCoreBall S y₀ t_α).indicator (fun _ => (1 : ℝ)) (x p).1 *
                ‖hardySectorGradient S Φ p d x‖ ^ 2 ∂fermionConfigMeasure S N) ≤
            ((sectorKin S Φ Φ).re +
              (∫ x, coulomb M l hl E.cell.green x * ‖Φ x‖ ^ 2 ∂fermionConfigMeasure S N) -
              E.groundEnergy * ‖Φ‖ ^ 2) +
              C_trial * ((1 + K_cap_α) ^ 3) * ‖Φ‖ ^ 2 +
              C_osc * K_cap_α *
                ∫ x, Real.sqrt (F_loc x) * ‖Φ x‖ ^ 2 ∂fermionConfigMeasure S N := by
        intro Φ hΦF hΦ1 hcol hcap
        exact htrial l hl E y₀ hbounds_α.1 (by linarith [hbounds_α.2.2.1, hw_α_pos])
          hℓ_pos (by dsimp [K_cap_α]; positivity) hfit Φ hΦF hΦ1 hcol hcap
      have htrans := reinsertion_transfer_of_eq hN hb (by dsimp [K_cap_α]; positivity)
        hC_osc hBF_nn (coulomb M l hl E.cell.green) E.coulomb_perm_ae
        F_loc hF_meas hF_bounds hF_perm hket_inst hno_pkt_α
        (by linarith [hbounds_α.2.2.1, hw_α_pos] : t_α + w_α / 2 ≤ 3 * b)
        f₀ Hf₀ hf₀_norm hC_sub hf₀_core hKf₀_core u huF hu2 hu_hole hu_collar hu_cap
        Y hmY.coeFn_toLp (jetHoleCoulomb M l hl E.cell.green z₀) hU_hole_int hpack_α
      -- Bound `(inner ℂ u (mult S (g_fam α) R_w)).re` and integrate out `x 0` in the field term
      have hres_pair :
          (inner ℂ u (mult S (g_fam α) R_w)).re ≤
            ∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖) ∂μ_n := by
        rw [L2.inner_def]
        change RCLike.re (∫ q, inner ℂ (u q) ((mult S (g_fam α) R_w) q) ∂μ_n) ≤ _
        rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) u (mult S (g_fam α) R_w))]
        have hwr_int : Integrable (fun q => ‖w q‖ * ‖R_w q‖) μ_n := by
          have h1 : Integrable (fun q => (1 / 2 : ℝ) * (‖w q‖ ^ 2 + ‖R_w q‖ ^ 2)) μ_n :=
            (hw_sq_int.add hRw_sq_int).const_mul (1 / 2)
          refine h1.mono'
            ((Lp.aestronglyMeasurable w).norm.mul (Lp.aestronglyMeasurable R_w).norm)
            (ae_of_all _ fun q => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          nlinarith [sq_nonneg (‖w q‖ - ‖R_w q‖)]
        have hrhs_int : Integrable (fun q => (g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖)) μ_n := by
          refine hwr_int.bdd_mul (c := ‖g_fam α‖ ^ 2)
            ((g_fam α).continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun q => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hc := (g_fam α).norm_coe_le_norm q
          rw [Real.norm_eq_abs] at hc
          exact (sq_abs (g_fam α q)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc 2)
        refine integral_mono_ae (L2.integrable_inner (𝕜 := ℂ) u (mult S (g_fam α) R_w)).re
          hrhs_int ?_
        filter_upwards [mult_ae S (g_fam α) w, mult_ae S (g_fam α) R_w] with q huq hRq
        change (inner ℂ (u q) ((mult S (g_fam α) R_w) q)).re ≤ _
        rw [huq, hRq]
        have hle := (Complex.re_le_norm _).trans
          (norm_inner_le_norm ((g_fam α q : ℂ) * w q) ((g_fam α q : ℂ) * R_w q))
        refine hle.trans_eq ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |g_fam α q| * ‖w q‖ * (|g_fam α q| * ‖R_w q‖)
            = |g_fam α q| ^ 2 * (‖w q‖ * ‖R_w q‖) := by ring
          _ = (g_fam α q) ^ 2 * (‖w q‖ * ‖R_w q‖) := by rw [sq_abs]
      have hfld_int_out :
          (∫ x, Real.sqrt (F_loc (x ∘ Fin.cast hN)) * ‖(insertMode S n f₀ u) x‖ ^ 2
            ∂fermionConfigMeasure S (n + 1)) ≤
            ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
              ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n := by
        let μ₁ := spaceSpinMeasure S
        have hd_pres := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) 0
        have hf0_sq_int : Integrable (fun p₁ => ‖f₀ p₁‖ ^ 2) μ₁ :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f₀)).1 (Lp.memLp f₀)
        have hf0_sq_eq1 : (∫ p₁, ‖f₀ p₁‖ ^ 2 ∂μ₁) = 1 := by
          have h := norm_sq_toLp (Lp.memLp f₀)
          rw [Lp.toLp_coeFn, hf₀_norm, one_pow] at h
          exact h.symm
        have hF_rest_bdd (q : SectorConfig n) :
            Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) ≤
              Real.sqrt (3 * B_F + 24 * Real.pi * b_self) :=
          Real.sqrt_le_sqrt (by linarith [(hF_bounds (tagJoin hN ((z₀, 0), q))).2])
        have hu_gate_int := integrable_gate_sq (g_fam α) w
        have hrhs_q_int : Integrable
            (fun q => Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
              ((g_fam α q) ^ 2 * ‖w q‖ ^ 2)) μ_n := by
          refine hu_gate_int.bdd_mul (c := Real.sqrt (3 * B_F + 24 * Real.pi * b_self))
            (Real.continuous_sqrt.measurable.comp ((hF_rest_meas.const_mul 3).add
              measurable_const)).aestronglyMeasurable
            (ae_of_all _ fun q => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hF_rest_bdd q
        have hprod_eq :
            (∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
              ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n) =
            ∫ x, Real.sqrt (3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self) *
              ‖(insertMode S n f₀ u) x‖ ^ 2 ∂fermionConfigMeasure S (n + 1) := by
          calc (∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n)
              = (∫ p₁, ‖f₀ p₁‖ ^ 2 ∂μ₁) *
                  (∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                    ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n) := by
                rw [hf0_sq_eq1, one_mul]
            _ = ∫ p, ‖f₀ p.1‖ ^ 2 * (Real.sqrt (3 * F_rest p.2 + 24 * Real.pi * b_self) *
                  ((g_fam α p.2) ^ 2 * ‖w p.2‖ ^ 2)) ∂(μ₁.prod μ_n) :=
                (integral_prod_mul _ _).symm
            _ = ∫ x, ‖f₀ (x 0)‖ ^ 2 *
                  (Real.sqrt (3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self) *
                    ((g_fam α (x ∘ Fin.succ)) ^ 2 * ‖w (x ∘ Fin.succ)‖ ^ 2))
                  ∂fermionConfigMeasure S (n + 1) :=
                (hd_pres.integral_comp' (fun p : (Cell × Fin 2) × SectorConfig n =>
                  ‖f₀ p.1‖ ^ 2 * (Real.sqrt (3 * F_rest p.2 + 24 * Real.pi * b_self) *
                    ((g_fam α p.2) ^ 2 * ‖w p.2‖ ^ 2)))).symm
            _ = ∫ x, Real.sqrt (3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self) *
                  ‖(insertMode S n f₀ u) x‖ ^ 2 ∂fermionConfigMeasure S (n + 1) := by
                refine integral_congr_ae ?_
                have htail : QuasiMeasurePreserving (fun x : SectorConfig (n + 1) => x ∘ Fin.succ)
                    (fermionConfigMeasure S (n + 1)) μ_n :=
                  Measure.quasiMeasurePreserving_snd.comp hd_pres.quasiMeasurePreserving
                filter_upwards [insertMode_ae S f₀ u, htail.ae (mult_ae S (g_fam α) w)] with x hx huq
                have huq' : u (x ∘ Fin.succ) =
                    (g_fam α (x ∘ Fin.succ) : ℂ) * w (x ∘ Fin.succ) := huq
                rw [hx, huq', norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  mul_pow, mul_pow, sq_abs]
                ring
        rw [hprod_eq]
        have hΨ_sq_int : Integrable (fun x => ‖(insertMode S n f₀ u) x‖ ^ 2)
            (fermionConfigMeasure S (n + 1)) :=
          (memLp_two_iff_integrable_sq_norm
            (Lp.aestronglyMeasurable (insertMode S n f₀ u))).1
            (Lp.memLp (insertMode S n f₀ u))
        have hlhs_int : Integrable
            (fun x => Real.sqrt (F_loc (x ∘ Fin.cast hN)) * ‖(insertMode S n f₀ u) x‖ ^ 2)
            (fermionConfigMeasure S (n + 1)) := by
          refine hΨ_sq_int.bdd_mul (c := Real.sqrt B_F)
            (Real.continuous_sqrt.measurable.comp (hF_meas.comp
              (measurable_pi_iff.mpr fun p => measurable_pi_apply _))).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (hF_bounds _).2
        have hrhs_x_int : Integrable
            (fun x => Real.sqrt (3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self) *
              ‖(insertMode S n f₀ u) x‖ ^ 2)
            (fermionConfigMeasure S (n + 1)) := by
          refine hΨ_sq_int.bdd_mul (c := Real.sqrt (3 * B_F + 24 * Real.pi * b_self))
            (Real.continuous_sqrt.measurable.comp (((hF_rest_meas.comp
              (measurable_pi_iff.mpr fun r => measurable_pi_apply _)).const_mul 3).add
              measurable_const)).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hF_rest_bdd _
        refine integral_mono hlhs_int hrhs_x_int fun x => ?_
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hF_loc_le_rest x)) (sq_nonneg _)
      rw [hres_id] at htrans
      have hmul_fld := mul_le_mul_of_nonneg_left hfld_int_out
        (show 0 ≤ C_osc * K_cap_α by dsimp [K_cap_α]; positivity)
      dsimp only [K_cap_α] at htrans hmul_fld
      linarith [htrans, hres_pair, hmul_fld]
    exact slice_weighted_kinetic_of_gateFamily hb hC_ins hC_trial hC_osc hC_dims
      hC_cnt_grad hC_sh hb_self hBF_nn y₀ hlo1 hlo2 g_fam G_fam
      hraw_lower_q hraw_sum_10_q hims_q hactive_q F_rest hF_rest_meas
      (fun q => hF_bounds (tagJoin hN ((z₀, 0), q))) w R_w hw2 hα_bound
  -- Sum `hslice_bound` over `(k_lvl : ℕ)` and `(σ : Fin 2)` in `ℝ≥0∞`!
  have hhasSum_to_tsum {f : ℕ → ℝ} {s : ℝ} (hf : ∀ k, 0 ≤ f k) (h : HasSum f s) :
      (∑' k, ENNReal.ofReal (f k)) = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf h.summable, h.tsum_eq]
  have htsum_cnt4 :
      (∑' k_lvl : ℕ, ∑ σ : Fin 2,
        ENNReal.ofReal (K_cnt4 *
          ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 4) *
            ‖columnSlice z k_lvl σ q‖ ^ 2 ∂μ_n)) ≤
        ENNReal.ofReal (K_cnt4 * ((4913 : ℝ) ^ 4 * C_cnt 4)) := by
    have hz_sq : Integrable (fun w : ColumnIndex n => ‖z w‖ ^ 2) (columnMeasure S n) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)
    have hint_col : Integrable
        (fun w : ColumnIndex n =>
          ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) w.2.2 : ℝ) ^ 4) * ‖z w‖ ^ 2)
        (columnMeasure S n) := by
      refine hz_sq.bdd_mul (c := (1 + (n : ℝ)) ^ 4)
        ((((measurable_taggedCount
          (measurableSet_radialCoreBall S y₀ (4 * b))).comp
          (measurable_snd.comp measurable_snd)).const_add 1).pow_const 4).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      have hnn : 0 ≤ 1 + taggedCount (radialCoreBall S y₀ (4 * b)) w.2.2 := by
        linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ (4 * b)) w.2.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 4)]
      exact pow_le_pow_left₀ hnn
        (by linarith [LocalBudget.taggedCount_le_card (radialCoreBall S y₀ (4 * b)) w.2.2]) 4
    have hsum_col : HasSum
        (fun k_lvl => ∑ σ : Fin 2, K_cnt4 *
          ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 4) *
            ‖columnSlice z k_lvl σ q‖ ^ 2 ∂μ_n)
        (K_cnt4 * ∫ w, ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) w.2.2 : ℝ) ^ 4) *
          ‖z w‖ ^ 2 ∂columnMeasure S n) := by
      refine ((hasSum_integral_columnSlices hint_col).mul_left K_cnt4).congr_fun fun k_lvl => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => congrArg (K_cnt4 * ·) (integral_congr_ae ?_)
      filter_upwards [columnSlice_ae z k_lvl σ] with q hq
      rw [hq]
    have hrew (k_lvl : ℕ) :
        (∑ σ : Fin 2, ENNReal.ofReal (K_cnt4 *
          ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 4) *
            ‖columnSlice z k_lvl σ q‖ ^ 2 ∂μ_n)) =
          ENNReal.ofReal (∑ σ : Fin 2, K_cnt4 *
            ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 4) *
              ‖columnSlice z k_lvl σ q‖ ^ 2 ∂μ_n) :=
      (ENNReal.ofReal_sum_of_nonneg fun σ _ =>
        mul_nonneg hK_cnt4 (integral_nonneg fun q =>
          mul_nonneg (pow_nonneg
            (by linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ (4 * b)) q]) 4)
            (sq_nonneg _))).symm
    simp_rw [hrew]
    rw [hhasSum_to_tsum
      (fun k_lvl => Finset.sum_nonneg fun σ _ =>
        mul_nonneg hK_cnt4 (integral_nonneg fun q =>
          mul_nonneg (pow_nonneg
            (by linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ (4 * b)) q]) 4)
            (sq_nonneg _)))
      hsum_col]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (patch_four_mul_count4_le hb hinp y₀) hK_cnt4)
  have htsum_res :
      (∑' k_lvl : ℕ, ∑ σ : Fin 2, ENNReal.ofReal (K_res * ‖columnSlice R_res k_lvl σ‖ ^ 2)) ≤
        ENNReal.ofReal (K_res * C_res ^ 2) := by
    have hsum_R : HasSum (fun k_lvl => ∑ σ : Fin 2, K_res * ‖columnSlice R_res k_lvl σ‖ ^ 2)
        (K_res * ‖R_res‖ ^ 2) :=
      ((hasSum_norm_sq_columnSlice R_res).mul_left K_res).congr_fun fun _ =>
        (Finset.mul_sum _ _ _).symm
    have hrew (k_lvl : ℕ) :
        (∑ σ : Fin 2, ENNReal.ofReal (K_res * ‖columnSlice R_res k_lvl σ‖ ^ 2)) =
          ENNReal.ofReal (∑ σ : Fin 2, K_res * ‖columnSlice R_res k_lvl σ‖ ^ 2) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg hK_res (sq_nonneg _)).symm
    simp_rw [hrew]
    rw [hhasSum_to_tsum (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg hK_res (sq_nonneg _))
      hsum_R]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg R_res) hR_norm 2) hK_res)
  have htsum_self :
      (∑' k_lvl : ℕ, ∑ σ : Fin 2, ENNReal.ofReal (K_self * ‖columnSlice z k_lvl σ‖ ^ 2)) ≤
        ENNReal.ofReal (K_self * C_mass ^ 2) := by
    have hsum_z : HasSum (fun k_lvl => ∑ σ : Fin 2, K_self * ‖columnSlice z k_lvl σ‖ ^ 2)
        (K_self * ‖z‖ ^ 2) :=
      ((hasSum_norm_sq_columnSlice z).mul_left K_self).congr_fun fun _ =>
        (Finset.mul_sum _ _ _).symm
    have hrew (k_lvl : ℕ) :
        (∑ σ : Fin 2, ENNReal.ofReal (K_self * ‖columnSlice z k_lvl σ‖ ^ 2)) =
          ENNReal.ofReal (∑ σ : Fin 2, K_self * ‖columnSlice z k_lvl σ‖ ^ 2) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg hK_self (sq_nonneg _)).symm
    simp_rw [hrew]
    rw [hhasSum_to_tsum (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg hK_self (sq_nonneg _))
      hsum_z]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hinp.norm_le 2) hK_self)
  have htsum_fld :
      (∑' k_lvl : ℕ, ∑ σ : Fin 2,
        ENNReal.ofReal K_fld *
          ∫⁻ q, ENNReal.ofReal (‖columnSlice z k_lvl σ q‖ ^ 2) * ENNReal.ofReal (F_rest q) ∂μ_n) ≤
        ENNReal.ofReal (K_fld * (4913 * C_fld)) := by
    have hspin_eq (σ : Fin 2) (q : SectorConfig n) :
        F_loc (tagJoin hN ((z₀, σ), q)) = F_rest q := by
      dsimp only [F_loc, F_rest]
      have hcl_eq : chargeList M hl (tagJoin hN ((z₀, σ), q)) =
          chargeList M hl (tagJoin hN ((z₀, 0), q)) := by
        unfold chargeList
        congr 1
        rw [List.ofFn_inj]
        funext p
        simp only [tagJoin_apply]
        cases Fin.cast hN p using Fin.cases with
        | zero => rfl
        | succ m => rfl
      rw [hcl_eq]
    have hpull_Kfld :
        (∑' k_lvl : ℕ, ∑ σ : Fin 2,
          ENNReal.ofReal K_fld *
            ∫⁻ q, ENNReal.ofReal (‖columnSlice z k_lvl σ q‖ ^ 2) *
              ENNReal.ofReal (F_rest q) ∂μ_n) =
          ENNReal.ofReal K_fld *
            ∫⁻ x, ENNReal.ofReal (F_loc x) ∂jetTagConfigLaw S hN z₀ z := by
      rw [lintegral_jetTagConfigLaw_eq_tsum hN z₀ z hF_meas.ennreal_ofReal,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun k_lvl => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => congrArg (ENNReal.ofReal K_fld * ·) ?_
      refine lintegral_congr fun q =>
        congrArg (ENNReal.ofReal (‖columnSlice z k_lvl σ q‖ ^ 2) * ENNReal.ofReal ·)
          (hspin_eq σ q).symm
    rw [hpull_Kfld, ENNReal.ofReal_mul hK_fld]
    exact mul_le_mul_of_nonneg_left (patch_four_mul_restoredField_le hb hinp y₀) bot_le
  have hweighted_total :
      (∑' k_lvl : ℕ, ∑ σ : Fin 2,
        ∫⁻ q, ENNReal.ofReal
            ((1 + taggedCount U_b q) *
              ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                ∑ d : Fin 3, ‖hardySectorGradient S (columnSlice z k_lvl σ) i d q‖ ^ 2) ∂μ_n) ≤
        ENNReal.ofReal C_wkin := by
    calc (∑' k_lvl : ℕ, ∑ σ : Fin 2,
          ∫⁻ q, ENNReal.ofReal
              ((1 + taggedCount U_b q) *
                ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3, ‖hardySectorGradient S (columnSlice z k_lvl σ) i d q‖ ^ 2) ∂μ_n)
        ≤ ∑' k_lvl : ℕ, ∑ σ : Fin 2,
            (ENNReal.ofReal (K_cnt4 *
                ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 4) *
                  ‖columnSlice z k_lvl σ q‖ ^ 2 ∂μ_n) +
              ENNReal.ofReal (K_res * ‖columnSlice R_res k_lvl σ‖ ^ 2) +
              ENNReal.ofReal (K_self * ‖columnSlice z k_lvl σ‖ ^ 2) +
              ENNReal.ofReal K_fld *
                ∫⁻ q, ENNReal.ofReal (‖columnSlice z k_lvl σ q‖ ^ 2) *
                  ENNReal.ofReal (F_rest q) ∂μ_n) :=
          tsum_le_tsum fun k_lvl => Finset.sum_le_sum fun σ _ => hslice_bound k_lvl σ
      _ = (∑' k_lvl : ℕ, ∑ σ : Fin 2,
            ENNReal.ofReal (K_cnt4 *
              ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * b)) q) ^ 4) *
                ‖columnSlice z k_lvl σ q‖ ^ 2 ∂μ_n)) +
          (∑' k_lvl : ℕ, ∑ σ : Fin 2,
            ENNReal.ofReal (K_res * ‖columnSlice R_res k_lvl σ‖ ^ 2)) +
          (∑' k_lvl : ℕ, ∑ σ : Fin 2,
            ENNReal.ofReal (K_self * ‖columnSlice z k_lvl σ‖ ^ 2)) +
          (∑' k_lvl : ℕ, ∑ σ : Fin 2,
            ENNReal.ofReal K_fld *
              ∫⁻ q, ENNReal.ofReal (‖columnSlice z k_lvl σ q‖ ^ 2) *
                ENNReal.ofReal (F_rest q) ∂μ_n) := by
          simp only [Finset.sum_add_distrib, tsum_add]
      _ ≤ ENNReal.ofReal (K_cnt4 * ((4913 : ℝ) ^ 4 * C_cnt 4)) +
          ENNReal.ofReal (K_res * C_res ^ 2) +
          ENNReal.ofReal (K_self * C_mass ^ 2) +
          ENNReal.ofReal (K_fld * (4913 * C_fld)) :=
          add_le_add (add_le_add (add_le_add htsum_cnt4 htsum_res) htsum_self) htsum_fld
      _ = ENNReal.ofReal C_wkin := by
          have h1 : 0 ≤ K_cnt4 * ((4913 : ℝ) ^ 4 * C_cnt 4) :=
            mul_nonneg hK_cnt4 (mul_nonneg (pow_nonneg (by norm_num) 4) (hC_cnt 4))
          have h2 : 0 ≤ K_res * C_res ^ 2 := mul_nonneg hK_res (sq_nonneg C_res)
          have h3 : 0 ≤ K_self * C_mass ^ 2 := mul_nonneg hK_self (sq_nonneg C_mass)
          have h4 : 0 ≤ K_fld * (4913 * C_fld) :=
            mul_nonneg hK_fld (mul_nonneg (by norm_num) hC_fld)
          rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3,
            ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h3) h4]
  -- Unweighted `jetColumnKineticBudget S U_b z` is pointwise `≤` the `(1 + taggedCount U_b)`-weighted sum!
  have hunweighted :
      jetColumnKineticBudget S U_b z ≤ ENNReal.ofReal C_wkin := by
    refine le_trans (tsum_le_tsum fun k_lvl => Finset.sum_le_sum fun σ _ => ?_)
      hweighted_total
    unfold kineticBudget
    refine lintegral_mono fun q => ?_
    have h1_le : (1 : ℝ) ≤ 1 + taggedCount U_b q := by
      linarith [LocalBudget.taggedCount_nonneg U_b q]
    have hsum_nn : 0 ≤ ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
        ∑ d : Fin 3, ‖hardySectorGradient S (columnSlice z k_lvl σ) i d q‖ ^ 2 :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have heq_enn :
        (∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ≥0∞)) (q i).1 *
          ∑ d : Fin 3,
            ENNReal.ofReal (‖hardySectorGradient S (columnSlice z k_lvl σ) i d q‖ ^ 2)) =
        ENNReal.ofReal (∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S (columnSlice z k_lvl σ) i d q‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hqi : (q i).1 ∈ U_b
      · rw [indicator_of_mem hqi, indicator_of_mem hqi, one_mul, one_mul,
          ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      · rw [indicator_of_notMem hqi, indicator_of_notMem hqi, zero_mul, zero_mul,
          ENNReal.ofReal_zero]
    rw [heq_enn]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hsum_nn h1_le)
  exact ⟨hunweighted, hweighted_total⟩

end ThermalCrystals.Ground.FieldWeightedJets
