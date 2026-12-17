import ThermalCrystals.Ground.ColumnChartKernel
import ThermalCrystals.Ground.OneHoleJetRowEquation
import ThermalCrystals.Ground.OneHoleJetTop
import ThermalCrystals.Ground.OneHoleExteriorForm
import ThermalCrystals.Ground.ColumnChartGradient
import ThermalCrystals.Ground.GenericAngularChartTranslation
import ThermalCrystals.Ground.SobolevTraceBase

/-! # The cut masked chart column in the one-hole form space

The smooth-masked tagged chart column `b F(x)` lies in the one-hole form domain for almost
every displacement. Cut radially by `χ(|x|)`, it lifts through the injective evaluation of
the Hilbert realization `Q` of the shifted one-hole exterior form to an `L²` function `u`
(`exists_oneHole_cut_column`).

* The realization norm of `χ b F(x)` is bounded by the mass and the spectator kinetic form
  of `χ F(x)` (`exists_form_norm_bound`). Both are square integrable on the chart ball,
  because the column and its spectator kinetic column are `L²` on the cell.
* The weak chart gradient of the cut column (`GroundCell.column_chart_weakGradient`) moves
  to displacement coordinates and through the bounded operator `s • b`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace ThermalCrystals.Ground
open GateKinetic

namespace OneHoleJetRowColumn

/-- A smooth radial cutoff: `1` up to `r`, `0` from `2r`. -/
def radialCutoff (r t : ℝ) : ℝ :=
  Real.smoothTransition ((4 * r ^ 2 - max t 0 ^ 2) / (3 * r ^ 2))

theorem radialCutoff_nonneg (r t : ℝ) : 0 ≤ radialCutoff r t :=
  Real.smoothTransition.nonneg _

theorem radialCutoff_le_one (r t : ℝ) : radialCutoff r t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem radialCutoff_eq_one {r t : ℝ} (hr : 0 < r) (ht : t ≤ r) : radialCutoff r t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  have h0 : 0 ≤ max t 0 := le_max_right _ _
  have h1 : max t 0 ≤ r := max_le ht hr.le
  nlinarith

theorem radialCutoff_eq_zero {r t : ℝ} (hr : 0 < r) (ht : 2 * r ≤ t) : radialCutoff r t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have h : max t 0 = t := max_eq_left (by linarith)
  rw [h]
  nlinarith

theorem radialCutoff_norm (r : ℝ) (x : Phys) :
    radialCutoff r ‖x‖ = Real.smoothTransition ((4 * r ^ 2 - ‖x‖ ^ 2) / (3 * r ^ 2)) := by
  rw [radialCutoff, max_eq_left (norm_nonneg x)]

theorem contDiff_radialCutoff (r : ℝ) : ContDiff ℝ ∞ (fun x : Phys => radialCutoff r ‖x‖) := by
  simp_rw [radialCutoff_norm]
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem hasCompactSupport_radialCutoff {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (fun x : Phys => radialCutoff r ‖x‖) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Phys) (2 * r)) fun x hx =>
    radialCutoff_eq_zero hr (by
      rw [mem_closedBall_zero_iff, not_le] at hx
      exact hx.le)

/-- The spectator kinetic form of a gated column is bounded by its mass and kinetic form. -/
theorem columnKinForm_columnMult_le {S : Lattice} {n : ℕ} {g : Rep n} (G : FirstDerivatives S g)
    {v : ColumnSpace S n} (hH1 : ∀ k σ, sectorMemH1 S (columnSlice v k σ))
    (hsum : Summable fun k : ℕ =>
      ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re) :
    columnKinForm (columnMult S g v) ≤
      (∑ i : Fin n, ∑ j : Fin 3, ‖GateKinetic.mult S (G.d i j)‖ ^ 2) * ‖v‖ ^ 2 +
        2 * ‖GateKinetic.mult S g‖ ^ 2 * columnKinForm v := by
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin 3, ‖GateKinetic.mult S (G.d i j)‖ ^ 2
  have hnorm := hasSum_norm_sq_columnSlice v
  have hle : ∀ k : ℕ, ∑ σ : Fin 2, (sectorKin S (columnSlice (columnMult S g v) k σ)
      (columnSlice (columnMult S g v) k σ)).re ≤
      B * (∑ σ : Fin 2, ‖columnSlice v k σ‖ ^ 2) + 2 * ‖GateKinetic.mult S g‖ ^ 2 *
        ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re := by
    intro k
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [columnSlice_columnMult_eq]
    refine (G.kinetic_le (columnSlice v k σ) (hH1 k σ)).trans ?_
    refine add_le_add ?_ le_rfl
    dsimp only [B]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := (GateKinetic.mult S (G.d i j)).le_opNorm (columnSlice v k σ)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hR : HasSum (fun k : ℕ => B * (∑ σ : Fin 2, ‖columnSlice v k σ‖ ^ 2) +
      2 * ‖GateKinetic.mult S g‖ ^ 2 *
        ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re)
      (B * ‖v‖ ^ 2 + 2 * ‖GateKinetic.mult S g‖ ^ 2 * columnKinForm v) :=
    (hnorm.mul_left B).add (hsum.hasSum.mul_left _)
  have hnn : ∀ k : ℕ, 0 ≤ ∑ σ : Fin 2, (sectorKin S (columnSlice (columnMult S g v) k σ)
      (columnSlice (columnMult S g v) k σ)).re := fun k =>
    Finset.sum_nonneg fun σ _ => by
      rw [columnSlice_columnMult_eq]
      exact (sectorKin_self_nonneg S _ (G.mult_H1 _ (hH1 k σ)).1).2
  have hL : Summable fun k : ℕ => ∑ σ : Fin 2, (sectorKin S (columnSlice (columnMult S g v) k σ)
      (columnSlice (columnMult S g v) k σ)).re :=
    hR.summable.of_nonneg_of_le hnn hle
  exact hasSum_le hle hL.hasSum hR

theorem columnKinForm_nonneg {S : Lattice} {n : ℕ} {v : ColumnSpace S n}
    (hH1 : ∀ k σ, sectorMemH1 S (columnSlice v k σ)) : 0 ≤ columnKinForm v :=
  tsum_nonneg fun k => Finset.sum_nonneg fun σ _ => (sectorKin_self_nonneg S _ (hH1 k σ)).2

/-- In a fixed system the realization norm of a smooth-masked hole-free vector is bounded
by its mass and its spectator kinetic form. -/
theorem exists_form_norm_bound {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (z : Cell) (width shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g z width shift) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Q.Carrier) (v : ColumnSpace (Λ.supercell l hl) (spectators M l)),
      OneHoleFormDomain z 0 v →
      Q.evaluation q = oneHoleSmoothMask (Λ.supercell l hl) (spectators M l) z width v →
      ‖q‖ ^ 2 ≤ C * (‖v‖ ^ 2 + columnKinForm v) := by
  let S := Λ.supercell l hl
  let n := spectators M l
  obtain ⟨a, b', D, ha, hb, -, hF⟩ := E.oneHole_fixed_form_bounds z
  let G := oneHoleSmoothFirstDerivatives S n z width
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin 3, ‖GateKinetic.mult S (G.d i j)‖ ^ 2
  let K : ℝ := 2 * ‖GateKinetic.mult S (oneHoleSmoothRep z width n)‖ ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ K := by positivity
  refine ⟨(1 + a) * (B + K) + b' + |shift|, by positivity, fun q v hv hq => ?_⟩
  have hw : OneHoleFormDomain z width (Q.evaluation q) := by
    have h : Q.evaluation q ∈ Set.range Q.evaluation := Set.mem_range_self q
    rw [Q.range_eq] at h
    exact h
  have h1 := OneHoleJetTop.norm_sq_eq_holeForm E g z width shift Q q
  have h2 := (hF (Q.evaluation q) (hw.toSpectatorFormDomain E z z width)).2
  rw [hq] at h1 h2
  have h3 := columnKinForm_columnMult_le G hv.memH1 hv.kin_summable
  rw [← oneHoleSmoothMask_eq_columnMult] at h3
  have h4 := norm_oneHoleSmoothMask_apply_le S n z width v
  have h4' : ‖oneHoleSmoothMask S n z width v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h4 2
  have hk : 0 ≤ columnKinForm v := columnKinForm_nonneg hv.memH1
  have hs : shift * ‖oneHoleSmoothMask S n z width v‖ ^ 2 ≤
      |shift| * ‖oneHoleSmoothMask S n z width v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  change ‖q‖ ^ 2 ≤ ((1 + a) * (B + K) + b' + |shift|) * (‖v‖ ^ 2 + columnKinForm v)
  have e1 : (1 + a) * columnKinForm (oneHoleSmoothMask S n z width v) ≤
      (1 + a) * (B * ‖v‖ ^ 2 + K * columnKinForm v) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have e2 : (b' + |shift|) * ‖oneHoleSmoothMask S n z width v‖ ^ 2 ≤ (b' + |shift|) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h4' (by positivity)
  have e3 : 0 ≤ (1 + a) * K * ‖v‖ ^ 2 := by positivity
  have e4 : 0 ≤ (1 + a) * B * columnKinForm v := by positivity
  have e5 : 0 ≤ (b' + |shift|) * columnKinForm v := by positivity
  nlinarith only [h1, h2, hs, e1, e2, e3, e4, e5]

end OneHoleJetRowColumn

open OneHoleJetRowColumn in
/-- **The cut masked chart column in the one-hole form space.** On a uniform chart ball,
the radially cut, smooth-masked tagged chart column `χ(|x|) b F(x)` lifts to an `L²`
function `u` with values in the Hilbert realization of the shifted one-hole exterior form.
Every scalar multiple of its ambient image has the weak chart gradient `s • du`. -/
theorem exists_oneHole_cut_column {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ R > (0:ℝ), ∀ r : ℝ, 0 < r → r ≤ R →
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) ∧
      HasCompactSupport (fun x : Phys => χ ‖x‖) ∧
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t, t ≤ r → χ t = 1) ∧ (∀ t, 2 * r ≤ t → χ t = 0) ∧
    ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (shift : ℝ)
      (Q : E.OneHoleShiftedExteriorForm g (Transport.cellPoint (Λ.supercell l hl) c)
        (δ / (l:ℝ)) shift),
      let S := Λ.supercell l hl
      let n := spectators M l
      let b := oneHoleSmoothMask S n (Transport.cellPoint S c) (δ / (l:ℝ))
      ∃ (u : Lp Q.Carrier 2 (volume : Measure Phys))
        (du : Fin 3 → Lp (ColumnSpace S n) 2 (volume : Measure Phys)),
        (∀ᵐ x ∂(volume : Measure Phys),
          Q.evaluation (u x) = (χ ‖x‖ : ℂ) • b (E.chartColumn c x)) ∧
        ∀ s : ℂ, HasHilbertWeakGradient ((s • Q.evaluation).compLp u) (fun j => s • du j) := by
  obtain ⟨ρ₀, hρ₀, hchart⟩ := PhysicalBoundary.supercell_chart_radius Λ
  refine ⟨ρ₀ / 4, by positivity, fun r hr hrR => ?_⟩
  refine ⟨radialCutoff r, contDiff_radialCutoff r, hasCompactSupport_radialCutoff hr,
    fun t => ⟨radialCutoff_nonneg r t, radialCutoff_le_one r t⟩,
    fun t ht => radialCutoff_eq_one hr ht, fun t ht => radialCutoff_eq_zero hr ht, 0,
    fun l hl _ E g shift Q => ?_⟩
  intro S n b
  obtain ⟨bc, hbc⟩ := hchart l hl c
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  let z := Transport.cellPoint S c
  let width := δ / (l : ℝ)
  -- the cutoff about the centre
  let ψ : Phys → ℝ := fun y => radialCutoff r ‖y - c‖
  have hψs : ContDiff ℝ ∞ ψ := (contDiff_radialCutoff r).comp (contDiff_id.sub contDiff_const)
  have hψ0 : ∀ y, y ∉ closedBall c (2 * r) → ψ y = 0 := fun y hy =>
    radialCutoff_eq_zero hr (by
      rw [mem_closedBall, dist_eq_norm, not_le] at hy
      exact hy.le)
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall c (2 * r)) hψ0
  have hψin : tsupport ψ ⊆ hardyChartRegion S bc := by
    have hsub : closedBall c (2 * r) ⊆ ball c ρ₀ := closedBall_subset_ball (by linarith)
    refine (closure_minimal (fun y hy => ?_) (isClosed_closedBall (x := c) (ε := 2 * r))).trans
      (hsub.trans hbc)
    by_contra h
    exact hy (hψ0 y h)
  have hψx : ∀ x : Phys, ψ (x + c) = radialCutoff r ‖x‖ := fun x => by
    simp only [ψ, add_sub_cancel_right]
  have hlift : ∀ x : Phys, S.lift E.column (x + c) = E.chartColumn c x := fun x => by
    rw [GroundCell.chartColumn, add_comm]
  -- the weak chart gradient of the cut column
  let Gr : Fin 3 → Phys → ColumnSpace S n := fun a y =>
    gradient ψ y a • S.lift E.column y + ψ y • S.lift (E.columnGrad a) y
  have hW := E.column_chart_weakGradient bc ψ hψs hψc hψin
  have hf := E.column_chart_memLp bc ψ hψs hψc hψin
  have hG := E.column_chartGradient_memLp bc ψ hψs hψc hψin
  have hW' : HasHilbertWeakGradientN (fun y : Phys => ψ y • S.lift E.column y) Gr := hW
  have hT : HasHilbertWeakGradientN (fun x : Phys => ψ (x + c) • S.lift E.column (x + c))
      (fun a x => Gr a (x + c)) :=
    ColumnEngine.weakGradient_translate (u := fun y : Phys => ψ y • S.lift E.column y) (g := Gr) c hW'
  have mp := measurePreserving_add_right (volume : Measure Phys) c
  have hf' : MemLp (fun x : Phys => ψ (x + c) • S.lift E.column (x + c)) 2 volume :=
    hf.comp_measurePreserving mp
  have hG' : ∀ a, MemLp (fun x : Phys => Gr a (x + c)) 2 volume := fun a =>
    (hG a).comp_measurePreserving mp
  -- the realization carrier is Polish and the evaluation is a measurable embedding
  let _ : MeasurableSpace Q.Carrier := borel Q.Carrier
  have _ : BorelSpace Q.Carrier := ⟨rfl⟩
  let _ : MeasurableSpace (ColumnSpace S n) := borel (ColumnSpace S n)
  have _ : BorelSpace (ColumnSpace S n) := ⟨rfl⟩
  have hinj : Function.Injective Q.evaluation :=
    OneHoleJetTop.NormingFormRealization.evaluation_injective Q
  have _ : TopologicalSpace.SeparableSpace Q.Carrier :=
    OneHoleJetTop.separableSpace_of_injective _ hinj
  have hI : MeasurableEmbedding Q.evaluation := Q.evaluation.continuous.measurableEmbedding hinj
  -- the cut masked column and its range membership
  let f : Phys → ColumnSpace S n := fun x => (radialCutoff r ‖x‖ : ℂ) • b (E.chartColumn c x)
  have hrange : ∀ᵐ x ∂(volume : Measure Phys), f x ∈ Set.range Q.evaluation := by
    filter_upwards [E.ae_oneHoleSmoothMask_chartColumn_formDomain c hδ] with x hx
    rw [Q.range_eq]
    exact hx.smul _
  have hev : ∀ᵐ x ∂(volume : Measure Phys), Q.evaluation (hI.invFun (f x)) = f x := by
    filter_upwards [hrange] with x hx
    obtain ⟨q, hq⟩ := hx
    rw [← hq, hI.leftInverse_invFun q]
  have hFm : AEStronglyMeasurable (fun x => E.chartColumn c x) (volume : Measure Phys) :=
    (E.column_stronglyMeasurable.comp_measurable
      ((PhysicalSpectator.measurable_greenProjection _).comp
        (measurable_const_add c))).aestronglyMeasurable
  have hfm : AEStronglyMeasurable f (volume : Measure Phys) :=
    (Complex.continuous_ofReal.comp (contDiff_radialCutoff r).continuous).aestronglyMeasurable.smul
      (b.continuous.comp_aestronglyMeasurable hFm)
  have hpm : AEStronglyMeasurable (fun x => hI.invFun (f x)) (volume : Measure Phys) :=
    (hI.measurable_invFun.comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable
  -- the squared realization norm is dominated by the cut column mass and kinetic energy
  obtain ⟨C, hC0, hC⟩ := exists_form_norm_bound E g z width shift Q
  have hK : MemLp (fun y => ψ y • S.lift E.restKinColumn y) 2 volume :=
    ColumnChart.cutoff_memLp S bc (E.levelColumn_memLp _) ψ hψs hψc hψin
  have hK' : MemLp (fun x : Phys => ψ (x + c) • S.lift E.restKinColumn (x + c)) 2 volume :=
    hK.comp_measurePreserving mp
  let Bd : Phys → ℝ := fun x => 2 * C * (‖ψ (x + c) • S.lift E.column (x + c)‖ ^ 2 +
    ‖ψ (x + c) • S.lift E.restKinColumn (x + c)‖ ^ 2)
  have hBd : Integrable Bd volume :=
    (((memLp_two_iff_integrable_sq_norm hf'.aestronglyMeasurable).1 hf').add
      ((memLp_two_iff_integrable_sq_norm hK'.aestronglyMeasurable).1 hK')).const_mul (2 * C)
  have hbound : ∀ᵐ x ∂(volume : Measure Phys), ‖hI.invFun (f x)‖ ^ 2 ≤ Bd x := by
    filter_upwards [hev, ae_chart_of_ae_cellMeasure E.ae_column_oneHoleFormDomain_zero c,
      ae_chart_of_ae_cellMeasure E.columnKinForm_column c] with x hx hdom hkin
    let v := E.chartColumn c x
    let K := S.lift E.restKinColumn (x + c)
    let t := radialCutoff r ‖x‖
    have hdv : OneHoleFormDomain z 0 v := hdom z
    have hbv : b v ∈ Set.range Q.evaluation := by
      rw [Q.range_eq]
      exact hdv.smoothMask_of_zero (div_pos hδ hl')
    obtain ⟨q₀, hq₀⟩ := hbv
    have hq : hI.invFun (f x) = (t : ℂ) • q₀ := by
      apply hinj
      rw [hx, map_smul, hq₀]
    have h1 := hC q₀ v hdv hq₀
    have hkin' : columnKinForm v ≤ ‖v‖ ^ 2 + ‖K‖ ^ 2 := by
      have e : columnKinForm v = (inner ℂ v K).re := by
        rw [show K = E.restKinColumn (greenProjection S (c + x)) by
          simp only [K, Lattice.lift, add_comm]; rfl]
        exact hkin
      rw [e]
      have h2 : (inner ℂ v K).re ≤ ‖v‖ * ‖K‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm v K)
      nlinarith [sq_nonneg (‖v‖ - ‖K‖)]
    have hq2 : ‖hI.invFun (f x)‖ ^ 2 = t ^ 2 * ‖q₀‖ ^ 2 := by
      rw [hq, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hBx : Bd x = 2 * C * (t ^ 2 * ‖v‖ ^ 2 + t ^ 2 * ‖K‖ ^ 2) := by
      simp only [Bd, hψx, hlift, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, t, v, K]
    rw [hq2, hBx]
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have h3 := mul_le_mul_of_nonneg_left h1 ht2
    have h4 : C * (‖v‖ ^ 2 + columnKinForm v) ≤ C * (2 * (‖v‖ ^ 2 + ‖K‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖K‖, sq_nonneg ‖v‖]) hC0
    have h5 := mul_le_mul_of_nonneg_left h4 ht2
    nlinarith only [h3, h5]
  have hint : Integrable (fun x => ‖hI.invFun (f x)‖ ^ 2) (volume : Measure Phys) :=
    hBd.mono' (hpm.norm.pow 2) (hbound.mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hx)
  have hmem : MemLp (fun x => hI.invFun (f x)) 2 (volume : Measure Phys) :=
    (memLp_two_iff_integrable_sq_norm hpm).2 hint
  -- the realization-valued column and the gradient columns
  let u : Lp Q.Carrier 2 (volume : Measure Phys) := hmem.toLp _
  have hu : ∀ᵐ x ∂(volume : Measure Phys), Q.evaluation (u x) = f x := by
    filter_upwards [hmem.coeFn_toLp, hev] with x h1 h2
    rw [h1, h2]
  let du : Fin 3 → Lp (ColumnSpace S n) 2 (volume : Measure Phys) := fun a =>
    b.compLp ((hG' a).toLp _)
  refine ⟨u, du, hu, fun s => ?_⟩
  let T : ColumnSpace S n →L[ℝ] ColumnSpace S n := (s • b).restrictScalars ℝ
  have hTm := hT.map_clm (hf'.locallyIntegrable (by norm_num))
    (fun a => (hG' a).locallyIntegrable (by norm_num)) T
  refine ColumnChart.congr_ae hTm ?_ fun a => ?_
  · filter_upwards [ContinuousLinearMap.coeFn_compLp (s • Q.evaluation) u, hu] with x h1 h2
    rw [h1, smul_apply, h2]
    change s • b (ψ (x + c) • S.lift E.column (x + c)) = s • f x
    rw [hψx, hlift, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
    rfl
  · filter_upwards [ContinuousLinearMap.coeFn_compLp b ((hG' a).toLp _), (hG' a).coeFn_toLp]
      with x h1 h2
    change s • b (Gr a (x + c)) = s • (du a) x
    rw [h1, h2]
