module

public import ThermalCrystals.Ground.ColumnDensityTransport
public import ThermalCrystals.Ground.TransportHoleLower
public import ThermalCrystals.Ground.ColumnTransportEnergy
public import ThermalCrystals.Ground.OrientationMean

/-! # Variational inequality for one local rotation

The kinetic and pair energies of the rotated trial increase by a small amount, so by the
variational principle its interaction with the combined potential cannot increase by more. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Spectator Transport


private theorem shifted_column_density_integral {S : Lattice} {n : ℕ}
    {v : ColumnSpace S n} {ρ : Cell → ℝ} (hρ : IsColumnDensity S v ρ)
    {F : Cell → ℝ} (hF : Measurable F)
    (hpos : ∀ᵐ p ∂columnMeasure S n, v p ≠ 0 → ∀ i, 0 ≤ F (p.2.2 i).1)
    (hInt : Integrable (fun p => (∑ i, F (p.2.2 i).1) * ‖v p‖ ^ 2) (columnMeasure S n)) :
    Integrable (fun θ => F θ * ρ θ) (cellMeasure S) ∧
      (∫ θ, F θ * ρ θ ∂cellMeasure S) =
        ∫ p, (∑ i, F (p.2.2 i).1) * ‖v p‖ ^ 2 ∂columnMeasure S n := by
  let A : ColumnIndex n → ℝ := fun p => (∑ i, F (p.2.2 i).1) * ‖v p‖ ^ 2
  let Fp : Cell → ℝ := fun θ => max (F θ) 0
  let Fn : Cell → ℝ := fun θ => max (-F θ) 0
  have hFp : Measurable Fp := hF.max measurable_const
  have hFn : Measurable Fn := hF.neg.max measurable_const
  have hp := columnDensity_lintegral_eq hρ hFp (fun _ => le_max_right _ _)
  have hn := columnDensity_lintegral_eq hρ hFn (fun _ => le_max_right _ _)
  have hA₀ : ∀ᵐ p ∂columnMeasure S n, 0 ≤ A p := by
    filter_upwards [hpos] with p hp
    by_cases h : v p = 0
    · simp [A, h]
    · exact mul_nonneg (Finset.sum_nonneg fun i _ => hp h i) (sq_nonneg _)
  have ep : ∀ᵐ p ∂columnMeasure S n,
      ENNReal.ofReal (∑ i, Fp (p.2.2 i).1) * ‖v p‖ₑ ^ 2 = ENNReal.ofReal (A p) := by
    filter_upwards [hpos] with p hp
    by_cases h : v p = 0
    · simp [A, h]
    rw [enorm_sq_column, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [show (∑ i, Fp (p.2.2 i).1) = ∑ i, F (p.2.2 i).1 from
      Finset.sum_congr rfl fun i _ => max_eq_left (hp h i)]
  have en : ∀ᵐ p ∂columnMeasure S n,
      ENNReal.ofReal (∑ i, Fn (p.2.2 i).1) * ‖v p‖ₑ ^ 2 = 0 := by
    filter_upwards [hpos] with p hp
    by_cases h : v p = 0
    · simp [h]
    have hh (i : Fin n) : Fn (p.2.2 i).1 = 0 := max_eq_right (neg_nonpos.mpr (hp h i))
    simp [hh]
  have hρ₀ := columnDensity_ae_nonneg hρ
  have hRead (J : Cell → ℝ) (hJ : ∀ θ, 0 ≤ J θ) :
      (∫⁻ θ, ENNReal.ofReal (J θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S) =
      ∫⁻ θ, ENNReal.ofReal ‖J θ * ρ θ‖ ∂cellMeasure S := by
    apply lintegral_congr_ae
    filter_upwards [hρ₀] with θ hθ
    rw [Real.norm_of_nonneg (mul_nonneg (hJ θ) hθ), ENNReal.ofReal_mul (hJ θ)]
  have hpEq : (∫⁻ θ, ENNReal.ofReal ‖Fp θ * ρ θ‖ ∂cellMeasure S) =
      ENNReal.ofReal (∫ p, A p ∂columnMeasure S n) := by
    rw [← hRead Fp (fun _ => le_max_right _ _), ← hp, lintegral_congr_ae ep]
    exact (ofReal_integral_eq_lintegral_ofReal hInt hA₀).symm
  have hnEq : (∫⁻ θ, ENNReal.ofReal ‖Fn θ * ρ θ‖ ∂cellMeasure S) = 0 := by
    rw [← hRead Fn (fun _ => le_max_right _ _), ← hn, lintegral_congr_ae en, lintegral_zero]
  have hpInt : Integrable (fun θ => Fp θ * ρ θ) (cellMeasure S) :=
    ⟨hFp.aestronglyMeasurable.mul hρ.1.aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).2 (by rw [hpEq]; exact ENNReal.ofReal_lt_top)⟩
  have hnInt : Integrable (fun θ => Fn θ * ρ θ) (cellMeasure S) :=
    ⟨hFn.aestronglyMeasurable.mul hρ.1.aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).2 (by rw [hnEq]; exact ENNReal.zero_lt_top)⟩
  have hpn : ∀ᵐ θ ∂cellMeasure S, 0 ≤ Fp θ * ρ θ :=
    hρ₀.mono fun θ hθ => mul_nonneg (le_max_right _ _) hθ
  have hnn : ∀ᵐ θ ∂cellMeasure S, 0 ≤ Fn θ * ρ θ :=
    hρ₀.mono fun θ hθ => mul_nonneg (le_max_right _ _) hθ
  have hP : (∫ θ, Fp θ * ρ θ ∂cellMeasure S) = ∫ p, A p ∂columnMeasure S n := by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hpn) (integral_nonneg_of_ae hA₀)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hpInt hpn]
    refine (lintegral_congr_ae ?_).trans hpEq
    exact hpn.mono fun θ hθ => congrArg ENNReal.ofReal (Real.norm_of_nonneg hθ).symm
  have hN : (∫ θ, Fn θ * ρ θ ∂cellMeasure S) = 0 := by
    have h0 : ENNReal.ofReal (∫ θ, Fn θ * ρ θ ∂cellMeasure S) = 0 := by
      rw [ofReal_integral_eq_lintegral_ofReal hnInt hnn]
      refine (lintegral_congr_ae ?_).trans hnEq
      exact hnn.mono fun θ hθ => congrArg ENNReal.ofReal (Real.norm_of_nonneg hθ).symm
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (integral_nonneg_of_ae hnn)
  have hsub : (fun θ => Fp θ * ρ θ - Fn θ * ρ θ) = (fun θ => F θ * ρ θ) := by
    funext θ
    dsimp only [Fp, Fn]
    by_cases hθ : 0 ≤ F θ
    · rw [max_eq_left hθ, max_eq_right (neg_nonpos.mpr hθ), zero_mul, sub_zero]
    · rw [max_eq_right (le_of_not_ge hθ), max_eq_left (neg_nonneg.mpr (le_of_not_ge hθ))]
      ring
  refine ⟨(hpInt.sub hnInt).congr (ae_of_all _ (congrFun hsub)), ?_⟩
  rw [← hsub, integral_sub hpInt hnInt, hP, hN, sub_zero]

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The potential of the nuclei and of one electron held at `c`, on the torus. -/
private def centreCellPotential (E : GroundCell M l hl)
    (g : GreenLocalRepresentative S E.cell.green) (c : Phys) (θ : Cell) : ℝ :=
  nuclearPotential M l hl g.value θ - g.value (θ - reducePosition S c)

private theorem centreCellPotential_measurable (E : GroundCell M l hl)
    (g : GreenLocalRepresentative S E.cell.green) (c : Phys) :
    Measurable (centreCellPotential E g c) :=
  (measurable_nuclearPotential (M := M) (hl := hl)
    (measurable_greenRepresentative g)).sub
      ((measurable_greenRepresentative g).comp (measurable_id.sub_const _))

private theorem centreCellPotential_lower (E : GroundCell M l hl)
    (g : GreenLocalRepresentative S E.cell.green) (c : Phys) {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, ∀ θ : Cell, θ ∉ torusBall S c b →
      (∀ j s, θ ≠ nucleusCell M l hl j s) → 0 ≤ centreCellPotential E g c θ + B := by
  obtain ⟨Bn, hBn⟩ := nuclearPotential_lower (M := M) g
  let U : Set Cell := greenProjection S '' ball 0 (b / 2)
  have hU : IsOpen U := (greenProjection_openQuotient S).isOpenMap _ isOpen_ball
  have hU₀ : (0 : Cell) ∈ U := ⟨0, mem_ball_self (half_pos hb), greenProjection_zero S⟩
  obtain ⟨Bt, hBt⟩ := hU.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (g.continuous.mono (fun θ hθ hz => hθ (hz ▸ hU₀) : Uᶜ ⊆ ({0}ᶜ : Set Cell)))
  have hc₀ : ‖c - c‖ < b / 2 := by rw [sub_self, norm_zero]; exact half_pos hb
  refine ⟨Bn + Bt, fun θ hθ hN => ?_⟩
  have hT := hBt _ (sub_reducePosition_not_mem_ball hθ hc₀)
  rw [Real.norm_eq_abs] at hT
  change |g.value (θ - reducePosition S c)| ≤ Bt at hT
  unfold centreCellPotential
  linarith only [hBn θ hN, (abs_le.mp hT).2]

private theorem centre_integral_eq_cell (E : GroundCell M l hl)
    (g : GreenLocalRepresentative S E.cell.green) (c : Phys) {R : ℝ}
    (hfit : ChartFits S R) (φ : Phys → Phys)
    (hfix : ∀ x, R < ‖x - c‖ → φ x = x) (hφ : Measurable φ)
    (ρ : Cell → ℝ) (hρ : Measurable ρ) :
    (∫ x, ρ (reducePosition S x) * (heldPotential M l hl g.value c (φ x) -
      heldPotential M l hl g.value c x)) =
      ∫ θ, (centreCellPotential E g c (cellPush S c φ θ) - centreCellPotential E g c θ) *
        ρ θ ∂cellMeasure S := by
  let U := heldPotential M l hl g.value c
  let W : Phys → ℝ := fun x => ρ (reducePosition S x) * (U (φ x) - U x)
  let C := hardyChartRegion S (centredChart S c)
  have hU : Measurable U := (centreCellPotential_measurable E g c).comp (measurable_reducePosition S)
  have hW : Measurable W :=
    (hρ.comp (measurable_reducePosition S)).mul ((hU.comp hφ).sub hU)
  have hC : MeasurableSet C := measurableSet_hardyChartRegion S _
  have hSupport (x : Phys) (hx : x ∉ C) : W x = 0 := by
    have h : R < ‖x - c‖ := by
      by_contra! hr
      have hr₂ : ‖x - c‖ ≤ 2 * R := by linarith [norm_nonneg (x - c)]
      exact hx (closedBall_subset_chartRegion hfit c (mem_closedBall_iff_norm.mpr hr₂))
    simp only [W, hfix x h, sub_self, mul_zero]
  have hMap : MeasurePreserving (chartPoint S c) (cellMeasure S) (volume.restrict C) :=
    measurePreserving_hardyChartPosition S (centredChart S c)
  calc
    _ = ∫ x in C, W x := by
      rw [← integral_indicator hC]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact hSupport x hx
    _ = ∫ θ, W (chartPoint S c θ) ∂cellMeasure S := by
      rw [← hMap.map_eq, integral_map hMap.measurable.aemeasurable hW.aestronglyMeasurable]
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun θ => ?_
      simp only [W, U, heldPotential, centreCellPotential, cellPush, reducePosition_chartPoint]
      ring


private theorem trial_pair_integrable (E : GroundCell M l hl) (c : Phys)
    {η : NeutralSmear} {a : ℝ} (ha : GreenSmear a η.profile) {v : ColumnSpace S n}
    (hv : SpectatorFormDomain E (reducePosition S c) v) :
    Integrable (fun p => pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2) (columnMeasure S n) := by
  obtain ⟨_, _, hp⟩ := pairEnergy_form_bound S n E.cell.green_eq ha
  have hm := aestronglyMeasurable_pairEnergy S n E.cell.green_eq.1.aestronglyMeasurable
  exact (column_absWeight_form_bound hm hp hv.memH1 hv.kin_summable).1.mono'
    ((aestronglyMeasurable_spectatorWeight hm).mul ((Lp.aestronglyMeasurable v).norm.pow 2))
    (ae_of_all _ fun p => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v p‖)])

private theorem centre_potential_column_split (E : GroundCell M l hl)
    (g : GreenLocalRepresentative S E.cell.green) (hg : g.value = E.greenRep) (c : Phys)
    (B : ℝ) (v : ColumnSpace S n) (hv : SpectatorFormDomain E (reducePosition S c) v)
    (hp : Integrable (fun p => pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2) (columnMeasure S n)) :
    let F := fun θ => centreCellPotential E g c θ + B
    let V := fun p : ColumnIndex n => (∑ i, F (p.2.2 i).1) * ‖v p‖ ^ 2
    Integrable V (columnMeasure S n) ∧
    (∫ p, V p ∂columnMeasure S n) =
      (∫ p, pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n) -
      (∫ p, holeCoulomb M l hl E.cell.green (reducePosition S c) p.2.2 * ‖v p‖ ^ 2
        ∂columnMeasure S n) +
      ∫ p, ((n : ℝ) * B) * ‖v p‖ ^ 2 ∂columnMeasure S n := by
  intro F V
  have hh := integrable_holeCoulomb E hv
  have hs := (integrable_norm_sq_Lp v).const_mul ((n : ℝ) * B)
  have he : ∀ᵐ p ∂columnMeasure S n,
      V p = pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2 -
        holeCoulomb M l hl E.cell.green (reducePosition S c) p.2.2 * ‖v p‖ ^ 2 +
        ((n : ℝ) * B) * ‖v p‖ ^ 2 := by
    filter_upwards [ae_spectators_off_nuclei E g hg,
      E.ae_spectatorPoint_ne (reducePosition S c)] with p hn ht
    have hn' (i : Fin n) := (hn i).2
    have ht' (i : Fin n) : g.value ((p.2.2 i).1 - reducePosition S c) =
        E.cell.green ((p.2.2 i).1 - reducePosition S c) := by
      rw [hg]
      exact (ht i).2
    simp only [V, F, centreCellPotential, hn', ht', holeCoulomb, spectatorCoulomb_eq_pairEnergy_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨((hp.sub hh).add hs).congr (he.mono fun _ h => h.symm), ?_⟩
  rw [integral_congr_ae he, ← integral_sub hp hh]
  exact integral_add (hp.sub hh) hs

set_option maxHeartbeats 1500000 in
/-- The increment of the combined potential under the rotation, integrated against the trial
density, is bounded by the energy of the trial above the lower bound of the form plus the kinetic
and pair increments of the inversely rotated trial. -/
theorem compact_twist_signed_centre_bound (E : GroundCell M l hl)
    (g : GreenLocalRepresentative S E.cell.green) (hg : g.value = E.greenRep) (c : Phys)
    {η : NeutralSmear} {a : ℝ} (ha : GreenSmear a η.profile)
    {R K K₂ : ℝ} {fv : Phys → Phys} {φ : ℝ → Phys → Phys}
    (hL : LocalFlow c R K K₂ fv φ) (hfit : ChartFits S R) (t : ℝ)
    (h : MeasurePreserving (columnPush S c (φ (-t)) («n» := n)) (columnMeasure S n) (columnMeasure S n))
    (v : ColumnSpace S n) (ρ : Cell → ℝ) (hρ : IsColumnDensity S v ρ) (hρm : Measurable ρ)
    (hv : SpectatorFormDomain E (reducePosition S c) v)
    {b Cb H X : ℝ} (hb : 0 < b) (hLower : OneHoleLowerAt E c b Cb)
    (hvhole : HasHole S c b v) (hUnit : ‖v‖ = 1)
    (hUpper : holeForm E (reducePosition S c) v ≤ H) :
    let w := columnPull S c (φ (-t)) h v
    SpectatorFormDomain E (reducePosition S c) w →
    HasHole S c b w →
    (columnKinForm w + ∫ p, pairEnergy E.cell.green p.2.2 * ‖w p‖ ^ 2 ∂columnMeasure S n) -
      (columnKinForm v + ∫ p, pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n) ≤ X →
    (∫ x, ρ (reducePosition S x) * (heldPotential M l hl g.value c (φ t x) -
      heldPotential M l hl g.value c x)) ≤ Cb + H + X := by
  intro w hw hwhole hKP
  let U := centreCellPotential E g c
  let push := cellPush S c (φ t)
  obtain ⟨B, hB⟩ := centreCellPotential_lower E g c hb
  let F : Cell → ℝ := fun θ => U θ + B
  have hF : Measurable F := (centreCellPotential_measurable E g c).add_const B
  have hcf := cellPush_flow S c R K K₂ fv φ hL hfit t
  have hpush : MeasurePreserving (columnPush S c (φ t) («n» := n))
      (columnMeasure S n) (columnMeasure S n) :=
    columnPush_measurePreserving S c _ (configPush_measurePreserving S c _ hcf.1)
  have hinv (p : ColumnIndex n) :
      columnPush S c (φ (-t)) (columnPush S c (φ t) p) = p := by
    have he : configPush S c (φ (-t)) (configPush S c (φ t) p.2.2) = p.2.2 := by
      funext i
      exact Prod.ext (hcf.2 (p.2.2 i).1) rfl
    change (p.1, p.2.1, configPush S c (φ (-t)) (configPush S c (φ t) p.2.2)) = p
    rw [he]
  have hpos {u : ColumnSpace S n} (hhole : HasHole S c b u) :
      ∀ᵐ p ∂columnMeasure S n, u p ≠ 0 → ∀ i, 0 ≤ F (p.2.2 i).1 := by
    filter_upwards [hhole, ae_spectators_off_nuclei E g hg] with p hh hn
    exact fun hz i => hB _ (notMem_of_electronCount_eq_zero (hh hz) i) (hn i).1
  have hposPush : ∀ᵐ p ∂columnMeasure S n, v p ≠ 0 → ∀ i, 0 ≤ F (push (p.2.2 i).1) := by
    have hpull := hpush.quasiMeasurePreserving.ae (columnPull_ae h v)
    filter_upwards [hpull, hpush.quasiMeasurePreserving.ae (hpos hwhole)] with p hp hwp
    intro hne i
    have hpv : w (columnPush S c (φ t) p) = v p :=
      Eq.trans hp (congrArg (fun q => v q) (hinv p))
    exact hwp (fun hz => hne (hpv.symm.trans hz)) i
  obtain ⟨hvInt, hvEq⟩ := centre_potential_column_split E g hg c B v hv
    (trial_pair_integrable E c ha hv)
  obtain ⟨hwInt, hwEq⟩ := centre_potential_column_split E g hg c B w hw
    (trial_pair_integrable E c ha hw)
  obtain ⟨hpushInt, hpushEq⟩ := integral_columnPull h hpush hinv v
    (u := fun p => ∑ i, F (p.2.2 i).1) hwInt
  change Integrable (fun p => (∑ i, F (push (p.2.2 i).1)) * ‖v p‖ ^ 2)
    (columnMeasure S n) at hpushInt
  obtain ⟨hi₀, he₀⟩ := shifted_column_density_integral hρ hF (hpos hvhole) hvInt
  obtain ⟨hi₁, he₁⟩ := shifted_column_density_integral (F := fun θ => F (push θ))
    hρ (hF.comp hcf.1.measurable) hposPush hpushInt
  have he : (∫ θ, (U (push θ) - U θ) * ρ θ ∂cellMeasure S) =
      (∫ θ, F (push θ) * ρ θ ∂cellMeasure S) -
      (∫ θ, F θ * ρ θ ∂cellMeasure S) := by
    rw [← integral_sub hi₁ hi₀]
    exact integral_congr_ae (ae_of_all _ fun θ => by dsimp [F]; ring)
  have hn : ‖w‖ = ‖v‖ := (columnPull S c (φ (-t)) h).norm_map v
  have hLow := hLower w hw hwhole
  have hterm : (∫ p : ColumnIndex n, ((n : ℝ) * B) * ‖w p‖ ^ 2 ∂columnMeasure S n) =
      ∫ p : ColumnIndex n, ((n : ℝ) * B) * ‖v p‖ ^ 2 ∂columnMeasure S n := by
    have hnorm (u : ColumnSpace S n) : (∫ p, ‖u p‖ ^ 2 ∂columnMeasure S n) = ‖u‖ ^ 2 := by
      have hh := norm_sq_toLp (Lp.memLp u)
      rw [Lp.toLp_coeFn] at hh
      exact hh.symm
    rw [integral_const_mul, integral_const_mul, hnorm w, hnorm v, hn]
  rw [centre_integral_eq_cell E g c hfit (φ t)
    (fun x hx => hL.isFlow.apply_of_eq_zero hL.isField (hL.support x hx.le) t)
    (hL.isFlow.contDiff_one hL.isField t).continuous.measurable ρ hρm]
  change (∫ θ, (U (push θ) - U θ) * ρ θ ∂cellMeasure S) ≤ _
  have hforward := he₁.trans (hpushEq.trans hwEq)
  have hstart := he₀.trans hvEq
  refine (he.trans (congrArg₂ (fun x y : ℝ => x - y) hforward hstart)).le.trans ?_
  rw [hterm]
  simp only [holeForm, hn, hUnit, one_pow, mul_one] at hLow hUpper
  linarith only [hLow, hUpper, hKP]

end ThermalCrystals.Ground.AveragedRotation
