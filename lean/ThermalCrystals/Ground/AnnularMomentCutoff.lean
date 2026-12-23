module

public import ThermalCrystals.Ground.NearbyPairs
public import ThermalCrystals.Ground.OneHoleForm
public import ThermalCrystals.L2Norm

/-!
# The annular moments and the cutoff near the nucleus

The part of an annular moment that the cutoff removes comes from the configurations in which
another electron lies in the ball of radius `2δ` about the nucleus. The second moment of the
number of electrons is bounded and the density is bounded, so its squared norm is at most
`C δ^{3/2}` (`annularMoment_cutoff_loss`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ComplexConjugate

namespace ThermalCrystals.Ground

open Interacting

section MaskLoss

variable {S : Lattice} {n : ℕ}

/-- The part of a vector that the cutoff removes is carried by the configurations with an electron
in the ball `ball cc (2 δ')`. -/
theorem oneHoleMask_loss_le (cc : Cell) (δ' : ℝ) (w : ColumnSpace S n) :
    ‖w - oneHoleMask S n cc δ' w‖ₑ ^ 2 ≤
      ∫⁻ p, holeInd (ball cc (2 * δ')) p.2.2 * ‖w p‖ₑ ^ 2 ∂columnMeasure S n := by
  rw [← lintegral_eNorm_sq_lp]
  refine lintegral_mono_ae ?_
  filter_upwards [Lp.coeFn_sub w (oneHoleMask S n cc δ' w), oneHoleMask_coe S n cc δ' w]
    with p h1 h2
  have h3 : (w - oneHoleMask S n cc δ' w) p = w p - oneHoleComplexSymbol cc δ' n p * w p := by
    rw [h1, Pi.sub_apply, h2]
  rw [h3]
  by_cases hp : p ∈ oneHoleSupport cc δ' n
  · have : oneHoleComplexSymbol cc δ' n p = 1 := by
      simp [oneHoleComplexSymbol, oneHoleSymbol, hp]
    rw [this]; simp
  · have hsym : oneHoleComplexSymbol cc δ' n p = 0 := by
      simp [oneHoleComplexSymbol, oneHoleSymbol, hp]
    have hmem : p.2.2 ∈ {q : Fin n → Cell × Fin 2 | ∃ i, (q i).1 ∈ ball cc (2 * δ')} := by
      simp only [oneHoleSupport, Set.mem_ofPred_eq, not_forall, not_le] at hp
      obtain ⟨i, hi⟩ := hp
      exact ⟨i, by rw [mem_ball, dist_comm]; exact hi⟩
    have h1' : holeInd (ball cc (2 * δ')) p.2.2 = 1 := by
      unfold holeInd
      rw [indicator_of_mem hmem]; rfl
    rw [hsym, h1']
    simp

end MaskLoss

theorem lintegral_comp_smul_phys {f : Phys → ℝ≥0∞} (hf : Measurable f) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x : Phys, f (s • x) = ENNReal.ofReal ((s ^ 3)⁻¹) * ∫⁻ y, f y := by
  have h := Measure.map_addHaar_smul (volume : Measure Phys) hs.ne'
  rw [← lintegral_map hf (measurable_const_smul s), h, lintegral_smul_measure, smul_eq_mul]
  simp [abs_of_pos hs]

section Tile

variable {Λ : Lattice} {l : ℕ} {hl : 1 ≤ l} {c : Phys}

/-- **Integrals over small balls and over the cell.** If a function on `ℝ³` is dominated by a
function `H` on the supercell, then its integral over the unit ball in the variable `x`, at the
points `c + s x`, is at most `s⁻³` times a constant times the integral of `H` over the ball of
radius one about `c`. -/
theorem scaled_unitBall_lintegral_le {T : ℝ}
    (hT : ∀ {F : Cell → ℝ≥0∞}, Measurable F →
      ∫⁻ y in ball (c : Phys) 2, F (greenProjection (Λ.supercell l hl) y) ≤
        ENNReal.ofReal T * ∫⁻ z, F z ∂cellMeasure (Λ.supercell l hl))
    {H : Cell → ℝ≥0∞} (hH : Measurable H) {Q : Phys → ℝ≥0∞} (hQ : Measurable Q)
    (hQH : ∀ᵐ y : Phys, Q y ≤ H (greenProjection (Λ.supercell l hl) y))
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∫⁻ x : Phys, (closedBall (0 : Phys) 1).indicator (fun x => Q (c + s • x)) x ≤
      ENNReal.ofReal ((s ^ 3)⁻¹) * (ENNReal.ofReal T *
        ∫⁻ z, (torusBall (Λ.supercell l hl) c 1).indicator 1 z * H z
          ∂cellMeasure (Λ.supercell l hl)) := by
  set S := Λ.supercell l hl
  set V := torusBall S c 1
  have hV : MeasurableSet V := measurableSet_radialCoreBall S c 1
  let F : Cell → ℝ≥0∞ := fun z => V.indicator 1 z * H z
  have hF : Measurable F := (measurable_const.indicator hV).mul hH
  -- the scaled function
  let D : Phys → ℝ≥0∞ := (closedBall (0 : Phys) s).indicator (fun y => Q (c + y))
  have hD : Measurable D :=
    (hQ.comp (measurable_const.add measurable_id)).indicator measurableSet_closedBall
  have hscale : ∀ x : Phys, (closedBall (0 : Phys) 1).indicator (fun x => Q (c + s • x)) x =
      D (s • x) := by
    intro x
    have hiff : x ∈ closedBall (0 : Phys) 1 ↔ s • x ∈ closedBall (0 : Phys) s := by
      simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      constructor
      · intro h; exact mul_le_mul_of_nonneg_left h hs.le |>.trans_eq (mul_one s)
      · intro h; nlinarith
    by_cases hx : x ∈ closedBall (0 : Phys) 1
    · rw [indicator_of_mem hx, show D (s • x) = _ from indicator_of_mem (hiff.1 hx) _]
    · rw [indicator_of_notMem hx, show D (s • x) = _ from
        indicator_of_notMem (fun h => hx (hiff.2 h)) _]
  simp_rw [hscale]
  rw [lintegral_comp_smul_phys hD hs]
  gcongr
  -- translate by `c`
  have htr : ∫⁻ y, D y = ∫⁻ y in closedBall c s, Q y := by
    rw [← lintegral_indicator measurableSet_closedBall]
    rw [← lintegral_add_left_eq_self (μ := (volume : Measure Phys))
      ((closedBall c s).indicator Q) c]
    refine lintegral_congr fun y => ?_
    have hiff : y ∈ closedBall (0 : Phys) s ↔ c + y ∈ closedBall c s := by
      simp [mem_closedBall, dist_eq_norm]
    by_cases hy : y ∈ closedBall (0 : Phys) s
    · rw [show D y = Q (c + y) from indicator_of_mem hy _, indicator_of_mem (hiff.1 hy)]
    · rw [show D y = 0 from indicator_of_notMem hy _, indicator_of_notMem (fun h => hy (hiff.2 h))]
  rw [htr]
  calc ∫⁻ y in closedBall c s, Q y
      ≤ ∫⁻ y in closedBall c s, F (greenProjection S y) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hQH, ae_restrict_mem measurableSet_closedBall]
          with y hy hym
        refine hy.trans (le_of_eq ?_)
        have hmem : greenProjection S y ∈ V :=
          ⟨y, closedBall_subset_closedBall hs1 hym, rfl⟩
        simp only [F, indicator_of_mem hmem, Pi.one_apply, one_mul]
    _ ≤ ∫⁻ y in ball c 2, F (greenProjection S y) :=
        lintegral_mono_set (fun y hy => by
          rw [mem_closedBall] at hy
          rw [mem_ball]; linarith)
    _ ≤ _ := hT hF

end Tile

section Moment

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The part of `‖F(z)‖²` from the configurations with another electron in `W`. -/
def GroundCell.holeMass (E : GroundCell M l hl) (W : Set Cell) (z : Cell) : ℝ≥0∞ :=
  ∫⁻ p, holeInd W p.2.2 * ‖E.columnFun z p‖ₑ ^ 2
    ∂columnMeasure (Λ.supercell l hl) (spectators M l)

theorem GroundCell.measurable_holeMass (E : GroundCell M l hl) {W : Set Cell}
    (hW : MeasurableSet W) : Measurable (E.holeMass W) := by
  have h : Measurable fun q : Cell × ColumnIndex (spectators M l) =>
      holeInd W q.2.2.2 * ‖E.columnFun q.1 q.2‖ₑ ^ 2 :=
    ((measurable_holeInd hW _).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).mul
      (E.columnFun_stronglyMeasurable.measurable.eNorm.pow_const 2)
  exact h.lintegral_prod_right'

/-- For almost every `z` the cutoff removes from `F(z)` at most the part with another electron in
the ball of radius `2 δ'`. -/
theorem GroundCell.ae_maskLoss_le_holeMass (E : GroundCell M l hl) (cc : Cell) (δ' : ℝ) :
    ∀ᵐ z ∂cellMeasure (Λ.supercell l hl),
      ‖E.column z - oneHoleMask (Λ.supercell l hl) (spectators M l) cc δ' (E.column z)‖ₑ ^ 2 ≤
        E.holeMass (ball cc (2 * δ')) z := by
  filter_upwards [E.ae_column_eq_columnFun] with z hz
  refine (oneHoleMask_loss_le cc δ' (E.column z)).trans (le_of_eq ?_)
  unfold GroundCell.holeMass
  exact lintegral_congr_ae (hz.mono fun p hp => by
    show _ * ‖(E.column z : _) p‖ₑ ^ 2 = _ * ‖E.columnFun z p‖ₑ ^ 2
    rw [hp])

end Moment

section MomentBound

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The part of an annular moment that the cutoff removes, in terms of the electrons near `c` that
have another electron in the ball of radius `2 δ'`. -/
theorem GroundCell.annularMoment_loss_le (E : GroundCell M l hl) (c : Phys) (k : ℕ)
    {η : ℝ → ℝ} {r₁ r₂ : ℝ} (hη : OneHoleAnnularProfile η r₁ r₂) (a : Fin (2 * k + 1))
    {Cψ : ℝ} (hCψ : ∀ x, ‖oneHoleAnnularTest k η a x‖ ≤ Cψ) {T : ℝ}
    (hT : ∀ {F : Cell → ℝ≥0∞}, Measurable F →
      ∫⁻ y in ball (c : Phys) 2, F (greenProjection (Λ.supercell l hl) y) ≤
        ENNReal.ofReal T * ∫⁻ z, F z ∂cellMeasure (Λ.supercell l hl))
    (cc : Cell) (δ' : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ‖oneHoleAnnularMoment E c k η a s -
        oneHoleMask (Λ.supercell l hl) (spectators M l) cc δ' (oneHoleAnnularMoment E c k η a s)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((s ^ k)⁻¹) ^ 2 * (ENNReal.ofReal Cψ ^ 2 * volume (closedBall (0 : Phys) 1)) *
        (ENNReal.ofReal ((s ^ 3)⁻¹) * (ENNReal.ofReal T *
          ∫⁻ z, (torusBall (Λ.supercell l hl) c 1).indicator 1 z *
            E.holeMass (ball cc (2 * δ')) z ∂cellMeasure (Λ.supercell l hl))) := by
  obtain ⟨Tm, hTm⟩ : ∃ Tm : ColumnSpace (Λ.supercell l hl) (spectators M l) →L[ℂ]
      ColumnSpace (Λ.supercell l hl) (spectators M l),
      Tm = ContinuousLinearMap.id ℂ _ - oneHoleMask (Λ.supercell l hl) (spectators M l) cc δ' :=
    ⟨_, rfl⟩
  have hint := integrable_oneHoleAnnularIntegrand E c k hη a s
  have h1 : oneHoleAnnularMoment E c k η a s -
      oneHoleMask (Λ.supercell l hl) (spectators M l) cc δ' (oneHoleAnnularMoment E c k η a s) =
      (((s ^ k)⁻¹ : ℝ) : ℂ) • ∫ x : Phys, oneHoleAnnularTest k η a x •
        Tm (E.chartColumn c (s • x)) := by
    have : oneHoleAnnularMoment E c k η a s -
      oneHoleMask (Λ.supercell l hl) (spectators M l) cc δ' (oneHoleAnnularMoment E c k η a s) =
        Tm (oneHoleAnnularMoment E c k η a s) := by simp [hTm]
    rw [this]
    unfold oneHoleAnnularMoment
    rw [map_smul]
    congr 1
    rw [← ContinuousLinearMap.integral_comp_comm Tm hint]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [map_smul]
  have hTmcol : ∀ v, Tm v = v - oneHoleMask (Λ.supercell l hl) (spectators M l) cc δ' v := by
    intro v; simp [hTm]
  borelize ↥(ColumnSpace (Λ.supercell l hl) (spectators M l))
  have hmeasπ : Measurable (greenProjection (Λ.supercell l hl)) := measurable_liftId _
  obtain ⟨Q, hQdef⟩ : ∃ Q : Phys → ℝ≥0∞, Q = fun y =>
      ‖Tm (E.column (greenProjection (Λ.supercell l hl) y))‖ₑ ^ 2 := ⟨_, rfl⟩
  have hQ : Measurable Q := by
    rw [hQdef]
    exact (Tm.continuous.measurable.comp (E.column_stronglyMeasurable.measurable.comp
      hmeasπ)).eNorm.pow_const 2
  have hH : Measurable (E.holeMass (ball cc (2 * δ'))) :=
    E.measurable_holeMass measurableSet_ball
  have hQH : ∀ᵐ y : Phys, Q y ≤ E.holeMass (ball cc (2 * δ'))
      (greenProjection (Λ.supercell l hl) y) := by
    have := ae_greenProjection_of_ae_cellMeasure (Λ.supercell l hl)
      (E.ae_maskLoss_le_holeMass cc δ')
    filter_upwards [this] with y hy
    rw [hQdef]
    simpa [hTmcol] using hy
  have hscaled := scaled_unitBall_lintegral_le (c := c) hT hH hQ hQH hs hs1
  -- the integrand bound
  obtain ⟨g, hgdef⟩ : ∃ g : Phys → ℝ≥0∞, g = fun x => ‖Tm (E.chartColumn c (s • x))‖ₑ := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hgdef]
    exact (Tm.continuous.measurable.comp (E.column_stronglyMeasurable.measurable.comp
      (hmeasπ.comp ((measurable_const_add c).comp (measurable_const_smul s))))).eNorm
  have hg2 : ∀ x, ((closedBall (0 : Phys) 1).indicator 1 x * g x) ^ 2 =
      (closedBall (0 : Phys) 1).indicator (fun x => Q (c + s • x)) x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : Phys) 1
    · simp [indicator_of_mem hx, hgdef, hQdef, GroundCell.chartColumn]
      rfl
    · simp [indicator_of_notMem hx]
  have hpoint : ∀ x : Phys, ‖oneHoleAnnularTest k η a x • Tm (E.chartColumn c (s • x))‖ₑ ≤
      ENNReal.ofReal Cψ * ((closedBall (0 : Phys) 1).indicator 1 x * g x) := by
    intro x
    by_cases hx : x ∈ closedBall (0 : Phys) 1
    · rw [indicator_of_mem hx, eNorm_smul, hgdef]
      simp only [Pi.one_apply, one_mul]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hCψ x)
    · have hgt : r₂ < ‖x‖ := by
        have h1 : 1 < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
        exact lt_of_le_of_lt hη.outer_le_one h1
      have : oneHoleAnnularTest k η a x = 0 := by
        simp [oneHoleAnnularTest, hη.eq_zero_of_gt hgt]
      simp [this]
  have hind : ∀ x : Phys, (closedBall (0 : Phys) 1).indicator (1 : Phys → ℝ≥0∞) x *
      ((closedBall (0 : Phys) 1).indicator 1 x * g x) =
      (closedBall (0 : Phys) 1).indicator 1 x * g x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : Phys) 1 <;> simp [hx]
  have hind2 : ∀ x : Phys, ((closedBall (0 : Phys) 1).indicator (1 : Phys → ℝ≥0∞) x) ^ 2 =
      (closedBall (0 : Phys) 1).indicator 1 x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : Phys) 1 <;> simp [hx]
  have hfm : Measurable ((closedBall (0 : Phys) 1).indicator (1 : Phys → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_closedBall
  have hCS := lintegral_mul_sq_le (μ := (volume : Measure Phys)) (f := (closedBall (0 : Phys) 1).indicator 1)
    (g := fun x => (closedBall (0 : Phys) 1).indicator 1 x * g x) hfm.aemeasurable
    (hfm.mul hgm).aemeasurable
  simp_rw [hind, hind2, hg2] at hCS
  have hvol : ∫⁻ x : Phys, (closedBall (0 : Phys) 1).indicator (1 : Phys → ℝ≥0∞) x =
      volume (closedBall (0 : Phys) 1) := by
    rw [lintegral_indicator measurableSet_closedBall]; simp
  rw [hvol] at hCS
  have hI : ‖∫ x : Phys, oneHoleAnnularTest k η a x • Tm (E.chartColumn c (s • x))‖ₑ ≤
      ENNReal.ofReal Cψ * ∫⁻ x : Phys, (closedBall (0 : Phys) 1).indicator 1 x * g x := by
    refine (MeasureTheory.eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hpoint
  rw [h1, eNorm_smul]
  have hr : ‖(((s ^ k)⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ((s ^ k)⁻¹) := by
    rw [← ofReal_norm]; simp [abs_of_pos hs]
  rw [hr, mul_pow]
  calc ENNReal.ofReal ((s ^ k)⁻¹) ^ 2 * ‖∫ x : Phys, oneHoleAnnularTest k η a x •
        Tm (E.chartColumn c (s • x))‖ₑ ^ 2
      ≤ ENNReal.ofReal ((s ^ k)⁻¹) ^ 2 * (ENNReal.ofReal Cψ * ∫⁻ x : Phys,
          (closedBall (0 : Phys) 1).indicator 1 x * g x) ^ 2 := by gcongr
    _ = ENNReal.ofReal ((s ^ k)⁻¹) ^ 2 * (ENNReal.ofReal Cψ ^ 2 *
          (∫⁻ x : Phys, (closedBall (0 : Phys) 1).indicator 1 x * g x) ^ 2) := by
        rw [mul_pow]
    _ ≤ ENNReal.ofReal ((s ^ k)⁻¹) ^ 2 * (ENNReal.ofReal Cψ ^ 2 *
          (volume (closedBall (0 : Phys) 1) * ∫⁻ x : Phys,
            (closedBall (0 : Phys) 1).indicator (fun x => Q (c + s • x)) x)) := by
        gcongr
    _ ≤ _ := by
        rw [mul_assoc, mul_assoc]
        rw [← mul_assoc (ENNReal.ofReal Cψ ^ 2), ← mul_assoc (ENNReal.ofReal Cψ ^ 2)]
        gcongr

end MomentBound

section PerMember

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- If the density is bounded and the number of electrons in the unit ball has a bounded second
moment, then the fourth power of the norm of the removed part is at most a constant times `δ'³`.
-/
theorem GroundCell.annularMoment_loss_sq_le (E : GroundCell M l hl) (c : Phys) (k : ℕ)
    {η : ℝ → ℝ} {r₁ r₂ : ℝ} (hη : OneHoleAnnularProfile η r₁ r₂) (a : Fin (2 * k + 1))
    {Cψ : ℝ} (hCψ : ∀ x, ‖oneHoleAnnularTest k η a x‖ ≤ Cψ) {T : ℝ}
    (hT : ∀ {F : Cell → ℝ≥0∞}, Measurable F →
      ∫⁻ y in ball (c : Phys) 2, F (greenProjection (Λ.supercell l hl) y) ≤
        ENNReal.ofReal T * ∫⁻ z, F z ∂cellMeasure (Λ.supercell l hl))
    {u : Cell → ℝ} (hu : E.IsDensity u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    {Cc : ℝ} (hCc : ∫⁻ x, ENNReal.ofReal
        ((1 + electronCount (torusBall (Λ.supercell l hl) c 1) x) ^ 2) ∂E.configurationLaw ≤
        ENNReal.ofReal Cc)
    (cc : Cell) {δ' : ℝ} (hδ' : 0 < δ') {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (‖oneHoleAnnularMoment E c k η a s -
        oneHoleMask (Λ.supercell l hl) (spectators M l) cc δ' (oneHoleAnnularMoment E c k η a s)‖ₑ ^ 2) ^ 2 ≤
      (ENNReal.ofReal ((s ^ k)⁻¹) ^ 2 * (ENNReal.ofReal Cψ ^ 2 * volume (closedBall (0 : Phys) 1)) *
        (ENNReal.ofReal ((s ^ 3)⁻¹) * ENNReal.ofReal T)) ^ 2 *
      (ENNReal.ofReal Cc *
        ENNReal.ofReal (B * ((l : ℝ) ^ 3 * Λ.vol) * (2 * (2 * δ')) ^ 3)) := by
  have hmom := E.annularMoment_loss_le c k hη a hCψ hT cc δ' hs hs1
  set V := torusBall (Λ.supercell l hl) c 1 with hV
  have hVm : MeasurableSet V := measurableSet_radialCoreBall _ c 1
  set W := ball cc (2 * δ') with hW
  have hWm : MeasurableSet W := measurableSet_ball
  set P : ℝ≥0∞ := ENNReal.ofReal ((s ^ k)⁻¹) ^ 2 * (ENNReal.ofReal Cψ ^ 2 *
    volume (closedBall (0 : Phys) 1)) * (ENNReal.ofReal ((s ^ 3)⁻¹) * ENNReal.ofReal T) with hP
  set I : ℝ≥0∞ := ∫⁻ z, V.indicator 1 z * E.holeMass W z ∂cellMeasure (Λ.supercell l hl) with hI
  have h1 : ‖oneHoleAnnularMoment E c k η a s -
        oneHoleMask (Λ.supercell l hl) (spectators M l) cc δ' (oneHoleAnnularMoment E c k η a s)‖ₑ ^ 2 ≤
      P * I := by
    refine hmom.trans (le_of_eq ?_)
    rw [hP]; ring
  have hI2 : I ^ 2 ≤ ENNReal.ofReal Cc *
      ENNReal.ofReal (B * ((l : ℝ) ^ 3 * Λ.vol) * (2 * (2 * δ')) ^ 3) := by
    have hIeq : I = ∫⁻ z, ∫⁻ p, (V.indicator (1 : Cell → ℝ≥0∞) z * holeInd W p.2.2) *
        ‖E.columnFun z p‖ₑ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)
        ∂cellMeasure (Λ.supercell l hl) := by
      rw [hI]
      refine lintegral_congr fun z => ?_
      unfold GroundCell.holeMass
      rw [← lintegral_const_mul' _ _ (by by_cases hz : z ∈ V <;> simp [hz])]
      simp_rw [mul_assoc]
    rw [hIeq]
    refine (E.holeMass_sq_le hVm hWm).trans ?_
    gcongr
    · refine (lintegral_mono fun x => ?_).trans hCc
      rw [configCountE_eq_ofReal, ← ENNReal.ofReal_pow (electronCount_nonneg _ _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (electronCount_nonneg _ _) (by linarith) 2)
    · exact E.lintegral_configCountE_ball_le hu hB cc (by linarith)
  calc (‖_‖ₑ ^ 2) ^ 2 ≤ (P * I) ^ 2 := by gcongr
    _ = P ^ 2 * I ^ 2 := by rw [mul_pow]
    _ ≤ _ := by gcongr

end PerMember

section Final

variable {Λ : Lattice}

theorem sq_le_sqrt_mul_rpow {X K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (h : X ^ 2 ≤ K * δ ^ 3) : X ≤ Real.sqrt K * δ ^ (3 / 2 : ℝ) := by
  have h2 : δ ^ (3 / 2 : ℝ) = Real.sqrt (δ ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  rw [h2, ← Real.sqrt_mul hK]
  exact Real.le_sqrt_of_sq_le h

/-- **The part of an annular moment that the cutoff removes.** For a fixed radius `s ≤ 1` its
squared norm is at most `C δ^{3/2}` for all large `j`, with one `C` for all indices `a` and all
widths `δ`. -/
theorem annularMoment_cutoff_loss {M : NeutralMotif Λ}
    (G : GroundSequence M) (c : Phys) (m : ℕ) {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : OneHoleAnnularProfile η r₁ r₂) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ (a : Fin (2 * m + 1)) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop,
      ‖G.annularMoment c m η j a s -
          oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
            (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ))
            (G.annularMoment c m η j a s)‖ ^ 2 ≤ C * δ ^ (3 / 2 : ℝ) := by
  -- the test bound
  have hψ : ∀ a : Fin (2 * m + 1), ∃ C : ℝ, ∀ x, ‖oneHoleAnnularTest m η a x‖ ≤ C := fun a =>
    (hη.continuous_annularTest m a).bounded_above_of_compact_support
      (hη.hasCompactSupport_annularTest m a)
  choose f hf using hψ
  set Cψ : ℝ := ∑ a, |f a| with hCψdef
  have hCψ0 : 0 ≤ Cψ := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hCψ : ∀ a x, ‖oneHoleAnnularTest m η a x‖ ≤ Cψ := fun a x =>
    (hf a x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |f a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)))
  obtain ⟨T, hT0, hT⟩ := setLIntegral_chart_ball_le Λ 2
  obtain ⟨Cc, hCc0, hCc⟩ := ground_count_moment M 1 2
  obtain ⟨B, hB0, _, L₀, bounds⟩ := ground_density_bounds M
  have hBev : ∀ᶠ j in atTop, ∀ x, |G.density j x| ≤ B :=
    (G.size_tendsto.eventually_ge_atTop L₀).mono fun j hj => (bounds _ _ hj _ _ (G.isDensity j)).1
  set Pr : ℝ := ((s ^ m)⁻¹) ^ 2 * (Cψ ^ 2 * (volume (closedBall (0 : Phys) 1)).toReal) *
    ((s ^ 3)⁻¹ * T) with hPr
  have hPr0 : 0 ≤ Pr := by
    have := (measure_closedBall_lt_top (μ := (volume : Measure Phys)) (x := (0 : Phys))
      (r := 1)).ne
    positivity
  set K0 : ℝ := Pr ^ 2 * Cc * (B * Λ.vol * 64) with hK0
  have hvol : 0 < Λ.vol := vol_pos Λ
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨Real.sqrt K0, Real.sqrt_nonneg _, fun a δ hδ => ?_⟩
  filter_upwards [hBev] with j hj
  have hlpos : (0 : ℝ) < (G.size j : ℝ) := by exact_mod_cast G.size_pos j
  have hδ' : 0 < δ / (G.size j : ℝ) := div_pos hδ hlpos
  have key := (G.ensemble j).annularMoment_loss_sq_le c m hη a (hCψ a)
    (hT (G.size j) (G.size_pos j) c) (G.isDensity j) hj (hCc (G.ensemble j) c) (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) hδ' hs hs1
  set Δ := ‖G.annularMoment c m η j a s -
        oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ))
          (G.annularMoment c m η j a s)‖ with hΔ
  have hvolfin : volume (closedBall (0 : Phys) 1) ≠ ⊤ :=
    (measure_closedBall_lt_top (μ := (volume : Measure Phys)) (x := (0 : Phys)) (r := 1)).ne
  have hPe : ENNReal.ofReal ((s ^ m)⁻¹) ^ 2 * (ENNReal.ofReal Cψ ^ 2 *
      volume (closedBall (0 : Phys) 1)) * (ENNReal.ofReal ((s ^ 3)⁻¹) * ENNReal.ofReal T) =
      ENNReal.ofReal Pr := by
    have e1 : ENNReal.ofReal (((s ^ m)⁻¹) ^ 2) = ENNReal.ofReal ((s ^ m)⁻¹) ^ 2 :=
      ENNReal.ofReal_pow (by positivity) 2
    have e2 : ENNReal.ofReal (Cψ ^ 2) = ENNReal.ofReal Cψ ^ 2 := ENNReal.ofReal_pow hCψ0 2
    have e3 : ENNReal.ofReal (volume (closedBall (0 : Phys) 1)).toReal =
        volume (closedBall (0 : Phys) 1) := ENNReal.ofReal_toReal hvolfin
    have hvt : 0 ≤ (volume (closedBall (0 : Phys) 1)).toReal := ENNReal.toReal_nonneg
    rw [hPr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), e1, e2, e3]
  have hrhs : (ENNReal.ofReal Pr) ^ 2 * (ENNReal.ofReal Cc *
      ENNReal.ofReal (B * (((G.size j : ℕ) : ℝ) ^ 3 * Λ.vol) *
        (2 * (2 * (δ / (G.size j : ℝ)))) ^ 3)) = ENNReal.ofReal (K0 * δ ^ 3) := by
    rw [← ENNReal.ofReal_pow hPr0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hK0]
    field_simp
    ring
  rw [hPe] at key
  rw [hrhs] at key
  have hlhs : (‖G.annularMoment c m η j a s -
        oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ))
          (G.annularMoment c m η j a s)‖ₑ ^ 2) ^ 2 =
      ENNReal.ofReal ((Δ ^ 2) ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have key2 : (Δ ^ 2) ^ 2 ≤ K0 * δ ^ 3 := by
    have := key
    change (‖G.annularMoment c m η j a s -
        oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ))
          (G.annularMoment c m η j a s)‖ₑ ^ 2) ^ 2 ≤ _ at this
    rw [hlhs] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  exact sq_le_sqrt_mul_rpow hK00 hδ (by simpa using key2)

end Final

end ThermalCrystals.Ground
