import ThermalCrystals.Ground.OneHoleJetRowMean
import ThermalCrystals.Ground.TwoHoleKernelDerivatives
import ThermalCrystals.Ground.TwoHoleFormPairDerivatives

/-! # Uniform position jets of the one-hole regular form (row step R2)

After adding the exactly known quadratic background `(2π/(3|S|)) ‖v‖² ‖x‖²` and a uniform
shift, the one-hole regular form is a nonnegative function of the displacement that equals
its own radial means (`OneHoleJetRowMean`). Radial reproduction then bounds every position
derivative by the value at the centre, with constants independent of the supercell, the
ground state and the form vector. Polarization passes the bounds to the sesquilinear form.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology ComplexConjugate
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private corrected_mean from ThermalCrystals.Ground.TwoHolePositiveChart
open private greenProjection_add greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative
open private product_bound phase polarCoefficient polarMap polarNorm polarized_derivative_bound from
  ThermalCrystals.Ground.TwoHoleFormPairDerivatives
open private oneHoleKineticPair_conj oneHoleKineticPair_add_right oneHoleKineticPair_smul_right
  integrable_oneHole_potential_pair from ThermalCrystals.Ground.OneHoleExteriorForm

/-- A constant reproduces itself under every radial law. -/
private theorem const_reproduction {a b : ℝ} (hb : 0 ≤ b) :
    PositiveRadialReproduction a (fun _ => b) := by
  refine ⟨fun _ _ => hb, ?_⟩
  intro z r ρ hρ _
  let : IsProbabilityMeasure (twoHoleRadialLaw ρ) := twoHoleRadialLaw_probability hρ
  exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩

/-- Bounds for a function of two variables that depends only on the first pass to the
function of one variable. -/
private theorem derivative_bound_first {F : Phys × Phys → ℝ} {r : ℝ} (d : ℕ)
    (hF : ∀ z : Phys × Phys, ‖z‖ < r → ContDiffAt ℝ ∞ F z) {x : Phys} (hx : ‖x‖ < r) :
    ContDiffAt ℝ ∞ (fun y => F (y,0)) x ∧
      ‖iteratedFDeriv ℝ d (fun y => F (y,0)) x‖ ≤ ‖iteratedFDeriv ℝ d F (x,0)‖ := by
  let L := ContinuousLinearMap.inl ℝ Phys Phys
  let U := ball (0 : Phys × Phys) r
  have hxU : L x ∈ U := by
    change ((x,0) : Phys × Phys) ∈ ball 0 r
    simpa [mem_ball_zero_iff, Prod.norm_def] using hx
  have hpre : IsOpen (L ⁻¹' U) := isOpen_ball.preimage L.continuous
  have hon : ContDiffOn ℝ ∞ F U := fun z hz => (hF z (mem_ball_zero_iff.mp hz)).contDiffWithinAt
  have comp : (fun y => F (y,0)) = F ∘ L := rfl
  refine ⟨comp ▸ (hF (L x) (mem_ball_zero_iff.mp hxU)).comp x L.contDiff.contDiffAt, ?_⟩
  rw [comp, ← iteratedFDerivWithin_of_isOpen d hpre hxU,
    L.iteratedFDerivWithin_comp_right hon isOpen_ball.uniqueDiffOn hpre.uniqueDiffOn hxU (by simp),
    iteratedFDerivWithin_of_isOpen d isOpen_ball hxU]
  refine ((iteratedFDeriv ℝ d F (L x)).norm_compContinuousLinearMap_le _).trans ?_
  have hp : (∏ _i : Fin d, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Phys Phys)
  calc _ ≤ ‖iteratedFDeriv ℝ d F (L x)‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
       _ = _ := mul_one _

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n_spec" => spectators M l

/-! ## Sesquilinearity of the shifted pair at every displacement -/

private theorem measurable_regularPotential (g : GreenLocalRepresentative S E.cell.green)
    (c : Cell) (Z : ℝ) (x : Phys) :
    Measurable (fun p : ColumnIndex n_spec => E.oneHoleRegularPotential g c Z x p.2.2) := by
  have hG := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have hConfig : Measurable (fun p : ColumnIndex n_spec =>
      tagJoin (particles_succ M hl) ((c + greenProjection S x, 0), p.2.2)) :=
    (tagJoin (particles_succ M hl)).measurable.comp
      (measurable_const.prodMk (measurable_snd.comp measurable_snd))
  exact (((coulomb_measurable_of M l hl hG).comp hConfig).add_const _).sub_const _

theorem oneHoleShiftedFormPair_conj (g : GreenLocalRepresentative S E.cell.green) (c : Cell)
    (C : ℝ) (x : Phys) (u v : ColumnSpace S n_spec) :
    conj (E.oneHoleShiftedFormPair g c C x v u) = E.oneHoleShiftedFormPair g c C x u v := by
  simp only [oneHoleShiftedFormPair, oneHoleRegularFormPair, map_add, oneHoleKineticPair_conj,
    map_mul, Complex.conj_ofReal, inner_conj_symm, ← integral_conj]
  congr 2
  apply integral_congr_ae
  filter_upwards with p
  simp only [Complex.conj_conj]
  ring

theorem oneHoleShiftedFormPair_smul_right (g : GreenLocalRepresentative S E.cell.green) (c : Cell)
    (C : ℝ) (x : Phys) (u v : ColumnSpace S n_spec) (a : ℂ) :
    E.oneHoleShiftedFormPair g c C x u (a • v) = a * E.oneHoleShiftedFormPair g c C x u v := by
  let V (p : ColumnIndex n_spec) := E.oneHoleRegularPotential g c (twoHoleSiteCharge M l hl c) x p.2.2
  have he : (fun p => (V p : ℂ) * (conj (u p) * (a • v) p)) =ᵐ[columnMeasure S n_spec]
      fun p => a * ((V p : ℂ) * (conj (u p) * v p)) := by
    filter_upwards [Lp.coeFn_smul a v] with p hp
    rw [hp, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [oneHoleShiftedFormPair, oneHoleRegularFormPair, oneHoleKineticPair_smul_right]
  change _ + (∫ p, (V p : ℂ) * (conj (u p) * (a • v) p) ∂columnMeasure S n_spec) + _ = _
  rw [integral_congr_ae he, integral_const_mul, inner_smul_right]
  ring

theorem oneHoleShiftedFormPair_add_right (g : GreenLocalRepresentative S E.cell.green) (c : Cell)
    (δ C : ℝ) (x : Phys) {u v w : ColumnSpace S n_spec} (hu : OneHoleFormDomain c δ u)
    (hv : OneHoleFormDomain c δ v) (hw : OneHoleFormDomain c δ w) :
    E.oneHoleShiftedFormPair g c C x u (v + w) =
      E.oneHoleShiftedFormPair g c C x u v + E.oneHoleShiftedFormPair g c C x u w := by
  let Z := twoHoleSiteCharge M l hl c
  let V (p : ColumnIndex n_spec) := E.oneHoleRegularPotential g c Z x p.2.2
  have hV : Measurable V := E.measurable_regularPotential g c Z x
  have he : (fun p => (V p : ℂ) * (conj (u p) * (v + w) p)) =ᵐ[columnMeasure S n_spec]
      fun p => (V p : ℂ) * (conj (u p) * v p) + (V p : ℂ) * (conj (u p) * w p) := by
    filter_upwards [Lp.coeFn_add v w] with p hp
    rw [hp, Pi.add_apply]
    ring
  have hInt (y : ColumnSpace S n_spec) (hy : OneHoleFormDomain c δ y) :
      Integrable (fun p => V p * ‖y p‖ ^ 2) (columnMeasure S n_spec) :=
    E.integrable_oneHoleRegularPotential g c δ Z x hy
  simp only [oneHoleShiftedFormPair, oneHoleRegularFormPair, oneHoleKineticPair_add_right hu hv hw]
  change _ + (∫ p, (V p : ℂ) * (conj (u p) * (v + w) p) ∂columnMeasure S n_spec) + _ =
    (_ + (∫ p, (V p : ℂ) * (conj (u p) * v p) ∂columnMeasure S n_spec) + _) +
    (_ + (∫ p, (V p : ℂ) * (conj (u p) * w p) ∂columnMeasure S n_spec) + _)
  rw [integral_congr_ae he,
    integral_add (integrable_oneHole_potential_pair V hV u v (hInt u hu) (hInt v hv))
      (integrable_oneHole_potential_pair V hV u w (hInt u hu) (hInt w hw)), inner_add_right]
  ring

/-- Expansion of the shifted pair on a complex line through two exterior vectors. -/
theorem oneHoleShiftedFormPair_expand (g : GreenLocalRepresentative S E.cell.green) (c : Cell)
    (δ C : ℝ) (x : Phys) {u v : ColumnSpace S n_spec} (hu : OneHoleFormDomain c δ u)
    (hv : OneHoleFormDomain c δ v) (φ : ℂ) :
    let P := E.oneHoleShiftedFormPair g c C x
    P (u + φ • v) (u + φ • v) = P u u + conj φ * P v u + φ * P u v + (conj φ * φ) * P v v := by
  intro P
  have hw := hu.add (hv.smul φ)
  have sym (a b : ColumnSpace S n_spec) : P a b = conj (P b a) :=
    (E.oneHoleShiftedFormPair_conj g c C x a b).symm
  have add (a b d : ColumnSpace S n_spec) (ha : OneHoleFormDomain c δ a)
      (hb : OneHoleFormDomain c δ b) (hd : OneHoleFormDomain c δ d) :
      P a (b + d) = P a b + P a d := E.oneHoleShiftedFormPair_add_right g c δ C x ha hb hd
  have smul (a b : ColumnSpace S n_spec) (z : ℂ) : P a (z • b) = z * P a b :=
    E.oneHoleShiftedFormPair_smul_right g c C x a b z
  rw [add _ _ _ hw hu (hv.smul φ), smul, sym (u + φ • v) u, sym (u + φ • v) v,
    add _ _ _ hu hu (hv.smul φ), add _ _ _ hv hu (hv.smul φ), smul, smul]
  have e1 : conj (P u u) = P u u := (sym u u).symm
  have e2 : conj (P u v) = P v u := (sym v u).symm
  have e3 : conj (P v u) = P u v := (sym u v).symm
  have e4 : conj (P v v) = P v v := (sym v v).symm
  simp only [map_add, map_mul, e1, e2, e3, e4]
  ring

/-- The diagonal of the shifted pair is the real shifted form. -/
theorem oneHoleShiftedFormPair_diag (g : GreenLocalRepresentative S E.cell.green) (c : Cell)
    (δ C : ℝ) (x : Phys) {v : ColumnSpace S n_spec} (hv : OneHoleFormDomain c δ v) :
    E.oneHoleShiftedFormPair g c C x v v =
      ((E.oneHoleRegularForm g c (twoHoleSiteCharge M l hl c) x v + C*‖v‖^2 : ℝ) : ℂ) := by
  have hr := E.re_oneHoleShiftedFormPair g c δ C x hv
  have hc := E.oneHoleShiftedFormPair_conj g c C x v v
  rw [← hr]
  exact ((Complex.conj_eq_iff_re).mp hc).symm

/-- Polarization of the shifted pair by four real shifted forms. -/
private theorem pair_polarization (g : GreenLocalRepresentative S E.cell.green) (c : Cell)
    (δ C : ℝ) (x : Phys) {u v : ColumnSpace S n_spec} (hu : OneHoleFormDomain c δ u)
    (hv : OneHoleFormDomain c δ v) :
    let Q (w : ColumnSpace S n_spec) := E.oneHoleRegularForm g c (twoHoleSiteCharge M l hl c) x w + C*‖w‖^2
    E.oneHoleShiftedFormPair g c C x u v = ∑ i : Fin 4, polarMap i (Q (u + phase i • v)) ∧
    (∑ i : Fin 4, Q (u + phase i • v)) = 4*(Q u + Q v) := by
  intro Q
  let P := E.oneHoleShiftedFormPair g c C x
  have diag (w : ColumnSpace S n_spec) (hw : OneHoleFormDomain c δ w) : (Q w : ℂ) = P w w :=
    (E.oneHoleShiftedFormPair_diag g c δ C x hw).symm
  have ex (φ : ℂ) := E.oneHoleShiftedFormPair_expand g c δ C x hu hv φ
  have dq (i : Fin 4) : (Q (u + phase i • v) : ℂ) =
      P u u + conj (phase i) * P v u + phase i * P u v + (conj (phase i) * phase i) * P v v := by
    rw [diag _ (hu.add (hv.smul _))]
    exact ex (phase i)
  constructor
  · simp only [polarMap, FunLike.coe_smul, Pi.smul_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, dq, Fin.sum_univ_four]
    simp only [show phase 0 = 1 from rfl, show phase 1 = -1 from rfl,
      show phase 2 = Complex.I from rfl, show phase 3 = -Complex.I from rfl,
      show polarCoefficient 0 = 1/4 from rfl, show polarCoefficient 1 = -1/4 from rfl,
      show polarCoefficient 2 = -Complex.I/4 from rfl, show polarCoefficient 3 = Complex.I/4 from rfl, map_one, map_neg, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · apply Complex.ofReal_injective
    push_cast
    simp only [dq, Fin.sum_univ_four, ← diag u hu, ← diag v hv]
    simp only [show phase 0 = 1 from rfl, show phase 1 = -1 from rfl,
      show phase 2 = Complex.I from rfl, show phase 3 = -Complex.I from rfl, map_one, map_neg, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-! ## Positive radial reproduction on a chart -/

/-- The one-hole regular form with its exactly known periodic quadratic background removed. -/
def oneHoleHarmonicForm (g : GreenLocalRepresentative S E.cell.green) (c : Cell) (C : ℝ)
    (x : Phys) (v : ColumnSpace S n_spec) : ℝ :=
  E.oneHoleRegularForm g c (twoHoleSiteCharge M l hl c) x v + C*‖v‖^2 +
    (2*Real.pi/(3*(S).vol))*‖v‖^2*‖x‖^2

private theorem harmonic_reproduction (g : GreenLocalRepresentative S E.cell.green) (c : Cell)
    (C a : ℝ) (v : ColumnSpace S n_spec)
    (hbase : ∀ x : Phys, ‖x‖ < a →
      Integrable (fun p : ColumnIndex n_spec => E.oneHoleRegularPotential g c
        (twoHoleSiteCharge M l hl c) x p.2.2 * ‖v p‖^2) (columnMeasure S n_spec) ∧
      ‖v‖^2 ≤ E.oneHoleRegularForm g c (twoHoleSiteCharge M l hl c) x v + C*‖v‖^2)
    (hi : a < greenInjectivityRadius S)
    (he : ∀ x : Phys, ‖x‖ < a → ∀ᵐ p ∂oneHoleColumnMeasure v, ∀ i,
      TorusDistGe S a ((p.2.2 i).1-(c+greenProjection S x)))
    (hn : ∀ x : Phys, ‖x‖ < a → ∀ j t, nucleusCell M l hl j t ≠ c →
      TorusDistGe S a ((c+greenProjection S x)-nucleusCell M l hl j t)) :
    PositiveRadialReproduction a (fun x => E.oneHoleHarmonicForm g c C x v) := by
  let Q (x : Phys) := E.oneHoleRegularForm g c (twoHoleSiteCharge M l hl c) x v
  let b := (2*Real.pi/(3*(S).vol))*‖v‖^2
  refine ⟨fun x hx => ?_, ?_⟩
  · have h := (hbase x hx).2
    have hb : 0 ≤ b := by dsimp only [b]; positivity [vol_pos S]
    change 0 ≤ Q x + C*‖v‖^2 + b*‖x‖^2
    nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖x‖, mul_nonneg hb (sq_nonneg ‖x‖)]
  · intro x r ρ hρ fit
    have hx : ‖x‖ < a := by linarith [hρ.radius_pos]
    have hr : r ≤ a := by linarith [norm_nonneg x]
    obtain ⟨it, et⟩ := E.oneHoleRegularForm_radial g hρ c x v (by linarith)
      ((he x hx).mono fun p h i z hz => hr.trans ((h i) z hz))
      (fun j t h z hz => hr.trans (hn x hx j t h z hz)) (hbase x hx).1
    exact corrected_mean hρ S x (C*‖v‖^2) (‖v‖^2) (Q x) it et

/-- On sufficiently large supercells one chart and one shift work for all physical ensembles,
Green representatives and one-hole exterior form vectors. -/
theorem exists_oneHole_positive_chart (M : NeutralMotif Λ) (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ B ≥ (0:ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let X := cellPoint (Λ.supercell l hl) c
    (∀ x : Phys, ‖x‖ ≤ a → |oneHoleNuclearPart M l hl g X x| ≤ B) ∧
    a < greenInjectivityRadius (Λ.supercell l hl) ∧
    ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l), OneHoleFormDomain X (δ/(l:ℝ)) v →
      (∀ x : Phys, ‖x‖ ≤ a →
        ‖v‖^2 ≤ E.oneHoleRegularForm g X (twoHoleSiteCharge M l hl X) x v + C*‖v‖^2) ∧
      PositiveRadialReproduction a (fun x => E.oneHoleHarmonicForm g X C x v) := by
  obtain ⟨a₀, ha₀, C, hC, B, hB, Lc, base⟩ := exists_oneHole_coercive_chart M c hδ
  obtain ⟨dc, hdc, sc⟩ := exists_crystalNucleus_clearance M c
  let K := ‖toCoordCLM Λ‖
  let a := min a₀ (min (δ/(2*(K+1))) (dc/4))
  have hk : 0 ≤ K := norm_nonneg _
  have ha : 0 < a := lt_min ha₀ (lt_min (by positivity) (by positivity))
  have aa : a ≤ a₀ := min_le_left ..
  have ak : a ≤ δ/(2*(K+1)) := (min_le_right ..).trans (min_le_left ..)
  have ac : a ≤ dc/4 := (min_le_right ..).trans (min_le_right ..)
  have fit : K*(a+a) < 2*δ := by
    have h := (le_div_iff₀ (show 0 < 2*(K+1) by positivity)).mp ak
    nlinarith
  obtain ⟨Li, inj⟩ := exists_supercell_injectivity_gt Λ a
  refine ⟨a, ha, C, hC, B, hB, max Lc Li, ?_⟩
  intro l hl large E g X
  have hc := base l hl ((le_max_left ..).trans large) E g
  have hi := inj l hl ((le_max_right ..).trans large)
  refine ⟨fun x hx => (hc x (hx.trans aa)).1, hi, fun v hv =>
    ⟨fun x hx => (hc x (hx.trans aa)).2 v hv, ?_⟩⟩
  apply E.harmonic_reproduction g X C a v
  · intro x hx
    exact ⟨E.integrable_oneHoleRegularPotential g X (δ/(l:ℝ)) _ x hv, (hc x (hx.le.trans aa)).2 v hv⟩
  · exact hi
  · intro x hx
    have ex : dist (c+x) c ≤ a := by simpa [dist_eq_norm] using hx.le
    filter_upwards [hv.ae_column_exterior] with p hp i
    have h := oneHoleSupport_excludes_packet hl ex fit hp i
    rw [greenProjection_add] at h
    exact h
  · intro x hx j t hne
    have h := twoHole_nuclear_clearance M l hl (c := c) (x := x) (r := a) sc (by linarith) j t hne
    rw [greenProjection_add] at h
    exact h

set_option maxHeartbeats 1200000 in
private theorem measurable_cut_harmonic (g : GreenLocalRepresentative S E.cell.green)
    (c : Cell) (C a : ℝ) (v : ColumnSpace S n_spec) (ha : a ≤ greenInjectivityRadius S) :
    Measurable ((ball (0 : Phys × Phys) a).indicator (fun z => E.oneHoleHarmonicForm g c C z.1 v)) := by
  let W := ball (0 : Phys × Phys) a
  let Z := twoHoleSiteCharge M l hl c
  let P (z : Phys) := if z=0 then twoHolePoleCorrection g 0 else ‖z‖⁻¹
  have hmP : Measurable P := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_norm.inv
  have eP {z : Phys} (hz : ‖z‖<a) : P z = twoHolePoleCorrection g z := by
    by_cases he : z=0
    · simp [P,he]
    · simpa only [P,he,↓reduceIte] using (twoHolePoleCorrection_offSite g (mem_ball_zero_iff.mpr (hz.trans_le ha)) he).symm
  let T := (Phys × Phys) × ColumnIndex n_spec
  let V (w : T) := coulomb M l hl g.value (tagJoin (particles_succ M hl)
    ((c+greenProjection S w.1.1, 0), w.2.2.2)) + Z*P w.1.1 - E.groundEnergy
  let πm := (greenProjection_openQuotient S).continuous.measurable
  have hX : Measurable (fun w : T => (c+greenProjection S w.1.1, (0:Fin 2))) :=
    ((πm.comp (measurable_fst.comp measurable_fst)).const_add c).prodMk measurable_const
  have hQ : Measurable (fun w : T => w.2.2.2) := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hmG := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have hA := (coulomb_measurable_of M l hl hmG).comp ((tagJoin (particles_succ M hl)).measurable.comp (hX.prodMk hQ))
  have hV : Measurable V := (hA.add ((hmP.comp (measurable_fst.comp measurable_fst)).const_mul Z)).sub_const _
  let F (z : Phys × Phys) := columnKinForm v + (∫ p, V (z,p) ∂oneHoleColumnMeasure v) + C*‖v‖^2 +
    (2*Real.pi/(3*(S).vol))*‖v‖^2*‖z.1‖^2
  have hF : Measurable F := ((hV.stronglyMeasurable.integral_prod_right.measurable.const_add _).add_const _).add
    ((measurable_fst.norm.pow_const 2).const_mul _)
  have eq (z : Phys × Phys) (hz : z ∈ W) : E.oneHoleHarmonicForm g c C z.1 v = F z := by
    have hx := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)
    simp only [F,integral_oneHoleColumnMeasure,V,eP hx,oneHoleHarmonicForm,oneHoleRegularForm,
      oneHoleRegularPotential,Z]
  exact (show W.indicator (fun z => E.oneHoleHarmonicForm g c C z.1 v) = W.indicator F
    from Set.indicator_congr fun z hz => eq z hz) ▸ hF.indicator measurableSet_ball

/-! ## Uniform position derivatives -/

/-- Every fixed position derivative of the shifted one-hole form is bounded by its value at
the chart centre. The estimates hold uniformly over all sufficiently large supercells, ground
states, Green representatives and exterior form vectors. -/
theorem exists_oneHole_positive_form_derivatives (M : NeutralMotif Λ) (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ B ≥ (0:ℝ), ∃ L₀ : ℕ, ∀ d : ℕ, ∃ K ≥ (0:ℝ),
    ∀ l (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let X := cellPoint (Λ.supercell l hl) c
    (∀ x : Phys, ‖x‖ ≤ a → |oneHoleNuclearPart M l hl g X x| ≤ B) ∧
    ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l), OneHoleFormDomain X (δ/(l:ℝ)) v →
    let Q (x : Phys) := E.oneHoleRegularForm g X (twoHoleSiteCharge M l hl X) x v + C*‖v‖^2
    ∀ x : Phys, ‖x‖ ≤ a →
      ‖v‖^2 ≤ Q x ∧ ContDiffAt ℝ ∞ Q x ∧ ‖iteratedFDeriv ℝ d Q x‖ ≤ K*Q 0 := by
  obtain ⟨a, ha, C, hC, B, hB, L₀, phys⟩ := exists_oneHole_positive_chart M c hδ
  refine ⟨a/64, by positivity, C, hC, B, hB, L₀, ?_⟩
  intro d
  obtain ⟨K, hK, est⟩ := exists_radial_reproduction_derivative_bound ha d
  let P (z : Phys) := ‖z‖^2
  have smooth : ContDiff ℝ ∞ P := contDiff_norm_sq ℝ
  have cont := (smooth.continuous_iteratedFDeriv (m := d) (by simp)).norm
  obtain ⟨Bd, hBd⟩ := (isCompact_closedBall (0 : Phys) a).bddAbove_image cont.continuousOn
  have hB0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd (mem_image_of_mem _ (mem_closedBall_self ha.le)))
  let b := 2*Real.pi/(3*Λ.vol)
  have b0 : 0 ≤ b := by dsimp [b]; positivity [vol_pos Λ]
  refine ⟨K+b*Bd, by positivity, ?_⟩
  intro l hl large E g X
  obtain ⟨hN, hi, hv'⟩ := phys l hl large E g
  refine ⟨fun x hx => hN x (hx.trans (by linarith)), ?_⟩
  intro v hv Q x hx
  obtain ⟨lb, rep⟩ := hv' v hv
  let H (y : Phys) := E.oneHoleHarmonicForm g X C y v
  let F (p : Phys × Phys) := H p.1
  let m := (2*Real.pi/(3*(Λ.supercell l hl).vol))*‖v‖^2
  have m0 : 0 ≤ m := by dsimp only [m]; positivity [vol_pos (Λ.supercell l hl)]
  have hm : m ≤ b*‖v‖^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity [vol_pos Λ])
    have hll : 1 ≤ (l:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hl)
    have h := mul_le_mul_of_nonneg_right hll (vol_pos Λ).le
    change 3*Λ.vol ≤ 3*(Λ.supercell l hl).vol
    rw [supercell_volume]
    linarith
  have hmeas : Measurable ((ball (0 : Phys × Phys) (a/8)).indicator F) :=
    E.measurable_cut_harmonic g X C (a/8) v (by linarith)
  have h₁ : ∀ y : Phys, ‖y‖ < a → PositiveRadialReproduction a (fun x => F (x,y)) := fun _ _ => rep
  have h₂ : ∀ x : Phys, ‖x‖ < a → PositiveRadialReproduction a (fun y => F (x,y)) :=
    fun x hx => const_reproduction (rep.nonneg x hx)
  have smoothF : ∀ z : Phys × Phys, ‖z‖ < a/32 → ContDiffAt ℝ ∞ F z :=
    fun z hz => (est F hmeas h₁ h₂ z hz).1
  have hx32 : ‖x‖ < a/32 := by linarith
  obtain ⟨csH, dH⟩ := derivative_bound_first d smoothF hx32
  have hz32 : ‖((x,0) : Phys × Phys)‖ < a/32 := by simpa [Prod.norm_def] using hx32
  have dF := (est F hmeas h₁ h₂ (x,0) hz32).2
  have Heq : (fun y => F (y,0)) = H := rfl
  rw [Heq] at csH dH
  have z0 : F (0,0) = Q 0 := by
    change Q 0 + m*‖(0:Phys)‖^2 = _
    simp
  have mass : ‖v‖^2 ≤ Q 0 := lb 0 (by simpa using ha.le)
  have Qeq : Q = H - m • P := by
    funext p
    change Q p = (Q p + m*P p) - m*P p
    ring
  have cP : ContDiff ℝ ∞ (m • P) := smooth.const_smul m
  refine ⟨lb x (by linarith), Qeq ▸ csH.sub cP.contDiffAt, ?_⟩
  rw [z0] at dF
  have rel : ‖iteratedFDeriv ℝ d Q x‖ ≤ ‖iteratedFDeriv ℝ d H x‖+m*‖iteratedFDeriv ℝ d P x‖ := by
    rw [Qeq, iteratedFDeriv_sub_apply (csH.of_le (by simp)) (cP.contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (smooth.contDiffAt.of_le (by simp))]
    simpa only [norm_smul, Real.norm_of_nonneg m0] using
      norm_sub_le (iteratedFDeriv ℝ d H x) (m • iteratedFDeriv ℝ d P x)
  have hP : ‖iteratedFDeriv ℝ d P x‖ ≤ Bd :=
    hBd (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (by linarith : ‖x‖ ≤ a)))
  have rhs := mul_le_mul (hm.trans (mul_le_mul_of_nonneg_left mass b0)) hP (norm_nonneg _)
    (mul_nonneg b0 ((sq_nonneg _).trans mass))
  calc ‖iteratedFDeriv ℝ d Q x‖ ≤ _ := rel
       _ ≤ K*Q 0 + (b*Q 0)*Bd := add_le_add (dH.trans dF) rhs
       _ = _ := by ring

/-- Every position derivative of the complex shifted one-hole pair is bounded in the reference
form norms of its two arguments, uniformly in the supercell, the ground state and the vectors. -/
theorem exists_oneHole_form_pair_derivatives (M : NeutralMotif Λ) (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ B ≥ (0:ℝ), ∃ L₀ : ℕ, ∀ d : ℕ, ∃ K ≥ (0:ℝ),
    ∀ l (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let X := cellPoint (Λ.supercell l hl) c
    let Z := twoHoleSiteCharge M l hl X
    let Q₀ (w : ColumnSpace (Λ.supercell l hl) (spectators M l)) :=
      E.oneHoleRegularForm g X Z 0 w + C*‖w‖^2
    (∀ x : Phys, ‖x‖ ≤ a → |oneHoleNuclearPart M l hl g X x| ≤ B ∧
      ∀ w, OneHoleFormDomain X (δ/(l:ℝ)) w → ‖w‖^2 ≤ E.oneHoleRegularForm g X Z x w + C*‖w‖^2) ∧
    ∀ u v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      OneHoleFormDomain X (δ/(l:ℝ)) u → OneHoleFormDomain X (δ/(l:ℝ)) v →
      ∀ x : Phys, ‖x‖ ≤ a →
        ContDiffAt ℝ ∞ (fun y => E.oneHoleShiftedFormPair g X C y u v) x ∧
        ‖iteratedFDeriv ℝ d (fun y => E.oneHoleShiftedFormPair g X C y u v) x‖ ≤
          K*(Real.sqrt (Q₀ u)*Real.sqrt (Q₀ v)) := by
  obtain ⟨a, ha, C, hC, B, hB, L₀, D⟩ := exists_oneHole_positive_form_derivatives M c hδ
  refine ⟨a, ha, C, hC, B, hB, L₀, ?_⟩
  intro d
  obtain ⟨K, hK, bounds⟩ := D d
  let H := 4*polarNorm*K
  have hH : 0 ≤ H := by dsimp [H, polarNorm]; positivity
  refine ⟨2*H, by positivity, ?_⟩
  intro l hl large E g X Z Q₀
  obtain ⟨hN, hd⟩ := bounds l hl large E g
  refine ⟨fun x hx => ⟨hN x hx, fun w hw => (hd w hw x hx).1⟩, ?_⟩
  intro u v hu hv x hx
  let Dom : ColumnSpace (Λ.supercell l hl) (spectators M l) → Prop :=
    fun w => OneHoleFormDomain X (δ/(l:ℝ)) w
  let Qf (w : ColumnSpace (Λ.supercell l hl) (spectators M l)) (y : Phys) :=
    E.oneHoleRegularForm g X Z y w + C*‖w‖^2
  let Bf (w t : ColumnSpace (Λ.supercell l hl) (spectators M l)) (y : Phys) :=
    E.oneHoleShiftedFormPair g X C y w t
  have z0 : ‖(0 : Phys)‖ ≤ a := by simpa using ha.le
  have bil (w t : ColumnSpace (Λ.supercell l hl) (spectators M l)) (hw : Dom w) (ht : Dom t) :
      ContDiffAt ℝ ∞ (Bf w t) x ∧ ‖iteratedFDeriv ℝ d (Bf w t) x‖ ≤ H*(Q₀ w+Q₀ t) := by
    let state (i : Fin 4) := w + phase i • t
    let q (i : Fin 4) := Qf (state i)
    have hst (i : Fin 4) : Dom (state i) := hw.add (ht.smul _)
    have hq (i : Fin 4) := (hd _ (hst i) x hx).2
    have eq : Bf w t =ᶠ[𝓝 x] (fun p => ∑ i : Fin 4, (polarMap i) (q i p)) :=
      Filter.Eventually.of_forall fun p => (E.pair_polarization g X (δ/(l:ℝ)) C p hw ht).1
    obtain ⟨sm, bd⟩ := polarized_derivative_bound d q (Bf w t) eq (fun i => (hq i).1)
      (fun i => K*Q₀ (state i)) (fun i => (hq i).2)
    have hs : (∑ i, Q₀ (state i)) = 4*(Q₀ w+Q₀ t) := (E.pair_polarization g X (δ/(l:ℝ)) C 0 hw ht).2
    rw [← Finset.mul_sum, hs] at bd
    exact ⟨sm, bd.trans_eq (by dsimp [H]; ring)⟩
  have hbase (w : ColumnSpace (Λ.supercell l hl) (spectators M l)) (hw : Dom w) : 0 ≤ Q₀ w :=
    (sq_nonneg _).trans (hd w hw 0 z0).1
  obtain ⟨sm, _⟩ := bil u v hu hv
  refine ⟨sm, product_bound (hbase u hu) (hbase v hv) (norm_nonneg _) hH ?_⟩
  intro s t hs ht
  have scaled := (bil ((s:ℂ) • u) ((t:ℂ) • v) (hu.smul _) (hv.smul _)).2
  have sym (y : Phys) (p q : ColumnSpace (Λ.supercell l hl) (spectators M l)) :
      E.oneHoleShiftedFormPair g X C y p q = conj (E.oneHoleShiftedFormPair g X C y q p) :=
    (E.oneHoleShiftedFormPair_conj g X C y p q).symm
  have eq : Bf ((s:ℂ) • u) ((t:ℂ) • v) = (s*t) • (fun y => E.oneHoleShiftedFormPair g X C y u v) := by
    funext p
    dsimp only [Bf]
    rw [E.oneHoleShiftedFormPair_smul_right, sym p ((s:ℂ) • u) v,
      E.oneHoleShiftedFormPair_smul_right, map_mul, Complex.conj_ofReal, ← sym]
    change _ = ((s*t:ℝ):ℂ)*E.oneHoleShiftedFormPair g X C p u v
    push_cast
    ring
  have scale (w : ColumnSpace (Λ.supercell l hl) (spectators M l)) (hw : Dom w) (r : ℝ) (hr : 0 ≤ r) :
      Q₀ ((r:ℂ) • w) = r^2*Q₀ w := by
    apply Complex.ofReal_injective
    have e1 := E.oneHoleShiftedFormPair_diag g X (δ/(l:ℝ)) C 0 (hw.smul (r:ℂ))
    have e2 := E.oneHoleShiftedFormPair_diag g X (δ/(l:ℝ)) C 0 hw
    change ((E.oneHoleRegularForm g X Z 0 ((r:ℂ) • w) + C*‖(r:ℂ) • w‖^2 : ℝ) : ℂ) = _
    rw [← e1, E.oneHoleShiftedFormPair_smul_right, sym 0 ((r:ℂ) • w) w,
      E.oneHoleShiftedFormPair_smul_right, map_mul, Complex.conj_ofReal, ← sym, e2]
    dsimp only [Q₀, Z]
    push_cast
    ring
  rwa [eq, iteratedFDeriv_const_smul_apply (sm.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (mul_nonneg hs ht), scale u hu s hs, scale v hv t ht] at scaled

end GroundCell
end ThermalCrystals.Ground
