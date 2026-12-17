import ThermalCrystals.Ground.GroundBathtub
import ThermalCrystals.Ground.Occupation
import ThermalCrystals.Uniqueness.GibbsL2Forms
import ThermalCrystals.Uniqueness.KatoH1

/-!
# Equal densities force the ground block structure

Two zero-temperature
occupations `G` of `v` and `W` of `w` at the same filling with the same density are
compared fibre by fibre with `fibre_ground_gap`. The bound of the two excesses integrates
to zero over the zone because the potential pairings are density pairings and both
traces integrate to the filling. Hence both excesses vanish on almost every fibre, and
the occupation of `v` has the filled/empty block structure of `w`.

The only analytic input is a zone-uniform relative form bound for each potential,
`ZoneFormBound`. It holds for `L²` potentials without any hypothesis and for Kato
potentials from `Inputs.KatoFormBound`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

noncomputable section
namespace ThermalCrystals.Ground

open Uniqueness

/-- Zone-uniform form bound with relative constant one. -/
def ZoneFormBound (L : Lattice) (u : Cell → ℝ) : Prop :=
  AEStronglyMeasurable u μcell ∧ ∃ C ≥ (0 : ℝ), ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
    Integrable (fun x => |u x| * ‖f x‖ ^ 2) μcell ∧
    (∫ x, |u x| * ‖f x‖ ^ 2 ∂μcell) ≤ (kinForm L κ f f).re + C * ∫ x, ‖f x‖ ^ 2 ∂μcell

theorem zoneFormBound_of_memLp_two (L : Lattice) {u : Cell → ℝ} (hu : MemLp u 2 μcell) :
    ZoneFormBound L u := by
  obtain ⟨C, hC, h⟩ := l2_bloch_form_bound L hu one_pos
  exact ⟨hu.aestronglyMeasurable, C, hC, fun κ hκ f hf => by simpa using h κ hκ f hf⟩

theorem zoneFormBound_of_kato (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U) {u : Cell → ℝ}
    (hu : ThermalCrystals.Kato L u) : ZoneFormBound L u := by
  obtain ⟨D₀, hD₀⟩ := kinForm_self_le L
  let D := |D₀| + 1
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hD : 0 < D := by positivity
  obtain ⟨C, hC, hb⟩ := kato_h1_form_bound L hInput hu (c / D) (div_pos hc hD)
  refine ⟨hu.1, 7 * c + C, by positivity, fun κ hκ f hf => ⟨(hb f hf).1, ?_⟩⟩
  let H := ∑' n : Fin 3 → ℤ, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2
  have hH : 0 ≤ H := tsum_nonneg (fun n => by positivity)
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by intro i _; norm_num
  have hK : (kinForm L 0 f f).re ≤ D * H :=
    (hD₀ 0 h0 f hf).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self D₀]) hH)
  have hfree := kinetic_h1_coercive L hκ hf
  have hs : c / D * (kinForm L 0 f f).re ≤ c * H := by
    calc c / D * (kinForm L 0 f f).re ≤ c / D * (D * H) :=
          mul_le_mul_of_nonneg_left hK (div_pos hc hD).le
      _ = c * H := by field_simp
  have hM : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μcell := integral_nonneg fun _ => sq_nonneg _
  have := (hb f hf).2
  change c * H ≤ _ at hfree
  nlinarith

namespace ZoneFormBound

variable {L : Lattice} {u : Cell → ℝ}

theorem formDom (hu : ZoneFormBound L u) {f : Cell → ℂ} (hf : MemH1 f) : FormDom u f := by
  obtain ⟨_, C, _, h⟩ := hu
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by intro i _; norm_num
  exact ⟨hf, (h 0 h0 f hf).1⟩

theorem lower (hu : ZoneFormBound L u) : ∃ C : ℝ, ∀ κ ∈ BZ, ∀ f, FormDom u f →
    -C * (inner2 f f).re ≤ (form L u κ f f).re := by
  obtain ⟨hm, C, _, h⟩ := hu
  refine ⟨C, fun κ hκ f hf => ?_⟩
  obtain ⟨hi, hform⟩ := form_self_re L u κ hm hf
  rw [hform, inner2_self_re hf.1.1]
  have hb := (h κ hκ f hf.1).2
  have hneg : -(∫ x, |u x| * ‖f x‖ ^ 2 ∂μcell) ≤ ∫ x, u x * ‖f x‖ ^ 2 ∂μcell := by
    rw [← integral_neg]
    exact integral_mono_ae hf.2.neg hi (Eventually.of_forall fun x => by
      change -(|u x| * ‖f x‖ ^ 2) ≤ u x * ‖f x‖ ^ 2
      nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (u x)) (sq_nonneg ‖f x‖)])
  linarith

theorem abs (hu : ZoneFormBound L u) : ZoneFormBound L fun x => |u x| := by
  obtain ⟨hm, C, hC, h⟩ := hu
  exact ⟨hm.norm, C, hC, fun κ hκ f hf => by simpa only [abs_abs] using h κ hκ f hf⟩

end ZoneFormBound

end ThermalCrystals.Ground

namespace ThermalCrystals.DensityMatrix

open Uniqueness

theorem norm_sq_integral (γ : DensityMatrix) (i : ℕ) : (∫ x, ‖γ.φ i x‖ ^ 2 ∂μcell) = 1 := by
  have h := inner2_self_re (γ.memL2 i)
  rw [γ.orthonormal i i, if_pos rfl, Complex.one_re] at h
  exact h.symm

/-- The fibre kinetic trace, orbital by orbital. -/
theorem kineticENN_eq (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ)
    (hφ : ∀ i, MemH1 (γ.φ i)) :
    γ.kineticENN L κ = ∑' i, ENNReal.ofReal (γ.n i * (kinForm L κ (γ.φ i) (γ.φ i)).re) := by
  unfold kineticENN
  rw [tsum_prod']
  refine tsum_congr fun i => ?_
  have hk := hasSum_kinetic_norm_sq L κ (hφ i)
  rw [← hk.tsum_eq, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg]
  · exact tsum_congr fun n => by rw [mul_assoc]
  · exact fun n => mul_nonneg (γ.occ_nonneg i)
      (mul_nonneg (kin_nonneg L κ n) (sq_nonneg _))
  · exact hk.summable.mul_left _

/-- Tonelli for a nonnegative weight against the fibre density. -/
theorem lintegral_weight_density (γ : DensityMatrix) {u : Cell → ℝ}
    (hu : AEStronglyMeasurable u μcell) :
    (∫⁻ x, ENNReal.ofReal (|u x| * γ.density x) ∂μcell) =
      ∑' i, ∫⁻ x, ENNReal.ofReal (|u x| * (γ.n i * ‖γ.φ i x‖ ^ 2)) ∂μcell := by
  rw [← lintegral_tsum]
  · apply lintegral_congr_ae
    filter_upwards [γ.density_series_summable_ae] with x hx
    rw [γ.density_eq_tsum, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg]
    · exact fun i => mul_nonneg (abs_nonneg _)
        (mul_nonneg (γ.occ_nonneg i) (sq_nonneg _))
    · exact hx.mul_left _
  · intro i
    exact (hu.norm.mul (((γ.memL2 i).aestronglyMeasurable.norm.pow 2).const_mul
      (γ.n i))).aemeasurable.ennreal_ofReal

/-- The density pairing with a zone-form-bounded weight is bounded by kinetic energy and
trace. -/
theorem lintegral_weight_density_le (γ : DensityMatrix) {L : Lattice} {u : Cell → ℝ}
    (hm : AEStronglyMeasurable u μcell) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
      Integrable (fun x => |u x| * ‖f x‖ ^ 2) μcell ∧
      (∫ x, |u x| * ‖f x‖ ^ 2 ∂μcell) ≤ (kinForm L κ f f).re + C * ∫ x, ‖f x‖ ^ 2 ∂μcell)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (hφ : ∀ i, MemH1 (γ.φ i)) :
    (∫⁻ x, ENNReal.ofReal (|u x| * γ.density x) ∂μcell) ≤
      γ.kineticENN L κ + ENNReal.ofReal C * ENNReal.ofReal γ.trace := by
  rw [lintegral_weight_density γ hm, γ.kineticENN_eq L κ hφ, trace,
    ENNReal.ofReal_tsum_of_nonneg γ.occ_nonneg γ.trace_summable, ← ENNReal.tsum_mul_left,
    ← tsum_add]
  refine tsum_le_tsum fun i => ?_
  obtain ⟨hi, hb⟩ := h κ hκ (γ.φ i) (hφ i)
  rw [γ.norm_sq_integral i, mul_one] at hb
  have hint : Integrable (fun x => |u x| * (γ.n i * ‖γ.φ i x‖ ^ 2)) μcell := by
    convert hi.const_mul (γ.n i) using 1
    funext x; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (γ.occ_nonneg i) (sq_nonneg _))),
    ← ENNReal.ofReal_mul hC]
  have he : (∫ x, |u x| * (γ.n i * ‖γ.φ i x‖ ^ 2) ∂μcell) =
      γ.n i * ∫ x, |u x| * ‖γ.φ i x‖ ^ 2 ∂μcell := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  calc ENNReal.ofReal (∫ x, |u x| * (γ.n i * ‖γ.φ i x‖ ^ 2) ∂μcell)
      ≤ ENNReal.ofReal (γ.n i * (kinForm L κ (γ.φ i) (γ.φ i)).re + C * γ.n i) := by
        apply ENNReal.ofReal_le_ofReal
        rw [he]
        nlinarith [γ.occ_nonneg i]
    _ ≤ _ := ENNReal.ofReal_add_le

/-- Orbital expansion of a potential pairing with an absolutely integrable fibre
density. -/
theorem potential_hasSum (γ : DensityMatrix) {u : Cell → ℝ}
    (hu : AEStronglyMeasurable u μcell)
    (hi : Integrable (fun x => |u x| * γ.density x) μcell) :
    HasSum (fun i => γ.n i * ∫ x, u x * ‖γ.φ i x‖ ^ 2 ∂μcell)
      (∫ x, u x * γ.density x ∂μcell) := by
  let F : ℕ → Cell → ℝ := fun i x => u x * (γ.n i * ‖γ.φ i x‖ ^ 2)
  let b : ℕ → Cell → ℝ := fun i x => |u x| * (γ.n i * ‖γ.φ i x‖ ^ 2)
  have hm (i : ℕ) : AEStronglyMeasurable (F i) μcell :=
    hu.mul (((γ.memL2 i).aestronglyMeasurable.norm.pow 2).const_mul _)
  have hb (i : ℕ) : ∀ᵐ x ∂μcell, ‖F i x‖ ≤ b i x := by
    filter_upwards with x
    dsimp [F, b]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (γ.occ_nonneg i) (sq_nonneg _))]
  have hsb : ∀ᵐ x ∂μcell, Summable fun i => b i x := by
    filter_upwards [γ.density_series_summable_ae] with x hx using hx.mul_left |u x|
  have hib : Integrable (fun x => ∑' i, b i x) μcell := by
    refine hi.congr ?_
    filter_upwards with x
    rw [γ.density_eq_tsum, ← tsum_mul_left]
  have hl : ∀ᵐ x ∂μcell, HasSum (fun i => F i x) (u x * γ.density x) := by
    filter_upwards [γ.density_series_summable_ae] with x hx
    rw [γ.density_eq_tsum]
    exact hx.hasSum.mul_left (u x)
  have hh := hasSum_integral_of_dominated_convergence b hm hb hsb hib hl
  convert hh using 1
  funext i
  dsimp [F]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

end ThermalCrystals.DensityMatrix

namespace ThermalCrystals.Ground

open Uniqueness

/-! ## Integration over the zone -/

theorem zone_ae_mem_BZ : ∀ᵐ κ ∂zoneMeasure, κ ∈ BZ :=
  ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

namespace GroundOccupation

variable {L : Lattice} {v : Cell → ℝ} {μ q : ℝ} (G : GroundOccupation L v μ q)

theorem orbitals_memH1 : ∀ᵐ κ ∂zoneMeasure, ∀ i, MemH1 ((G.matrix κ).φ i) := by
  filter_upwards [G.spectral] with κ ⟨E, hE, _⟩ i
  rw [hE]
  exact (E.eigen i).1.1

/-- Product integrability of a zone-form-bounded potential against the fibre densities. -/
theorem weight_integrable {u : Cell → ℝ} (hu : ZoneFormBound L u) :
    Integrable (fun p : (Fin 3 → ℝ) × Cell => u p.2 * (G.matrix p.1).density p.2)
      (zoneMeasure.prod μcell) := by
  have hmeas : AEStronglyMeasurable
      (fun p : (Fin 3 → ℝ) × Cell => u p.2 * (G.matrix p.1).density p.2)
      (zoneMeasure.prod μcell) :=
    (hu.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      G.measurable_diagonal
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm]
  have hnorm (κ : Fin 3 → ℝ) (x : Cell) : ‖u x * (G.matrix κ).density x‖ₑ =
      ENNReal.ofReal (|u x| * (G.matrix κ).density x) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show 0 ≤ (G.matrix κ).density x from ENNReal.toReal_nonneg)]
  simp only [hnorm]
  have hkin : (∫⁻ κ, (G.matrix κ).kineticENN L κ ∂zoneMeasure) < ⊤ := by
    have hh := G.integrable_kinetic.hasFiniteIntegral
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hh
    filter_upwards [G.finite_kinetic] with κ hκ
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hκ.ne]
  have htr : (∫⁻ κ, ENNReal.ofReal (G.matrix κ).trace ∂zoneMeasure) < ⊤ := by
    have hh := G.integrable_trace.hasFiniteIntegral
    refine lt_of_eq_of_lt (lintegral_congr fun κ => ?_) hh
    have h0 : 0 ≤ (G.matrix κ).trace := tsum_nonneg (G.matrix κ).occ_nonneg
    show ENNReal.ofReal (G.matrix κ).trace = ‖(G.matrix κ).trace‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg h0]
  obtain ⟨hm, C, hC, h⟩ := hu
  calc (∫⁻ κ, ∫⁻ x, ENNReal.ofReal (|u x| * (G.matrix κ).density x) ∂μcell ∂zoneMeasure)
      ≤ ∫⁻ κ, ((G.matrix κ).kineticENN L κ +
          ENNReal.ofReal C * ENNReal.ofReal (G.matrix κ).trace) ∂zoneMeasure := by
        apply lintegral_mono_ae
        filter_upwards [G.orbitals_memH1, zone_ae_mem_BZ] with κ hφ hκ
        exact (G.matrix κ).lintegral_weight_density_le hm hC h hκ hφ
    _ < ⊤ := by
        have hmt : AEMeasurable (fun κ => ENNReal.ofReal (G.matrix κ).trace) zoneMeasure :=
          G.integrable_trace.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        rw [lintegral_add_right' _ (hmt.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.add_lt_top.mpr ⟨hkin, ENNReal.mul_lt_top ENNReal.ofReal_lt_top htr⟩

/-- The zone integral of the fibre pairings is the physical density pairing. -/
theorem weight_integral {u : Cell → ℝ} (hu : ZoneFormBound L u) :
    (∫ κ, (∫ x, u x * (G.matrix κ).density x ∂μcell) ∂zoneMeasure) =
      L.vol * ∫ x, u x * G.density x ∂μcell := by
  rw [integral_integral_swap (f := fun κ x => u x * (G.matrix κ).density x)
    (G.weight_integrable hu), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hV := vol_pos L
  simp only [integral_const_mul, GroundOccupation.density]
  field_simp

/-- Equal densities force the ground block structure of `w` on the occupation of `v`
in almost every fibre. -/
theorem ground_block_forcing {w : Cell → ℝ} {μ' : ℝ} (W : GroundOccupation L w μ' q)
    (hv : ZoneFormBound L v) (hw : ZoneFormBound L w)
    (hdens : W.density =ᵐ[μcell] G.density) :
    ∀ᵐ κ ∂zoneMeasure, ∃ E : Eigenbasis L v κ, (G.matrix κ).φ = E.φ ∧
      GroundRule E.ε μ (G.matrix κ).n ∧ ∃ F : Eigenbasis L w κ, (W.matrix κ).φ = F.φ ∧
      GroundRule F.ε μ' (W.matrix κ).n ∧
      ∀ i j, overlap (hilbertBasis F) (hilbertBasis E) i j ≠ 0 →
        (F.ε i < μ' → (G.matrix κ).n j = 2) ∧ (μ' < F.ε i → (G.matrix κ).n j = 0) := by
  have Iv := G.weight_integrable hv
  have Iw := G.weight_integrable hw
  have Jv := W.weight_integrable hv
  have Jw := W.weight_integrable hw
  let D : (Fin 3 → ℝ) → ℝ := fun κ =>
    ((∫ x, w x * (G.matrix κ).density x ∂μcell) - ∫ x, v x * (G.matrix κ).density x ∂μcell) -
      ((∫ x, w x * (W.matrix κ).density x ∂μcell) -
        ∫ x, v x * (W.matrix κ).density x ∂μcell) +
      (μ' - μ) * ((W.matrix κ).trace - (G.matrix κ).trace)
  have iGw : Integrable (fun κ => ∫ x, w x * (G.matrix κ).density x ∂μcell) zoneMeasure :=
    Iw.integral_prod_left
  have iGv : Integrable (fun κ => ∫ x, v x * (G.matrix κ).density x ∂μcell) zoneMeasure :=
    Iv.integral_prod_left
  have iWw : Integrable (fun κ => ∫ x, w x * (W.matrix κ).density x ∂μcell) zoneMeasure :=
    Jw.integral_prod_left
  have iWv : Integrable (fun κ => ∫ x, v x * (W.matrix κ).density x ∂μcell) zoneMeasure :=
    Jv.integral_prod_left
  have i1 : Integrable (fun κ => (∫ x, w x * (G.matrix κ).density x ∂μcell) -
      ∫ x, v x * (G.matrix κ).density x ∂μcell) zoneMeasure := iGw.sub iGv
  have i2 : Integrable (fun κ => (∫ x, w x * (W.matrix κ).density x ∂μcell) -
      ∫ x, v x * (W.matrix κ).density x ∂μcell) zoneMeasure := iWw.sub iWv
  have it : Integrable (fun κ => (W.matrix κ).trace - (G.matrix κ).trace) zoneMeasure :=
    W.integrable_trace.sub G.integrable_trace
  have i3 : Integrable (fun κ => (μ' - μ) * ((W.matrix κ).trace - (G.matrix κ).trace))
      zoneMeasure := it.const_mul _
  have i12 : Integrable (fun κ => ((∫ x, w x * (G.matrix κ).density x ∂μcell) -
      ∫ x, v x * (G.matrix κ).density x ∂μcell) - ((∫ x, w x * (W.matrix κ).density x ∂μcell) -
      ∫ x, v x * (W.matrix κ).density x ∂μcell)) zoneMeasure := i1.sub i2
  have hDi : Integrable D zoneMeasure := i12.add i3
  have hpair (u : Cell → ℝ) : (∫ x, u x * W.density x ∂μcell) = ∫ x, u x * G.density x ∂μcell :=
    integral_congr_ae (hdens.mono fun x hx => by simp only [hx])
  have hD0 : (∫ κ, D κ ∂zoneMeasure) = 0 := by
    simp only [D]
    rw [integral_add i12 i3, integral_sub i1 i2, integral_sub iGw iGv, integral_sub iWw iWv,
      integral_const_mul, integral_sub W.integrable_trace G.integrable_trace,
      G.weight_integral hw, G.weight_integral hv, W.weight_integral hw, W.weight_integral hv,
      hpair, hpair, W.filling, G.filling]
    ring
  obtain ⟨Cv, hbv⟩ := hv.lower
  obtain ⟨Cw, hbw⟩ := hw.lower
  have hfib : ∀ᵐ κ ∂zoneMeasure, 0 ≤ D κ ∧ (D κ ≤ 0 → ∃ E : Eigenbasis L v κ,
      (G.matrix κ).φ = E.φ ∧ GroundRule E.ε μ (G.matrix κ).n ∧
      ∃ F : Eigenbasis L w κ, (W.matrix κ).φ = F.φ ∧ GroundRule F.ε μ' (W.matrix κ).n ∧
      ∀ i j, overlap (hilbertBasis F) (hilbertBasis E) i j ≠ 0 →
        (F.ε i < μ' → (G.matrix κ).n j = 2) ∧ (μ' < F.ε i → (G.matrix κ).n j = 0)) := by
    filter_upwards [zone_ae_mem_BZ, G.spectral, W.spectral,
      (G.weight_integrable hv.abs).prod_right_ae, (G.weight_integrable hw.abs).prod_right_ae,
      (W.weight_integrable hv.abs).prod_right_ae, (W.weight_integrable hw.abs).prod_right_ae]
      with κ hκ ⟨E, hE, hn⟩ ⟨F, hF, hn'⟩ iGv iGw iWv iWw
    have sGv := (G.matrix κ).potential_hasSum hv.1 iGv
    have sGw := (G.matrix κ).potential_hasSum hw.1 iGw
    have sWv := (W.matrix κ).potential_hasSum hv.1 iWv
    have sWw := (W.matrix κ).potential_hasSum hw.1 iWw
    rw [hE] at sGv sGw
    rw [hF] at sWv sWw
    have hrule : GroundRule E.ε μ (G.matrix κ).n := hn
    have hrule' : GroundRule F.ε μ' (W.matrix κ).n := hn'
    obtain ⟨s1, n1, s2, n2, hgap⟩ := fibre_ground_gap E F (G.matrix κ).n (W.matrix κ).n
      (fun j => ⟨(G.matrix κ).occ_nonneg j, (G.matrix κ).occ_le_two j⟩)
      (G.matrix κ).trace_summable
      (fun j => ⟨(W.matrix κ).occ_nonneg j, (W.matrix κ).occ_le_two j⟩)
      (W.matrix κ).trace_summable hrule hrule' hv.1 hw.1 (hbv κ hκ) (hbw κ hκ)
      (fun j => hw.formDom (E.eigen j).1.1) (fun i => hv.formDom (F.eigen i).1.1)
      sGv.summable sGw.summable sWv.summable sWw.summable
    rw [sGv.tsum_eq, sGw.tsum_eq, sWv.tsum_eq, sWw.tsum_eq] at hgap
    have hD : _ + _ ≤ D κ := hgap
    have t1 : 0 ≤ ∑' p : ℕ × ℕ, overlap (hilbertBasis F) (hilbertBasis E) p.1 p.2 *
        ((F.ε p.1 - μ') * ((G.matrix κ).n p.2 - (W.matrix κ).n p.1)) := tsum_nonneg n1
    have t2 : 0 ≤ ∑' p : ℕ × ℕ, overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
        ((E.ε p.1 - μ) * ((W.matrix κ).n p.2 - (G.matrix κ).n p.1)) := tsum_nonneg n2
    refine ⟨by linarith, fun hle => ⟨E, hE, hrule, F, hF, hrule', ?_⟩⟩
    exact weighted_ground_forces _ F.ε μ' (W.matrix κ).n (G.matrix κ).n hrule' s1 n1
      (by linarith)
  have hnon : 0 ≤ᵐ[zoneMeasure] D := hfib.mono fun κ h => h.1
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnon hDi).mp hD0
  filter_upwards [hfib, hz] with κ h hκ
  exact h.2 (le_of_eq hκ)

end GroundOccupation

end ThermalCrystals.Ground
