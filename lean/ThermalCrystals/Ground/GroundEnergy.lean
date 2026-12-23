module

public import ThermalCrystals.Ground.Occupation
public import ThermalCrystals.Uniqueness.GibbsL2Forms
public import ThermalCrystals.Uniqueness.KatoPolynomial
public import ThermalCrystals.LatticeSums
public import ThermalCrystals.Uniqueness.FourierApprox
public import ThermalCrystals.Uniqueness.Fatou
public import ThermalCrystals.FDSpectralTail

/-!
# Kinetic and potential energy of a density matrix in one fibre

If a potential is bounded in the sense of forms by the kinetic energy, uniformly in the fibre,
then its integral against the density of a density matrix of finite kinetic energy converges
absolutely. Every `L²` potential has such a bound. The kinetic and the potential energy are sums
over the orbitals, and the integral over the Brillouin zone of the potential energies of the
fibres is the potential energy of the density.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

open Uniqueness

/-- The potential is bounded in the sense of forms by the kinetic energy plus a constant,
uniformly in the fibre. -/
def ZoneFormBound (L : Lattice) (u : Cell → ℝ) : Prop :=
  AEStronglyMeasurable u μcell ∧ ∃ C ≥ (0 : ℝ), ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
    Integrable (fun x => |u x| * ‖f x‖ ^ 2) μcell ∧
    (∫ x, |u x| * ‖f x‖ ^ 2 ∂μcell) ≤ (kinForm L κ f f).re + C * ∫ x, ‖f x‖ ^ 2 ∂μcell

/-- An `L²` potential is bounded in the sense of forms, uniformly in the fibre. -/
theorem zoneFormBound_of_memLp_two (L : Lattice) {u : Cell → ℝ} (hu : MemLp u 2 μcell) :
    ZoneFormBound L u := by
  obtain ⟨C, hC, h⟩ := l2_bloch_form_bound L hu one_pos
  exact ⟨hu.aestronglyMeasurable, C, hC, fun κ hκ f hf => by simpa using h κ hκ f hf⟩

/-- The potential `|w|` is form bounded with respect to the kinetic energy with a constant less than
one, uniformly in the quasimomentum. -/
def StrictZoneFormBound (L : Lattice) (w : Cell → ℝ) : Prop :=
  ∃ a ∈ Ico (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
    Integrable (fun x => |w x| * ‖f x‖ ^ 2) μcell ∧
    (∫ x, |w x| * ‖f x‖ ^ 2 ∂μcell) ≤
      a * (kinForm L κ f f).re + C * (∫ x, ‖f x‖^2 ∂μcell)

/-- An `L²` potential is form bounded with a constant less than one. -/
theorem strictZoneFormBound_of_memLp_two (L : Lattice) {u : Cell → ℝ} (hu : MemLp u 2 μcell) :
    StrictZoneFormBound L u := by
  obtain ⟨C, hC, h⟩ := l2_bloch_form_bound L hu one_half_pos
  exact ⟨1 / 2, by constructor <;> norm_num, C, hC, h⟩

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

end ZoneFormBound

end ThermalCrystals.Ground

namespace ThermalCrystals.DensityMatrix

open Uniqueness

/-- The occupied orbitals of a state of finite kinetic energy lie in `H¹`. -/
theorem memH1_of_finiteKinetic (γ : DensityMatrix) {L : Lattice} {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (hK : γ.FiniteKinetic L κ) {i : ℕ} (hi : γ.n i ≠ 0) : MemH1 (γ.φ i) := by
  have hc := kinCoercConst_pos L
  have hs : Summable fun m => L.kin κ m * ‖coeff (γ.φ i) m‖ ^ 2 := by
    have h : (∑' m, ENNReal.ofReal (γ.n i * L.kin κ m * ‖coeff (γ.φ i) m‖ ^ 2)) ≠ ⊤ :=
      ne_top_of_le_ne_top hK.ne (tsum_comp_le_tsum_of_injective
        (Prod.mk_right_injective i) fun p : ℕ × (Fin 3 → ℤ) =>
          ENNReal.ofReal (γ.n p.1 * L.kin κ p.2 * ‖coeff (γ.φ p.1) p.2‖ ^ 2))
    refine ((ENNReal.summable_toReal h).mul_left (γ.n i)⁻¹).congr fun m => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (γ.occ_nonneg i) (kin_nonneg L κ m))
      (sq_nonneg _))]
    field_simp
  refine ⟨γ.memL2 i, Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (((parseval (γ.memL2 i)).summable.mul_left 7).add (hs.mul_left (kinCoercConst L)⁻¹))⟩
  have hl := kin_ge_of_mem_BZ L hκ m
  have hw : 1 + ∑ a : Fin 3, (m a : ℝ) ^ 2 ≤ 7 + (kinCoercConst L)⁻¹ * L.kin κ m := by
    apply (mul_le_mul_iff_right₀ hc).mp
    field_simp
    nlinarith
  calc _ ≤ (7 + (kinCoercConst L)⁻¹ * L.kin κ m) * ‖coeff (γ.φ i) m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = _ := by ring

/-- The kinetic energy in one fibre as a sum over the orbitals. -/
theorem kineticENN_eq (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ)
    (hφ : ∀ i, γ.n i ≠ 0 → MemH1 (γ.φ i)) :
    γ.kineticENN L κ = ∑' i, ENNReal.ofReal (γ.n i * (kinForm L κ (γ.φ i) (γ.φ i)).re) := by
  unfold kineticENN
  rw [tsum_prod']
  refine tsum_congr fun i => ?_
  by_cases hi : γ.n i = 0
  · simp [hi]
  have hk := FDSpectralTail.kinetic_fourier_hasSum L κ (hφ i hi)
  rw [← hk.tsum_eq, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg]
  · exact tsum_congr fun n => by rw [mul_assoc]
  · exact fun n => mul_nonneg (γ.occ_nonneg i)
      (mul_nonneg (kin_nonneg L κ n) (sq_nonneg _))
  · exact hk.summable.mul_left _

/-- The integral of a nonnegative weight against the density in one fibre as a sum over the
orbitals. -/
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

/-- The integral of the potential against the density is bounded by the kinetic energy and the
trace. -/
theorem lintegral_weight_density_le (γ : DensityMatrix) {L : Lattice} {u : Cell → ℝ}
    (hm : AEStronglyMeasurable u μcell) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
      Integrable (fun x => |u x| * ‖f x‖ ^ 2) μcell ∧
      (∫ x, |u x| * ‖f x‖ ^ 2 ∂μcell) ≤ (kinForm L κ f f).re + C * ∫ x, ‖f x‖ ^ 2 ∂μcell)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (hφ : ∀ i, γ.n i ≠ 0 → MemH1 (γ.φ i)) :
    (∫⁻ x, ENNReal.ofReal (|u x| * γ.density x) ∂μcell) ≤
      γ.kineticENN L κ + ENNReal.ofReal C * ENNReal.ofReal γ.trace := by
  rw [lintegral_weight_density γ hm, γ.kineticENN_eq L κ hφ, trace,
    ENNReal.ofReal_tsum_of_nonneg γ.occ_nonneg γ.trace_summable, ← ENNReal.tsum_mul_left,
    ← tsum_add]
  refine tsum_le_tsum fun i => ?_
  by_cases h0 : γ.n i = 0
  · simp [h0]
  obtain ⟨hi, hb⟩ := h κ hκ (γ.φ i) (hφ i h0)
  rw [γ.orbital_integral_norm_sq i, mul_one] at hb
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

theorem weight_density_integrable (γ : DensityMatrix) {L : Lattice} {u : Cell → ℝ}
    (hu : Ground.ZoneFormBound L u) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (hK : γ.FiniteKinetic L κ) :
    Integrable (fun x => |u x| * γ.density x) μcell := by
  obtain ⟨hm, C, hC, h⟩ := hu
  refine ⟨hm.norm.mul γ.density_integrable.aestronglyMeasurable, ?_⟩
  calc (∫⁻ x, ‖|u x| * γ.density x‖ₑ ∂μcell)
      = ∫⁻ x, ENNReal.ofReal (|u x| * γ.density x) ∂μcell := lintegral_congr fun x =>
        Real.eNorm_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
    _ ≤ _ := γ.lintegral_weight_density_le hm hC h hκ fun i => γ.memH1_of_finiteKinetic hκ hK
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨hK, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

/-- The potential energy in one fibre as a sum over the orbitals. -/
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

/-! ## Integration over the Brillouin zone -/

/-- Almost every point for the zone measure lies in the Brillouin zone. -/
theorem zone_ae_mem_BZ : ∀ᵐ κ ∂zoneMeasure, κ ∈ BZ :=
  ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

namespace GroundOccupation

variable {L : Lattice} {v : Cell → ℝ} {μ q : ℝ} (G : GroundOccupation L v μ q)

/-- The kinetic energy of a fibre is at most a constant times its trace. An occupied orbital is an
eigenfunction with an energy of at most `μ`, and the form bound turns this into a bound of its
kinetic energy. -/
theorem kineticENN_le (hm : AEStronglyMeasurable v μcell) (bound : StrictZoneFormBound L v) :
    ∃ K : NNReal, ∀ᵐ κ ∂zoneMeasure,
      (G.matrix κ).kineticENN L κ ≤ K * ENNReal.ofReal (G.matrix κ).trace := by
  obtain ⟨a, ha, C, -, rel⟩ := bound
  refine ⟨((μ + C) / (1 - a)).toNNReal, ?_⟩
  filter_upwards [zone_ae_mem_BZ, G.spectral] with κ hκ ⟨E, hE, rule⟩
  have hφ (i : ℕ) : MemH1 ((G.matrix κ).φ i) := by rw [hE]; exact (E.eigen i).1.1
  rw [(G.matrix κ).kineticENN_eq L κ fun i _ => hφ i, DensityMatrix.trace,
    ENNReal.ofReal_tsum_of_nonneg (G.matrix κ).occ_nonneg (G.matrix κ).trace_summable,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  by_cases h0 : (G.matrix κ).n i = 0
  · simp [h0]
  have level : E.ε i ≤ μ := le_of_not_gt fun h => h0 ((rule i).2 h)
  obtain ⟨hi, energy⟩ := form_self_re L v κ hm (E.eigen i).1
  rw [(E.eigen i).2 _ (E.eigen i).1, E.orthonormal i i, ite_eq_left rfl, mul_one,
    Complex.ofReal_re] at energy
  have pot := (rel κ hκ _ (hφ i)).2
  rw [(G.matrix κ).orbital_integral_norm_sq i, mul_one, hE] at pot
  have sign : -(∫ x, |v x| * ‖E.φ i x‖ ^ 2 ∂μcell) ≤ ∫ x, v x * ‖E.φ i x‖ ^ 2 ∂μcell := by
    rw [← integral_neg]
    exact integral_mono_ae (E.eigen i).1.2.neg hi (Eventually.of_forall fun x => by
      change -(|v x| * ‖E.φ i x‖ ^ 2) ≤ v x * ‖E.φ i x‖ ^ 2
      nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (v x)) (sq_nonneg ‖E.φ i x‖)])
  have kin : (kinForm L κ (E.φ i) (E.φ i)).re ≤ (μ + C) / (1 - a) := by
    rw [le_div_iff₀ (sub_pos.mpr ha.2)]
    linarith
  change _ ≤ ENNReal.ofReal ((μ + C) / (1 - a)) * _
  rw [hE, mul_comm, ← ENNReal.ofReal_mul' ((G.matrix κ).occ_nonneg i)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right kin ((G.matrix κ).occ_nonneg i))

/-- The kinetic energy is finite in almost every fibre. -/
theorem finite_kinetic (hm : AEStronglyMeasurable v μcell) (bound : StrictZoneFormBound L v) :
    ∀ᵐ κ ∂zoneMeasure, (G.matrix κ).FiniteKinetic L κ := by
  obtain ⟨K, h⟩ := G.kineticENN_le hm bound
  exact h.mono fun κ hκ => hκ.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)

/-- The kinetic energy is integrable over the Brillouin zone. -/
theorem integrable_kinetic (hm : AEStronglyMeasurable v μcell) (bound : StrictZoneFormBound L v) :
    Integrable (fun κ => ((G.matrix κ).kineticENN L κ).toReal) zoneMeasure := by
  obtain ⟨K, h⟩ := G.kineticENN_le hm bound
  have meas : AEMeasurable (fun κ => (G.matrix κ).kineticENN L κ) zoneMeasure := by
    refine AEMeasurable.tsum fun p => (AEMeasurable.mul (AEMeasurable.mul
      (G.measurable_occupation p.1).aemeasurable ?_) ?_).ennreal_ofReal
    · exact (continuous_kin L p.2).aemeasurable
    · simp only [DensityMatrix.coeff_eq_inner_vector]
      exact ((aestronglyMeasurable_const.inner (G.measurable_vector p.1)).norm.pow 2).aemeasurable
  refine (G.integrable_trace.const_mul (K : ℝ)).mono' meas.ennreal_toReal.aestronglyMeasurable
    (h.mono fun κ hκ => ?_)
  have trace : 0 ≤ (G.matrix κ).trace := tsum_nonneg (G.matrix κ).occ_nonneg
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal trace] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hκ

/-- The potential `u` is integrable against the densities of the fibres. -/
theorem weight_integrable (mv : AEStronglyMeasurable v μcell) (bv : StrictZoneFormBound L v)
    {u : Cell → ℝ} (hu : ZoneFormBound L u) :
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
    have hh := (G.integrable_kinetic mv bv).hasFiniteIntegral
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hh
    filter_upwards [G.finite_kinetic mv bv] with κ hκ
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
        filter_upwards [G.finite_kinetic mv bv, zone_ae_mem_BZ] with κ hK hκ
        exact (G.matrix κ).lintegral_weight_density_le hm hC h hκ fun i =>
          (G.matrix κ).memH1_of_finiteKinetic hκ hK
    _ < ⊤ := by
        have hmt : AEMeasurable (fun κ => ENNReal.ofReal (G.matrix κ).trace) zoneMeasure :=
          G.integrable_trace.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        rw [lintegral_add_right' _ (hmt.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.add_lt_top.mpr ⟨hkin, ENNReal.mul_lt_top ENNReal.ofReal_lt_top htr⟩

/-- The integral over the Brillouin zone of the potential energies of the fibres is the potential
energy of the density. -/
theorem weight_integral (mv : AEStronglyMeasurable v μcell) (bv : StrictZoneFormBound L v)
    {u : Cell → ℝ} (hu : ZoneFormBound L u) :
    (∫ κ, (∫ x, u x * (G.matrix κ).density x ∂μcell) ∂zoneMeasure) =
      L.vol * ∫ x, u x * G.density x ∂μcell := by
  rw [integral_integral_swap (f := fun κ x => u x * (G.matrix κ).density x)
    (G.weight_integrable mv bv hu), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hV := vol_pos L
  simp only [integral_const_mul, GroundOccupation.density]
  field_simp

end GroundOccupation

end ThermalCrystals.Ground
