module

public import ThermalCrystals.Ground.CartesianDerivatives
public import ThermalCrystals.Ground.TwoHoleMask
public import ThermalCrystals.Ground.ShellCutoffDerivatives
public import ThermalCrystals.Ground.ColumnChartGradient
public import Mathlib.Analysis.Calculus.SmoothSeries
public import ThermalCrystals.CellMeasure
public import ThermalCrystals.Ground.TransportKinetic

/-!
# Functions of the displacement from a point, counts, and Fourier series on the cell

A function of the displacement that is constant outside a ball that fits in the torus is locally a
translate of itself also across the boundary of the fundamental region. A function on the cell
with values in a Hilbert space whose Fourier coefficients are absolutely summable is almost
everywhere the sum of its Fourier series.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier Transport

/-! ## Functions of the displacement from a point -/


theorem partialDeriv_contDiff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (j : Fin 3) {F : Phys → H} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (partialDeriv j F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem partialDeriv_eq_zero_of_const {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (j : Fin 3) {F : Phys → H} (hF : ContDiff ℝ ∞ F) {R_out : ℝ} {c₀ : H}
    (hconst : ∀ u : Phys, R_out ≤ ‖u‖ → F u = c₀) :
    ∀ u : Phys, R_out ≤ ‖u‖ → partialDeriv j F u = 0 := by
  have hopen : ∀ u : Phys, R_out < ‖u‖ → partialDeriv j F u = 0 := by
    intro u hu
    have hev : F =ᶠ[𝓝 u] fun _ => c₀ :=
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hu)
        fun w hw => hconst w (le_of_lt hw)
    unfold partialDeriv
    rw [hev.fderiv_eq, fderiv_const_apply]
    simp
  have hcont : Continuous (partialDeriv j F) := (partialDeriv_contDiff j hF).continuous
  intro u hu
  rcases lt_or_eq_of_le hu with hlt | heq
  · exact hopen u hlt
  · by_cases hu0 : u = 0
    · subst hu0
      have hR0 : R_out ≤ 0 := by simpa using hu
      have hall : F = fun _ => c₀ := funext fun w => hconst w (hR0.trans (norm_nonneg w))
      unfold partialDeriv
      rw [hall, fderiv_const_apply]
      simp
    · have htend : Tendsto (fun n : ℕ => ((1 : ℝ) + ((n : ℝ) + 1)⁻¹) • u) atTop (𝓝 u) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 ((1 : ℝ) + 0)) :=
          tendsto_const_nhds.add
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at h1
        simpa using h1.smul_const u
      have hseq_zero : ∀ n : ℕ, partialDeriv j F (((1 : ℝ) + ((n : ℝ) + 1)⁻¹) • u) = 0 := by
        intro n
        apply hopen
        have hpos : 0 < (1 : ℝ) + ((n : ℝ) + 1)⁻¹ := by positivity
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        rw [norm_smul, Real.norm_of_nonneg hpos.le, ← heq]
        have hgt : 1 < (1 : ℝ) + ((n : ℝ) + 1)⁻¹ := by
          have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith
        nlinarith
      exact tendsto_nhds_unique ((hcont.tendsto u).comp htend)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hseq_zero n).symm))

/-- If `μ` is constant outside the closed ball of radius `R_out ≤ ρ`, and the ball of radius `ρ`
embeds in the torus, then near every `y₀` the function `μ` of the reduced displacement from `c`
agrees with a translate of `μ`. -/
theorem chartPoint_lift_eventuallyEq {E : Type*} {S : Lattice} {ρ R_out : ℝ}
    (hρ : 0 < ρ) (hR : R_out ≤ ρ) (hFit : ChartFits S ρ) (c : Phys)
    {μ : Phys → E} {c₀ : E} (hconst : ∀ u : Phys, R_out ≤ ‖u‖ → μ u = c₀)
    (y₀ : Phys) :
    (fun y : Phys => μ (chartPoint S c (reducePosition S y) - c)) =ᶠ[𝓝 y₀]
      fun y : Phys => μ ((chartPoint S c (reducePosition S y₀) - c) + (y - y₀)) := by
  let x₀ := chartPoint S c (reducePosition S y₀)
  let u₀ := x₀ - c
  rcases lt_or_ge ‖u₀‖ (3 * ρ / 2) with hclose | hfar
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hρ))] with y hy
    have hy_norm : ‖y - y₀‖ < ρ / 2 := by simpa [mem_ball, dist_eq_norm] using hy
    let x := x₀ + (y - y₀)
    have hcell_x : reducePosition S x = reducePosition S y := by
      have hsub : y - y₀ = (-y₀) + y := by abel
      have hx_eq : x = (x₀ + (-y₀)) + y := by dsimp [x]; abel
      rw [hx_eq, reducePosition_add, reducePosition_add]
      have hx₀ : reducePosition S x₀ = reducePosition S y₀ := reducePosition_chartPoint S c (reducePosition S y₀)
      have hneg : reducePosition S (-y₀) = -reducePosition S y₀ := by
        have h0 : reducePosition S (y₀ + (-y₀)) = reducePosition S 0 := by simp
        rw [reducePosition_add] at h0
        have hc0 : reducePosition S 0 = 0 := greenProjection_zero S
        rw [hc0] at h0
        exact eq_neg_of_add_eq_zero_right h0
      rw [hx₀, hneg, add_neg_cancel, zero_add]
    have hx_dist : ‖x - c‖ ≤ 2 * ρ := by
      have h1 : x - c = u₀ + (y - y₀) := by dsimp [x, u₀]; abel
      rw [h1]
      calc
        ‖u₀ + (y - y₀)‖ ≤ ‖u₀‖ + ‖y - y₀‖ := norm_add_le _ _
        _ ≤ 2 * ρ := by linarith
    have hcp : chartPoint S c (reducePosition S y) = x := by
      rw [← hcell_x]
      exact chartPoint_reducePosition_of_le_two_mul hFit hx_dist
    change μ (chartPoint S c (reducePosition S y) - c) = μ (u₀ + (y - y₀))
    rw [hcp]
    have h1 : x - c = u₀ + (y - y₀) := by dsimp [x, u₀]; abel
    rw [h1]
  · have hθ₀_not : reducePosition S y₀ ∉ torusBall S c R_out := by
      rw [mem_radialCoreBall_iff_chartPoint hFit hR c (reducePosition S y₀)]
      change ¬ (‖u₀‖ ≤ R_out)
      linarith
    have hopen_out : IsOpen ((reducePosition S) ⁻¹' (torusBall S c R_out)ᶜ) :=
      (isClosed_radialCoreBall S c R_out).isOpen_compl.preimage (continuous_reducePosition S)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < ρ / 4)),
      hopen_out.mem_nhds hθ₀_not] with y hy_ball hy_out
    have hy_norm : ‖y - y₀‖ < ρ / 4 := by simpa [mem_ball, dist_eq_norm] using hy_ball
    have hL : R_out ≤ ‖chartPoint S c (reducePosition S y) - c‖ := by
      have hnot : ¬ (‖chartPoint S c (reducePosition S y) - c‖ ≤ R_out) := by
        rw [← mem_radialCoreBall_iff_chartPoint hFit hR c (reducePosition S y)]
        exact hy_out
      linarith
    have hR_ge : R_out ≤ ‖u₀ + (y - y₀)‖ := by
      have htri : ‖u₀‖ ≤ ‖u₀ + (y - y₀)‖ + ‖y - y₀‖ := by
        calc
          ‖u₀‖ = ‖(u₀ + (y - y₀)) - (y - y₀)‖ := by abel_nf
          _ ≤ ‖u₀ + (y - y₀)‖ + ‖y - y₀‖ := norm_sub_le _ _
      linarith
    change μ (chartPoint S c (reducePosition S y) - c) = μ (u₀ + (y - y₀))
    rw [hconst _ hL, hconst _ hR_ge]

/-! ## Configurations without a spectator in a set -/

/-! ## Fourier series on the cell -/

/-- The Fourier coefficients of a function on the cell with values in a normed space, with respect
to the normalized measure. -/
def cellFourierCoeff {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (G : Cell → Q) (m : Fin 3 → ℤ) : Q :=
  ∫ θ, UnitAddTorus.mFourier (-m) θ • G θ ∂μcell

/-- A square integrable function on the cell with absolutely summable Fourier coefficients is the
sum of its Fourier series almost everywhere. -/
theorem ae_eq_fourierSeries {φ : Cell → ℂ} (hφ : MemLp φ 2 μcell)
    (hc : Summable fun k => ‖coeff φ k‖) :
    φ =ᵐ[μcell] fun θ => ∑' k, coeff φ k * UnitAddTorus.mFourier k θ := by
  let _ : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  obtain ⟨hcont, hcoeff⟩ := continuous_fourierSeries hc
  have hF2 : MemLp (fun θ => ∑' k, coeff φ k * UnitAddTorus.mFourier k θ) 2 μcell :=
    (hcont.memLp_top_of_hasCompactSupport (.of_compactSpace _) μcell).mono_exponent le_top
  let R : Lp ℂ 2 μcell := hφ.toLp φ
  let G : Lp ℂ 2 μcell := hF2.toLp _
  have hRG : R = G := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext k
    rw [← coeff_coeFn_eq_repr R k, ← coeff_coeFn_eq_repr G k]
    calc
      coeff (R : Cell → ℂ) k = coeff φ k := coeff_congr_ae hφ.coeFn_toLp k
      _ = coeff (fun θ => ∑' k, coeff φ k * UnitAddTorus.mFourier k θ) k := (hcoeff k).symm
      _ = coeff (G : Cell → ℂ) k := coeff_congr_ae hF2.coeFn_toLp.symm k
  have hRGae : (R : Cell → ℂ) =ᵐ[μcell] (G : Cell → ℂ) := by rw [hRG]
  exact hφ.coeFn_toLp.symm.trans (hRGae.trans hF2.coeFn_toLp)

/-- **Fourier inversion for vector-valued functions.** If `G` is square integrable and its Fourier
coefficients are absolutely summable, then `G` is the sum of its Fourier series almost everywhere.
The values are in a space with an injective bounded linear map into a separable Hilbert space. -/
theorem ae_eq_spectatorPointValue_of_injective_map
    {Q H : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (ι : Q →L[ℂ] H) (hι_inj : Function.Injective ι)
    (S : Lattice) {G : Cell → Q} (hG : MemLp G 2 (cellMeasure S))
    (hz : Summable fun m : Fin 3 → ℤ => ‖cellFourierCoeff G m‖) :
    ∀ᵐ θ ∂cellMeasure S, G θ = spectatorPointValue (cellFourierCoeff G) θ := by
  let _ : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have hGμ : MemLp G 2 μcell := memLp_μcell_of_cellMeasure hG
  have hG_int : Integrable G μcell := hGμ.integrable one_le_two
  have hHGμ : MemLp (fun θ => ι (G θ)) 2 μcell := ι.comp_memLp' hGμ
  have hm_int : ∀ m : Fin 3 → ℤ,
      Integrable (fun θ => UnitAddTorus.mFourier (-m) θ • G θ) μcell := fun m =>
    hG_int.norm.mono'
      ((UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable.smul hGμ.aestronglyMeasurable)
      (Eventually.of_forall fun θ => by rw [norm_smul, norm_mFourier_apply, one_mul])
  have hι_coeff : ∀ m : Fin 3 → ℤ,
      cellFourierCoeff (fun θ => ι (G θ)) m = ι (cellFourierCoeff G m) := by
    intro m
    unfold cellFourierCoeff
    rw [← ι.integral_comp_comm (hm_int m)]
    exact integral_congr_ae (Eventually.of_forall fun θ => (map_smul ι _ _).symm)
  have hHM_int : ∀ m : Fin 3 → ℤ,
      Integrable (fun θ => UnitAddTorus.mFourier (-m) θ • ι (G θ)) μcell := fun m =>
    (ι.integrable_comp (hm_int m)).congr (Eventually.of_forall fun θ => map_smul ι _ _)
  have hcoef : ∀ (h : H) (m : Fin 3 → ℤ),
      coeff (fun θ => inner ℂ h (ι (G θ))) m = inner ℂ h (ι (cellFourierCoeff G m)) := by
    intro h m
    rw [← hι_coeff m]
    unfold cellFourierCoeff coeff
    have hcomm := (innerSL ℂ h).integral_comp_comm (hHM_int m)
    simpa only [innerSL_apply_apply, inner_smul_right] using hcomm
  have hsum_h : ∀ h : H,
      Summable fun m : Fin 3 → ℤ => ‖coeff (fun θ => inner ℂ h (ι (G θ))) m‖ := by
    intro h
    simp_rw [hcoef]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => ?_) (hz.mul_left (‖h‖ * ‖ι‖))
    calc
      ‖inner ℂ h (ι (cellFourierCoeff G m))‖ ≤ ‖h‖ * ‖ι (cellFourierCoeff G m)‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖h‖ * (‖ι‖ * ‖cellFourierCoeff G m‖) :=
        mul_le_mul_of_nonneg_left (ι.le_opNorm _) (norm_nonneg _)
      _ = (‖h‖ * ‖ι‖) * ‖cellFourierCoeff G m‖ := by ring
  have hval_h : ∀ (h : H) (θ : Cell),
      inner ℂ h (ι (spectatorPointValue (cellFourierCoeff G) θ)) =
        ∑' m : Fin 3 → ℤ, inner ℂ h (ι (cellFourierCoeff G m)) * UnitAddTorus.mFourier m θ := by
    intro h θ
    have hs : Summable fun m => UnitAddTorus.mFourier m θ • cellFourierCoeff G m :=
      Summable.of_norm (by simpa only [norm_smul, norm_mFourier_apply, one_mul] using hz)
    unfold spectatorPointValue
    rw [ι.map_tsum hs, ← innerSL_apply_apply (𝕜 := ℂ),
      (innerSL ℂ h).map_tsum (hs.mapL ι)]
    refine tsum_congr fun m => ?_
    rw [innerSL_apply_apply, map_smul, inner_smul_right, mul_comm]
  have hae_h : ∀ h : H,
      (fun θ => inner ℂ h (ι (G θ) - ι (spectatorPointValue (cellFourierCoeff G) θ))) =ᵐ[μcell] 0 := by
    intro h
    filter_upwards [ae_eq_fourierSeries (hHGμ.const_inner h) (hsum_h h)] with θ hθ
    rw [inner_sub_right, hθ, hval_h]
    simp [hcoef]
  have hzero := ae_eq_zero_of_forall_inner (𝕜 := ℂ) hae_h
  have hμ : ∀ᵐ θ ∂μcell, G θ = spectatorPointValue (cellFourierCoeff G) θ := by
    filter_upwards [hzero] with θ hθ
    exact hι_inj (sub_eq_zero.mp hθ)
  exact Measure.ae_smul_measure hμ _

end ThermalCrystals.Ground.FieldWeightedJets

