import ThermalCrystals.Ground.OneHoleDerivativeReceiverPacket
import ThermalCrystals.Ground.NuclearFormBound

/-! # Uniform cost of the selected electron in a field receiver packet -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private derivativeReceiverProfile from ThermalCrystals.Ground.OneHoleDerivativeReceiverPacket
open private GreenLocalRepresentative.pointwise_scale greenProjection_supercell
  greenProjection_add green_ball_offPole from ThermalCrystals.GreenLocalRepresentative
open private integrableOn_inv_norm_ball ae_ne_zero_phys from ThermalCrystals.Ground.SmearKernel

private theorem receiver_raw_green_near_bound (Λ : Lattice) {r : ℝ} :
    ∃ L₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
      ∀ᵐ x : Phys, ‖x‖ ≤ r →
        |(Λ.supercell l hl).lift E.cell.green x| ≤ 1 / ‖x‖ + C := by
  obtain ⟨G, hG, -, -⟩ := periodicGreen_exists Λ
  obtain ⟨g⟩ := green_local_regular green_euclidean_regularity hG
  let δ := greenInjectivityRadius Λ / 2
  have hrad := (greenInjectivityRadius_spec Λ).1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsδ : δ < greenInjectivityRadius Λ := by dsimp [δ]; linarith
  obtain ⟨C, hC, _, hreg⟩ := g.base_bounds hδ hsδ
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (r / δ)
  refine ⟨L₀, C, hC, fun l hl hL M E => ?_⟩
  let S := Λ.supercell l hl
  obtain ⟨k, hk⟩ := E.exists_greenLocalRepresentative
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlp : (0 : ℝ) < l := by linarith
  have hpos : 0 ≤ (l : ℝ)⁻¹ := inv_nonneg.mpr hlp.le
  have hthreshold : r ≤ δ * l := by
    have h : r / δ ≤ (l : ℝ) := hL₀.trans (by exact_mod_cast hL)
    have := (div_le_iff₀ hδ).mp h
    linarith
  filter_upwards [(quasiMeasurePreserving_greenProjection S).ae E.greenRep_ae_eq,
    ae_ne_zero_phys] with x hx hx0 hxr
  let u := (l : ℝ)⁻¹ • x
  have hu : ‖u‖ = (l : ℝ)⁻¹ * ‖x‖ := by simp [u, norm_smul, Real.norm_of_nonneg hpos]
  have hunz : 0 < ‖u‖ := by rw [hu]; exact mul_pos (inv_pos.mpr hlp) (norm_pos_iff.mpr hx0)
  have huδ : ‖u‖ ≤ δ := by
    rw [hu, ← div_eq_inv_mul]
    apply (div_le_iff₀ hlp).mpr
    exact hxr.trans hthreshold
  have hoff : x ∈ greenOffPole S := by
    change greenProjection S x ≠ 0
    rw [greenProjection_supercell]
    exact green_ball_offPole Λ (mem_ball_zero_iff.mpr (huδ.trans_lt hsδ)) (norm_pos_iff.mp hunz)
  have hval := GreenLocalRepresentative.pointwise_scale hG g l hl E.cell.green_eq k hoff
  have hsing : (l : ℝ)⁻¹ * ‖u‖⁻¹ = ‖x‖⁻¹ := by
    rw [hu]
    field_simp [hlp.ne', (norm_pos_iff.mpr hx0).ne']
  have hcost : (l : ℝ)⁻¹ * C ≤ C :=
    mul_le_of_le_one_left hC (inv_le_one_of_one_le₀ hlr)
  calc
    |S.lift E.cell.green x| = |S.lift k.value x| := by
      change |E.cell.green (greenProjection S x)| = |k.value (greenProjection S x)|
      rw [hk, hx]
    _ = |(l : ℝ)⁻¹ * Λ.lift g.value u| := by rw [hval]
    _ ≤ (l : ℝ)⁻¹ * (‖u‖⁻¹ + C) := by
      rw [abs_mul, abs_of_nonneg hpos]
      apply mul_le_mul_of_nonneg_left _ hpos
      calc
        |Λ.lift g.value u| ≤ |Λ.lift g.value u - ‖u‖⁻¹| + |‖u‖⁻¹| := by
          simpa [sub_add_cancel] using abs_add_le (Λ.lift g.value u - ‖u‖⁻¹) (‖u‖⁻¹)
        _ ≤ ‖u‖⁻¹ + C := by
          rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          linarith only [hreg u hunz huδ]
    _ ≤ 1 / ‖x‖ + C := by rw [mul_add, hsing, one_div]; exact add_le_add le_rfl hcost

private def receiverNearMajorant (R C : ℝ) (t : Phys) : ℝ :=
  (closedBall (0 : Phys) R).indicator (fun v : Phys => 1 / ‖v‖ + C) t

private theorem receiverNearMajorant_nonneg {R C : ℝ} (hC : 0 ≤ C) (t : Phys) :
    0 ≤ receiverNearMajorant R C t := by
  unfold receiverNearMajorant
  exact indicator_nonneg (fun v _ => add_nonneg (div_nonneg zero_le_one (norm_nonneg v)) hC) t

private theorem receiverNearMajorant_integrable (R C : ℝ) :
    Integrable (receiverNearMajorant R C) := by
  have h : IntegrableOn (fun v : Phys => 1 / ‖v‖) (closedBall (0 : Phys) R) :=
    (integrableOn_inv_norm_ball (R+1)).mono_set (closedBall_subset_ball (by linarith))
  have hc : IntegrableOn (fun _ : Phys => C) (closedBall (0 : Phys) R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  exact (h.add hc).integrable_indicator measurableSet_closedBall

private theorem receiver_selected_integral_bound {b r A C : ℝ} {d g : Phys → ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (q : Phys) (hq : ‖q‖ ≤ r)
    (hdA : ∀ t, |d t| ≤ A) (hds : ∀ t, b < ‖t‖ → d t = 0)
    (hi : Integrable (fun t => d t * g (q+t)))
    (hg : ∀ᵐ t : Phys, ‖t‖ ≤ r+b → |g t| ≤ 1 / ‖t‖ + C) :
    |∫ t, d t * g (q+t)| ≤ A * ∫ t, receiverNearMajorant (r+b) C t := by
  let W := receiverNearMajorant (r+b) C
  have hWi : Integrable W := receiverNearMajorant_integrable (r+b) C
  have hWq : Integrable (fun t => W (q+t)) :=
    (measurePreserving_add_left (volume : Measure Phys) q).integrable_comp_of_integrable hWi
  have hpoint : ∀ᵐ t : Phys, |d t * g (q+t)| ≤ A * W (q+t) := by
    filter_upwards [(measurePreserving_add_left (volume : Measure Phys) q).quasiMeasurePreserving.ae
      hg] with t ht
    by_cases ht' : b < ‖t‖
    · rw [hds t ht', zero_mul, abs_zero]
      exact mul_nonneg hA (receiverNearMajorant_nonneg hC (q+t))
    have hqt : ‖q+t‖ ≤ r+b := (norm_add_le _ _).trans (add_le_add hq (le_of_not_gt ht'))
    rw [abs_mul]
    have hval : W (q+t) = 1 / ‖q+t‖ + C := by
      change receiverNearMajorant (r+b) C (q+t) = _
      rw [receiverNearMajorant, indicator_of_mem (mem_closedBall_zero_iff.mpr hqt)]
    rw [hval]
    exact mul_le_mul (hdA t) (ht hqt) (abs_nonneg _) hA
  calc
    _ ≤ ∫ t, |d t * g (q+t)| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => d t * g (q+t))
    _ ≤ ∫ t, A * W (q+t) := integral_mono_ae hi.abs (hWq.const_mul _) hpoint
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (A * ·) (integral_add_left_eq_self W q)

private theorem receiver_green_translate_integrable {S : Lattice} {G : Cell → ℝ}
    (hG : Integrable G μcell) (q : Phys) : LocallyIntegrable (fun t => S.lift G (q+t)) volume := by
  let θ := greenProjection S q
  have h : LocallyIntegrable (S.lift (fun t => G (θ+t))) volume :=
    locallyIntegrable_lift_of_cell S ((hG.comp_add_left θ).smul_measure ENNReal.ofReal_ne_top)
  convert h using 1
  funext t
  change G (greenProjection S (q+t)) = G (θ + greenProjection S t)
  rw [greenProjection_add]

/-- The selected electron contributes a uniformly bounded component when
the tag lies within the fixed physical cutoff around the observation centre.
Only the derivative of the smooth smear multiplies the locally integrable
Green singularity. -/
theorem receiver_selectedElectron_field_bound {Λ : Lattice} (η : NeutralSmear)
    {b : ℝ} (hη : GreenSmear b η.profile) (r : ℝ) :
    ∃ L₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl), ∀ y z : Phys, ‖z - y‖ ≤ r →
      ∀ u : Phys, ‖u‖ ≤ 1 →
        let S := Λ.supercell l hl;
        |⟪neutralField S E.cell.green η [((-1 : ℝ), greenProjection S y)]
          (greenProjection S z), u⟫_ℝ| ≤ C := by
  let R := r+b
  obtain ⟨L₀, C, hC, hraw⟩ := receiver_raw_green_near_bound Λ (r := R)
  have hc := hη.hasCompactSupport'
  have hd := hη.smooth.continuous_fderiv (by simp)
  obtain ⟨A, hA, hD⟩ := derivativeReceiverProfile hη
  let W := receiverNearMajorant R C
  have hW0 (t : Phys) : 0 ≤ W t := receiverNearMajorant_nonneg hC t
  refine ⟨L₀, A * (∫ t, W t), mul_nonneg hA (integral_nonneg hW0), ?_⟩
  intro l hl hL M E y z hyz u hu S
  let q := z - y
  let d (t : Phys) := fderiv ℝ η.profile t u
  have hcont : Continuous d := (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp hd
  have hdi := receiver_green_translate_integrable (S := S) E.cell.green_eq.1 q
  have hint : Integrable (fun t => d t * S.lift E.cell.green (q+t)) := by
    have h := hdi.integrable_smul_left_of_hasCompactSupport (𝕜 := ℝ) (g := d)
      hcont (hc.fderiv_apply ℝ u)
    simpa only [smul_eq_mul] using h
  obtain ⟨_, hdA, hds, _⟩ := hD u hu
  have hpair := receiver_derivative_greenPairing_eq_electron S E.cell.green_eq η hη z y u
  have heq := congrArg (fun v : ℝ => |v|) hpair
  rw [abs_neg] at heq
  have hbound := receiver_selected_integral_bound (b := b) (r := r) (A := A) (C := C)
    (d := d) (g := S.lift E.cell.green) hA hC q hyz hdA hds hint (hraw l hl hL E)
  exact heq.symm.le.trans hbound

end ThermalCrystals.Ground
