module

public import ThermalCrystals.Ground.LocalJet

/-! # Hardy's inequality in three coordinates

For a square-integrable column on `ℝⁿ` with square-integrable derivatives along three distinct
coordinates, the column divided by the distance to the origin in those coordinates is square
integrable, with the three-dimensional Hardy constant `4`.

The proof integrates by parts against the truncated field `z_k / (|z|² + τ²)`, whose divergence is
at least `1 / (|z|² + τ²)`, and lets `τ → 0`.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Integration by parts for `‖u‖²` against a bounded scalar weight with a bounded derivative
along one coordinate. -/
private theorem weighted_parts {j : Fin n} {u d : Column n H} (hd : HasCoordinateDerivative j u d)
    {V dV : Euclid n → ℝ} (hV : Continuous V) {B B' : ℝ}
    (bound : ∀ z, |V z| ≤ B) (bound' : ∀ z, |dV z| ≤ B')
    (line : ∀ z, HasDerivAt (fun t : ℝ => V (z + t • EuclideanSpace.single j (1 : ℝ))) (dV z) 0) :
    ∫ z, dV z * ‖u z‖ ^ 2 = -(2 * ∫ z, V z * ⟪u z, d z⟫_ℝ) := by
  set e : Euclid n := EuclideanSpace.single j (1 : ℝ) with he
  have B0 : 0 ≤ B := (abs_nonneg _).trans (bound 0)
  have mem (f : Column n H) : MemLp (fun z => V z • f z) 2 volume := by
    refine (Lp.memLp f).of_le_mul (c := B) (hV.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (bound z) (norm_nonneg _)
  let w (h : ℝ) : Column n H := (mem (translate (h • e) u + u)).toLp _
  let w₀ : Column n H := (mem (u + u)).toLp _
  have w_lim : Tendsto w (𝓝[≠] 0) (𝓝 w₀) := by
    have shift : Tendsto (fun h : ℝ => translate (h • e) u) (𝓝[≠] 0) (𝓝 u) := by
      have c : Continuous fun h : ℝ => translate (h • e) u :=
        (translate_continuous u).comp (continuous_id.smul continuous_const)
      simpa only [zero_smul, translate_zero] using
        (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun h => B * ‖translate (h • e) u - u‖) (fun h => ?_) ?_)
    · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (w h) w₀, (mem (translate (h • e) u + u)).coeFn_toLp,
        (mem (u + u)).coeFn_toLp, Lp.coeFn_add (translate (h • e) u) u, Lp.coeFn_add u u,
        Lp.coeFn_sub (translate (h • e) u) u] with z h1 h2 h3 h4 h5 h6
      have eq : (w h - w₀ : Column n H) z = V z • (translate (h • e) u - u : Column n H) z := by
        rw [h1, Pi.sub_apply, h2, h3, h4, h5, h6]
        simp only [Pi.add_apply, Pi.sub_apply, ← smul_sub, add_sub_add_right_eq_sub]
      rw [eq, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (bound z) (norm_nonneg _)
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp shift).const_mul B
  have left : Tendsto (fun h => ⟪coordinateDifference j h u, w h⟫_ℝ) (𝓝[≠] 0) (𝓝 ⟪d, w₀⟫_ℝ) :=
    Tendsto.inner hd w_lim
  have value : ⟪d, w₀⟫_ℝ = 2 * ∫ z, V z * ⟪u z, d z⟫_ℝ := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(mem (u + u)).coeFn_toLp, Lp.coeFn_add u u] with z h1 h2
    change ⟪d z, (w₀ : Column n H) z⟫_ℝ = _
    rw [h1, h2, Pi.add_apply, real_inner_smul_right, inner_add_right, real_inner_comm (u z)]
    ring
  have square : Integrable (fun z => ‖u z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have weighted {W : Euclid n → ℝ} (hW : Continuous W) {M : ℝ} (hM : ∀ z, |W z| ≤ M)
      {f : Euclid n → ℝ} (hf : Integrable f volume) : Integrable (fun z => W z * f z) volume :=
    hf.bdd_mul hW.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hM z)
  have quotient (h : ℝ) : ⟪coordinateDifference j h u, w h⟫_ℝ =
      ∫ z, h⁻¹ * (V (z - h • e) - V z) * ‖u z‖ ^ 2 := by
    have shifted : Integrable (fun z => V z * ‖u (z + h • e)‖ ^ 2) volume :=
      weighted hV bound (square.comp_add_right (h • e))
    have moved : Integrable (fun z => V (z - h • e) * ‖u z‖ ^ 2) volume :=
      weighted (hV.comp (continuous_id.sub continuous_const)) (fun z => bound _) square
    have change_variables : ∫ z, V (z - h • e) * ‖u z‖ ^ 2 = ∫ z, V z * ‖u (z + h • e)‖ ^ 2 := by
      rw [← integral_add_right_eq_self (fun z => V (z - h • e) * ‖u z‖ ^ 2) (h • e)]
      simp only [add_sub_cancel_right]
    have inner_eq : ⟪coordinateDifference j h u, w h⟫_ℝ =
        ∫ z, h⁻¹ * (V z * ‖u (z + h • e)‖ ^ 2 - V z * ‖u z‖ ^ 2) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      rw [coordinateDifference_apply]
      filter_upwards [(mem (translate (h • e) u + u)).coeFn_toLp,
        Lp.coeFn_add (translate (h • e) u) u, translate_ae (h • e) u,
        Lp.coeFn_smul h⁻¹ (translate (h • e) u - u), Lp.coeFn_sub (translate (h • e) u) u]
        with z h1 h2 h3 h4 h5
      change ⟪(h⁻¹ • (translate (h • e) u - u) : Column n H) z, (w h : Column n H) z⟫_ℝ = _
      rw [h1, h2, h4, Pi.smul_apply, h5, Pi.add_apply, Pi.sub_apply, h3, real_inner_smul_left,
        real_inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (u (z + h • e))]
      ring
    have split : ∫ z, h⁻¹ * (V (z - h • e) - V z) * ‖u z‖ ^ 2 =
        h⁻¹ * ((∫ z, V (z - h • e) * ‖u z‖ ^ 2) - ∫ z, V z * ‖u z‖ ^ 2) := by
      rw [← integral_sub moved (weighted hV bound square), ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [inner_eq, split, change_variables, integral_const_mul,
      integral_sub shifted (weighted hV bound square)]
  have right : Tendsto (fun h : ℝ => ∫ z, h⁻¹ * (V (z - h • e) - V z) * ‖u z‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (∫ z, -dV z * ‖u z‖ ^ 2)) := by
    have derivative (z : Euclid n) (t : ℝ) :
        HasDerivAt (fun s : ℝ => V (z + s • e)) (dV (z + t • e)) t := by
      have h0 : HasDerivAt (fun s : ℝ => V (z + t • e + s • e)) (dV (z + t • e)) (t - t) := by
        rw [sub_self]; exact line _
      have := h0.comp_sub_const t t
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      change V (z + s • e) = V (z + t • e + (s - t) • e)
      rw [add_assoc, ← add_smul, add_sub_cancel]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => B' * ‖u z‖ ^ 2)
      (Eventually.of_forall fun h => ?_) (Eventually.of_forall fun h => ?_)
      (square.const_mul B') (Eventually.of_forall fun z => ?_)
    · exact ((continuous_const.mul ((hV.comp (continuous_id.sub continuous_const)).sub
        hV)).aestronglyMeasurable).mul square.aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      have mean : ‖V (z + (-h) • e) - V (z + (0 : ℝ) • e)‖ ≤ B' * ‖-h - 0‖ :=
        convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s : ℝ => V (z + s • e)) (f' := fun s => dV (z + s • e))
          (fun s _ => (derivative z s).hasDerivWithinAt)
          (fun s _ => by rw [Real.norm_eq_abs]; exact bound' _) (mem_univ 0) (mem_univ (-h))
      rw [neg_smul, ← sub_eq_add_neg, zero_smul, add_zero, sub_zero, norm_neg] at mean
      rw [norm_mul, norm_mul, norm_inv, Real.norm_of_nonneg (sq_nonneg ‖u z‖)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rcases eq_or_ne h 0 with rfl | ne
      · simpa using (abs_nonneg _).trans (bound' 0)
      · rw [inv_mul_le_iff₀ (norm_pos_iff.mpr ne), mul_comm]
        exact mean
    · refine Tendsto.mul_const _ ?_
      have neg : HasDerivAt (fun h : ℝ => V (z + (-h) • e)) (-dV z) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => V (z + s • e)) (dV z) (-0) := by
          rw [neg_zero]; exact line z
        have h1 := h0.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
        rw [mul_neg_one] at h1
        exact h1
      refine neg.tendsto_slope_zero.congr fun h => ?_
      simp only [zero_add, neg_zero, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, smul_eq_mul]
  have limit := tendsto_nhds_unique (left.congr quotient) right
  rw [value] at limit
  simp only [neg_mul, integral_neg] at limit
  linarith

/-- **Hardy's inequality in three of the coordinates.** If `u` has square-integrable derivatives
`d k` along the coordinates `ι k`, `k = 1, 2, 3`, and `r` is the distance to the origin in these
coordinates, then `‖u / r‖² ≤ 4 Σ_k ‖d k‖²`. -/
theorem coordinate_hardy {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ι : Fin 3 ↪ Fin n) {u : Column n H} {d : Fin 3 → Column n H}
    (hd : ∀ k, HasCoordinateDerivative (ι k) u (d k)) :
    MemLp (fun z => (Real.sqrt (∑ k, z (ι k) ^ 2))⁻¹ • u z) 2 volume ∧
      ‖jetColumn (fun z => (Real.sqrt (∑ k, z (ι k) ^ 2))⁻¹ • u z)‖ ^ 2 ≤ 4 * ∑ k, ‖d k‖ ^ 2 := by
  set r : Euclid n → ℝ := fun z => ∑ k, z (ι k) ^ 2 with hr
  have r0 (z : Euclid n) : 0 ≤ r z := Finset.sum_nonneg fun k _ => sq_nonneg _
  have r_cont : Continuous r := by
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι k)).continuous).pow 2
  have square (f : Column n H) : Integrable (fun z => ‖f z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have norm_square (f : Column n H) : ∫ z, ‖f z‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  set D : ℝ := ∑ k, ‖d k‖ ^ 2 with hD
  -- the truncated estimate
  have truncated (τ : ℝ) (hτ : 0 < τ) :
      Integrable (fun z => (r z + τ ^ 2)⁻¹ * ‖u z‖ ^ 2) volume ∧
        ∫ z, (r z + τ ^ 2)⁻¹ * ‖u z‖ ^ 2 ≤ 4 * D := by
    have q_pos (z : Euclid n) : 0 < r z + τ ^ 2 := add_pos_of_nonneg_of_pos (r0 z) (pow_pos hτ 2)
    have q_cont : Continuous fun z => r z + τ ^ 2 := r_cont.add continuous_const
    have inv_le (z : Euclid n) : (r z + τ ^ 2)⁻¹ ≤ (τ ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hτ 2) (le_add_of_nonneg_left (r0 z))
    have weighted {W : Euclid n → ℝ} (hW : Continuous W) {M : ℝ} (hM : ∀ z, |W z| ≤ M)
        {f : Euclid n → ℝ} (hf : Integrable f volume) : Integrable (fun z => W z * f z) volume :=
      hf.bdd_mul hW.aestronglyMeasurable (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hM z)
    have one (k : Fin 3) (z : Euclid n) : z (ι k) ^ 2 ≤ r z :=
      Finset.single_le_sum (f := fun m => z (ι m) ^ 2) (fun m _ => sq_nonneg _) (Finset.mem_univ k)
    set V : Fin 3 → Euclid n → ℝ := fun k z => z (ι k) * (r z + τ ^ 2)⁻¹ with hV
    set dV : Fin 3 → Euclid n → ℝ := fun k z =>
      (r z + τ ^ 2)⁻¹ - 2 * z (ι k) ^ 2 * (r z + τ ^ 2)⁻¹ ^ 2 with hdV
    have coord (k : Fin 3) : Continuous fun z : Euclid n => z (ι k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι k)).continuous
    have inv_cont : Continuous fun z => (r z + τ ^ 2)⁻¹ := q_cont.inv₀ fun z => (q_pos z).ne'
    have V_cont (k : Fin 3) : Continuous (V k) := (coord k).mul inv_cont
    have dV_cont (k : Fin 3) : Continuous (dV k) :=
      inv_cont.sub ((continuous_const.mul ((coord k).pow 2)).mul (inv_cont.pow 2))
    have V_bound (k : Fin 3) (z : Euclid n) : |V k z| ≤ τ⁻¹ := by
      rw [hV]
      dsimp only
      rw [abs_mul, abs_inv, abs_of_pos (q_pos z), ← div_eq_mul_inv, div_le_iff₀ (q_pos z),
        inv_mul_eq_div, le_div_iff₀ hτ]
      nlinarith [sq_nonneg (|z (ι k)| - τ), sq_abs (z (ι k)), one k z, abs_nonneg (z (ι k))]
    have ratio (k : Fin 3) (z : Euclid n) :
        z (ι k) ^ 2 * (r z + τ ^ 2)⁻¹ ^ 2 ≤ (r z + τ ^ 2)⁻¹ := by
      have le : z (ι k) ^ 2 ≤ r z + τ ^ 2 := (one k z).trans (le_add_of_nonneg_right (sq_nonneg _))
      calc z (ι k) ^ 2 * (r z + τ ^ 2)⁻¹ ^ 2 ≤ (r z + τ ^ 2) * (r z + τ ^ 2)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_right le (sq_nonneg _)
        _ = (r z + τ ^ 2)⁻¹ := by field_simp [(q_pos z).ne']
    have dV_bound (k : Fin 3) (z : Euclid n) : |dV k z| ≤ 3 * (τ ^ 2)⁻¹ := by
      have a := ratio k z
      have b := inv_le z
      have c : 0 ≤ z (ι k) ^ 2 * (r z + τ ^ 2)⁻¹ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have e : 0 ≤ (r z + τ ^ 2)⁻¹ := inv_nonneg.mpr (q_pos z).le
      rw [hdV]
      dsimp only
      rw [abs_le, mul_assoc]
      constructor <;> linarith
    have line (k : Fin 3) (z : Euclid n) :
        HasDerivAt (fun t : ℝ => V k (z + t • EuclideanSpace.single (ι k) (1 : ℝ))) (dV k z) 0 := by
      have entry (t : ℝ) (m : Fin 3) :
          (z + t • EuclideanSpace.single (ι k) (1 : ℝ) : Euclid n) (ι m) =
            z (ι m) + if m = k then t else 0 := by
        simp [PiLp.single_apply, ι.injective.eq_iff]
      have sum (t : ℝ) : r (z + t • EuclideanSpace.single (ι k) (1 : ℝ)) =
          r z + 2 * z (ι k) * t + t ^ 2 := by
        have term (m : Fin 3) : (z (ι m) + if m = k then t else 0) ^ 2 =
            z (ι m) ^ 2 + if m = k then 2 * z (ι k) * t + t ^ 2 else 0 := by
          split_ifs with h
          · subst h; ring
          · ring
        simp only [hr, entry, term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        ring
      have eq : (fun t : ℝ => V k (z + t • EuclideanSpace.single (ι k) (1 : ℝ))) =
          fun t => (z (ι k) + t) * (r z + 2 * z (ι k) * t + t ^ 2 + τ ^ 2)⁻¹ := by
        funext t
        simp only [hV, sum, entry, ite_true]
      rw [eq]
      have den : HasDerivAt (fun t : ℝ => r z + 2 * z (ι k) * t + t ^ 2 + τ ^ 2)
          (2 * z (ι k)) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * z (ι k))).const_add (r z)).add
          (hasDerivAt_pow 2 (0 : ℝ))).add_const (τ ^ 2)
      have ne : r z + 2 * z (ι k) * 0 + (0 : ℝ) ^ 2 + τ ^ 2 ≠ 0 := by
        simpa using (q_pos z).ne'
      have num : HasDerivAt (fun t : ℝ => z (ι k) + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (z (ι k))
      refine (num.mul (den.fun_inv ne)).congr_deriv ?_
      simp only [hdV, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      field_simp [(q_pos z).ne']
      ring
    have parts (k : Fin 3) : ∫ z, dV k z * ‖u z‖ ^ 2 = -(2 * ∫ z, V k z * ⟪u z, d k z⟫_ℝ) :=
      weighted_parts (hd k) (V_cont k) (V_bound k) (dV_bound k) (line k)
    have I_int : Integrable (fun z => (r z + τ ^ 2)⁻¹ * ‖u z‖ ^ 2) volume :=
      weighted inv_cont (M := (τ ^ 2)⁻¹) (fun z => by
        rw [abs_of_pos (inv_pos.mpr (q_pos z))]; exact inv_le z) (square u)
    have left_int (k : Fin 3) : Integrable (fun z => dV k z * ‖u z‖ ^ 2) volume :=
      weighted (dV_cont k) (dV_bound k) (square u)
    have right_int (k : Fin 3) : Integrable (fun z => V k z * ⟪u z, d k z⟫_ℝ) volume :=
      weighted (V_cont k) (V_bound k) (L2.integrable_inner u (d k))
    have d_int : Integrable (fun z => 2 * ∑ k, ‖d k z‖ ^ 2) volume :=
      (integrable_finsetSum _ fun k _ => square (d k)).const_mul 2
    have lower : ∫ z, (r z + τ ^ 2)⁻¹ * ‖u z‖ ^ 2 ≤ ∫ z, ∑ k, dV k z * ‖u z‖ ^ 2 := by
      refine integral_mono I_int (integrable_finsetSum _ fun k _ => left_int k) fun z => ?_
      dsimp only
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have total : ∑ k, dV k z = 3 * (r z + τ ^ 2)⁻¹ - 2 * r z * (r z + τ ^ 2)⁻¹ ^ 2 := by
        simp only [hdV, hr, Fin.sum_univ_three]
        ring
      have le : r z * (r z + τ ^ 2)⁻¹ ^ 2 ≤ (r z + τ ^ 2)⁻¹ := by
        calc r z * (r z + τ ^ 2)⁻¹ ^ 2 ≤ (r z + τ ^ 2) * (r z + τ ^ 2)⁻¹ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
          _ = (r z + τ ^ 2)⁻¹ := by field_simp [(q_pos z).ne']
      rw [total, mul_assoc]
      linarith
    have upper : ∫ z, -(2 * ∑ k, V k z * ⟪u z, d k z⟫_ℝ) ≤
        ∫ z, ((r z + τ ^ 2)⁻¹ * ‖u z‖ ^ 2 / 2 + 2 * ∑ k, ‖d k z‖ ^ 2) := by
      refine integral_mono ((integrable_finsetSum _ fun k _ => right_int k).const_mul 2).neg
        ((I_int.div_const 2).add d_int) fun z => ?_
      dsimp only
      have each (k : Fin 3) : -(2 * (V k z * ⟪u z, d k z⟫_ℝ)) ≤
          V k z ^ 2 * ‖u z‖ ^ 2 / 2 + 2 * ‖d k z‖ ^ 2 := by
        have cs : |V k z * ⟪u z, d k z⟫_ℝ| ≤ |V k z| * ‖u z‖ * ‖d k z‖ := by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        have := neg_le_of_abs_le cs
        nlinarith [sq_nonneg (|V k z| * ‖u z‖ - 2 * ‖d k z‖), sq_abs (V k z)]
      have squares : ∑ k, V k z ^ 2 ≤ (r z + τ ^ 2)⁻¹ := by
        have eq : ∑ k, V k z ^ 2 = r z * (r z + τ ^ 2)⁻¹ ^ 2 := by
          simp only [hV, mul_pow, ← Finset.sum_mul, hr]
        rw [eq]
        calc r z * (r z + τ ^ 2)⁻¹ ^ 2 ≤ (r z + τ ^ 2) * (r z + τ ^ 2)⁻¹ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
          _ = (r z + τ ^ 2)⁻¹ := by field_simp [(q_pos z).ne']
      calc -(2 * ∑ k, V k z * ⟪u z, d k z⟫_ℝ)
          = ∑ k, -(2 * (V k z * ⟪u z, d k z⟫_ℝ)) := by
            rw [Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ ∑ k, (V k z ^ 2 * ‖u z‖ ^ 2 / 2 + 2 * ‖d k z‖ ^ 2) :=
            Finset.sum_le_sum fun k _ => each k
        _ = (∑ k, V k z ^ 2) * ‖u z‖ ^ 2 / 2 + 2 * ∑ k, ‖d k z‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (r z + τ ^ 2)⁻¹ * ‖u z‖ ^ 2 / 2 + 2 * ∑ k, ‖d k z‖ ^ 2 := by
            gcongr
    have middle : ∫ z, ∑ k, dV k z * ‖u z‖ ^ 2 = ∫ z, -(2 * ∑ k, V k z * ⟪u z, d k z⟫_ℝ) := by
      rw [integral_finsetSum _ fun k _ => left_int k, integral_neg, integral_const_mul,
        integral_finsetSum _ fun k _ => right_int k, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => parts k
    have total : ∫ z, ((r z + τ ^ 2)⁻¹ * ‖u z‖ ^ 2 / 2 + 2 * ∑ k, ‖d k z‖ ^ 2) =
        (∫ z, (r z + τ ^ 2)⁻¹ * ‖u z‖ ^ 2) / 2 + 2 * D := by
      rw [integral_add (I_int.div_const 2) d_int, integral_div, integral_const_mul,
        integral_finsetSum _ fun k _ => square (d k)]
      simp only [norm_square, hD]
    refine ⟨I_int, ?_⟩
    have := lower.trans (middle.le.trans (upper.trans total.le))
    linarith
  -- remove the truncation
  set f : Euclid n → H := fun z => (Real.sqrt (r z))⁻¹ • u z with hf
  have f_meas : AEStronglyMeasurable f volume :=
    (r_cont.measurable.sqrt.inv.aestronglyMeasurable).smul (Lp.aestronglyMeasurable u)
  have f_norm (z : Euclid n) : ‖f z‖ ^ 2 = (r z)⁻¹ * ‖u z‖ ^ 2 := by
    rw [hf]
    dsimp only
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (r0 z)]
  set τ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hτ
  have τ_pos (m : ℕ) : 0 < τ m := Nat.one_div_pos_of_nat
  have bound : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ≤ ENNReal.ofReal (4 * D) := by
    set g : ℕ → Euclid n → ℝ≥0∞ := fun m z =>
      ENNReal.ofReal ((r z + τ m ^ 2)⁻¹ * ‖u z‖ ^ 2) with hg
    have g_meas (m : ℕ) : AEMeasurable (g m) volume :=
      ((truncated (τ m) (τ_pos m)).1.aemeasurable).ennreal_ofReal
    have g_le (m : ℕ) : ∫⁻ z, g m z ≤ ENNReal.ofReal (4 * D) := by
      have t := truncated (τ m) (τ_pos m)
      rw [hg]
      dsimp only
      rw [← ofReal_integral_eq_lintegral_ofReal t.1 (Eventually.of_forall fun z =>
        mul_nonneg (inv_nonneg.mpr (add_nonneg (r0 z) (sq_nonneg _))) (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal t.2
    have point (z : Euclid n) : ENNReal.ofReal (‖f z‖ ^ 2) ≤ liminf (fun m => g m z) atTop := by
      rcases (r0 z).eq_or_lt with zero | pos
      · rw [f_norm, ← zero, inv_zero, zero_mul, ENNReal.ofReal_zero]
        exact bot_le
      have lim : Tendsto (fun m => g m z) atTop (𝓝 (ENNReal.ofReal (‖f z‖ ^ 2))) := by
        refine ENNReal.tendsto_ofReal ?_
        rw [f_norm]
        have t0 : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have den : Tendsto (fun m => r z + τ m ^ 2) atTop (𝓝 (r z)) := by
          simpa using (t0.pow 2).const_add (r z)
        exact (den.inv₀ pos.ne').mul_const _
      rw [lim.liminf_eq]
    calc ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ≤ ∫⁻ z, liminf (fun m => g m z) atTop :=
          lintegral_mono point
      _ ≤ liminf (fun m => ∫⁻ z, g m z) atTop := lintegral_liminf_le' g_meas
      _ ≤ ENNReal.ofReal (4 * D) :=
          liminf_le_of_frequently_le' (Frequently.of_forall g_le)
  have nonneg : 0 ≤ᵐ[volume] fun z => ‖f z‖ ^ 2 := Eventually.of_forall fun z => sq_nonneg _
  have sq_meas : AEStronglyMeasurable (fun z => ‖f z‖ ^ 2) volume := f_meas.norm.pow 2
  have integrable : Integrable (fun z => ‖f z‖ ^ 2) volume :=
    ⟨sq_meas, (hasFiniteIntegral_iff_ofReal nonneg).mpr (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  have memf : MemLp f 2 volume := (memLp_two_iff_integrable_sq_norm f_meas).mpr integrable
  refine ⟨memf, ?_⟩
  have D0 : 0 ≤ D := Finset.sum_nonneg fun k _ => sq_nonneg _
  have value : ‖jetColumn f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
    rw [← norm_square]
    refine integral_congr_ae ?_
    filter_upwards [jetColumn_ae memf] with z hz
    rw [hz]
  rw [value, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_four D0),
    ofReal_integral_eq_lintegral_ofReal integrable nonneg]
  exact bound

end ThermalCrystals.Ground.LiftRegularity
