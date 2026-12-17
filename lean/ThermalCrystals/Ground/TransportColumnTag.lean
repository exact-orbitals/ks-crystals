import ThermalCrystals.Ground.TransportColumnBase

/-!
# Local neutrality and the tag term for columns

Two nodes of the signed transport assembly ("S3b-b" and "S3b-c").

* `column_local_neutrality` (S3b-c, (C3)–(C4) for columns): `local_neutrality_of_margin_budgets`
  applied to the configuration law `tagConfigLaw` of a normalized column with the tag reinserted
  at the centre, for the profile `ψ = cutoff²`. The tag contributes at most `ψ(0) = 1`; the
  spectators are read through a one-body density (`IsColumnDensity`).
* `tag_transport` (S3b-b, the fixed tag term of (C12)): for a column with a hole of radius `b`
  about the tag, the change of the tag–spectator repulsion under the flow of one coefficient
  vector is at most `C t (√(‖v‖² Q) + N/l²)`. A spectator that moves stays at distance at least
  half its initial distance from the tag (`flow_bounds`), so the gradient bound
  (`supercellGreen_fderiv_le`) applies along the segment. The inverse-square weights are summed
  with the count budget: each weight is an average over a ball of centres, bounded by
  `F(u) = K (1 + |u|)⁻²`, and `∫ F(u) N_{B_r(c+u)} du ≤ (s ‖F‖₂² + Q_O / s)/2` for every `s > 0`;
  optimizing in `s` after taking expectations gives `√(‖v‖² Q)`.

`tag_transport` needs the hypothesis `0 ≤ N`: for the zero column with
`N < 0` and `t > 0` the left side vanishes while the right side is negative unless `C = 0`. The
theorem adds `0 ≤ N` after the hypotheses on `t`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator GateKinetic

namespace Transport

open private le_sqrt_of_forall_pos from ThermalCrystals.Ground.LocalNeutrality
open private measurable_taggedCount_center from ThermalCrystals.Ground.MovingSmearField

/-! ## 1. Expectations in a column -/

section Expectation

variable {n : ℕ}

private theorem columnTag_measurable_density (S : Lattice) (v : ColumnSpace S n) :
    Measurable fun p => ‖v p‖ₑ ^ 2 :=
  (Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2

private theorem columnTag_integrable_sq (S : Lattice) (v : ColumnSpace S n) :
    Integrable (fun p => ‖v p‖ ^ 2) (columnMeasure S n) :=
  (Lp.memLp v).integrable_norm_pow two_ne_zero

/-- The squared norm of a column is the total mass of `|v|²`. -/
theorem columnTag_lintegral_norm_sq (S : Lattice) (v : ColumnSpace S n) :
    ∫⁻ p, ‖v p‖ₑ ^ 2 ∂columnMeasure S n = ENNReal.ofReal (‖v‖ ^ 2) := by
  have hnorm : ‖v‖ ^ 2 = ∫ p, ‖v p‖ ^ 2 ∂columnMeasure S n := by
    have h := norm_sq_toLp (Lp.memLp v)
    rwa [Lp.toLp_coeFn] at h
  rw [hnorm, ofReal_integral_eq_lintegral_ofReal (columnTag_integrable_sq S v)
    (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Integrals against the density measure `|v|² d(columnMeasure)`. -/
private theorem columnTag_integral_withDensity (S : Lattice) (v : ColumnSpace S n)
    (g : ColumnIndex n → ℝ) :
    ∫ p, g p ∂(columnMeasure S n).withDensity (fun p => ‖v p‖ₑ ^ 2) =
      ∫ p, g p * ‖v p‖ ^ 2 ∂columnMeasure S n := by
  rw [integral_withDensity_eq_integral_toReal_smul (columnTag_measurable_density S v)
    (ae_of_all _ fun p => ENNReal.pow_lt_top eNorm_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [ENNReal.toReal_pow, toReal_eNorm, smul_eq_mul]
  ring

private theorem columnTag_measurable_join {N : ℕ} (hN : N = n + 1) (z : Cell) :
    Measurable fun p : ColumnIndex n => tagJoin hN ((z, p.2.1), p.2.2) :=
  (tagJoin hN).measurable.comp
    ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

/-- The total mass of `tagConfigLaw` is `‖v‖²`. -/
theorem columnTag_tagConfigLaw_univ {N : ℕ} (S : Lattice) (hN : N = n + 1) (z : Cell)
    (v : ColumnSpace S n) : tagConfigLaw S hN z v univ = ENNReal.ofReal (‖v‖ ^ 2) := by
  unfold tagConfigLaw
  rw [Measure.map_apply (columnTag_measurable_join hN z) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, columnTag_lintegral_norm_sq]

/-- `tagConfigLaw` is a finite measure. -/
instance columnTag_isFiniteMeasure_tagConfigLaw {N : ℕ} (S : Lattice) (hN : N = n + 1)
    (z : Cell) (v : ColumnSpace S n) : IsFiniteMeasure (tagConfigLaw S hN z v) :=
  ⟨by rw [columnTag_tagConfigLaw_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Integrals against `tagConfigLaw` as weighted column integrals. -/
private theorem columnTag_integral_tagConfigLaw {N : ℕ} (S : Lattice) (hN : N = n + 1) (z : Cell)
    (v : ColumnSpace S n) {h : (Fin N → Cell × Fin 2) → ℝ} (hh : Measurable h) :
    ∫ x, h x ∂tagConfigLaw S hN z v =
      ∫ p, h (tagJoin hN ((z, p.2.1), p.2.2)) * ‖v p‖ ^ 2 ∂columnMeasure S n := by
  unfold tagConfigLaw
  rw [integral_map (columnTag_measurable_join hN z).aemeasurable hh.aestronglyMeasurable,
    columnTag_integral_withDensity]

/-- A sum over the particles of a joined configuration: the tag and the spectators. -/
private theorem columnTag_sum_tagJoin {N : ℕ} (hN : N = n + 1) (g : Cell × Fin 2 → ℝ)
    (p : (Cell × Fin 2) × (Fin n → Cell × Fin 2)) :
    ∑ i, g (tagJoin hN p i) = g p.1 + ∑ k, g (p.2 k) := by
  subst hN
  simp [tagJoin_apply, Fin.sum_univ_succ]

end Expectation

/-! ## 2. Local neutrality for columns (S3b-c) -/

section Neutrality

variable {n : ℕ}

/-- The expected cutoff sum of the joined configuration: the tag term plus the one-body density
integral of the spectators. -/
private theorem columnTag_cutoff_split (S : Lattice) {N : ℕ} (hN : N = n + 1) (c : Phys) (D : ℝ)
    (v : ColumnSpace S n) (hv : ‖v‖ = 1) {ρ : Cell → ℝ} (hρ : IsColumnDensity S v ρ) :
    (∫ x, ∑ i, cutoff (D⁻¹ • (chartPoint S c (x i).1 - c)) ^ 2
        ∂tagConfigLaw S hN (cellPoint S c) v) =
      cutoffAt c D (chartPoint S c (cellPoint S c)) ^ 2 +
        ∫ θ, cutoffAt c D (chartPoint S c θ) ^ 2 * ρ θ ∂cellMeasure S := by
  set f : Cell → ℝ := fun θ => cutoffAt c D (chartPoint S c θ) ^ 2 with hf
  have hfm : Measurable f :=
    ((cutoffAt_contDiff c D).continuous.measurable.comp (measurable_chartPoint S c)).pow_const 2
  have hf0 (θ : Cell) : 0 ≤ f θ := sq_nonneg _
  have hf1 (θ : Cell) : f θ ≤ 1 := pow_le_one₀ (cutoffAt_nonneg c D _) (cutoffAt_le_one c D _)
  have hgm : Measurable fun x : Fin N → Cell × Fin 2 => ∑ i, f (x i).1 :=
    Finset.measurable_sum _ fun i _ => hfm.comp (measurable_fst.comp (measurable_pi_apply i))
  have e0 : (fun x : Fin N → Cell × Fin 2 => ∑ i, cutoff (D⁻¹ • (chartPoint S c (x i).1 - c)) ^ 2)
      = fun x => ∑ i, f (x i).1 := rfl
  rw [e0, columnTag_integral_tagConfigLaw S hN _ v hgm,
    hρ.2 f hfm ⟨1, fun θ => by rw [abs_of_nonneg (hf0 θ)]; exact hf1 θ⟩]
  have hpt (p : ColumnIndex n) :
      (∑ i, f (tagJoin hN ((cellPoint S c, p.2.1), p.2.2) i).1) * ‖v p‖ ^ 2 =
        f (cellPoint S c) * ‖v p‖ ^ 2 + (∑ k, f (p.2.2 k).1) * ‖v p‖ ^ 2 := by
    rw [columnTag_sum_tagJoin hN (fun y => f y.1) ((cellPoint S c, p.2.1), p.2.2)]
    ring
  have hsum_m : Measurable fun p : ColumnIndex n => ∑ k, f (p.2.2 k).1 :=
    Finset.measurable_sum _ fun k _ =>
      hfm.comp (measurable_fst.comp ((measurable_pi_apply k).comp
        (measurable_snd.comp measurable_snd)))
  have hint : Integrable (fun p : ColumnIndex n => (∑ k, f (p.2.2 k).1) * ‖v p‖ ^ 2)
      (columnMeasure S n) := by
    refine (columnTag_integrable_sq S v).bdd_mul (c := n)
      hsum_m.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => hf0 _)]
    calc ∑ k, f (p.2.2 k).1 ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ => hf1 _
      _ = n := by simp
  have hnorm : ∫ p, ‖v p‖ ^ 2 ∂columnMeasure S n = 1 := by
    have h1 := norm_sq_toLp (Lp.memLp v)
    rw [Lp.toLp_coeFn, hv, one_pow] at h1
    exact h1.symm
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_add ((columnTag_integrable_sq S v).const_mul _) hint, integral_const_mul, hnorm,
    mul_one]

end Neutrality

/-- **(C3)–(C4) for columns.** `local_neutrality_of_margin_budgets` applied to `tagConfigLaw`
with `ψ = χ²`, read through a one-body density of the normalized column: the tag contributes at
most `sup ψ = 1`. The constant depends only on the motif and the smear. -/
theorem column_local_neutrality {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) (a : ℝ)
    (hη : GreenSmear a η.profile) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ), IsPeriodicGreen (Λ.supercell l hl) G →
    ∀ (c : Phys) (D F N : ℝ) (v : ColumnSpace (Λ.supercell l hl) (spectators M l))
      (ρ : Cell → ℝ), 1 ≤ D → ChartFits (Λ.supercell l hl) (D + a / 2) → 0 ≤ F → 0 ≤ N →
      ‖v‖ = 1 → IsColumnDensity (Λ.supercell l hl) v ρ →
      (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 (2 * D + a))
            (smearChart (Λ.supercell l hl) G η (chargeList M hl x)
              (toCoord (Λ.supercell l hl) c)))
          ∂tagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
            (cellPoint (Λ.supercell l hl) c) v) ≤ ENNReal.ofReal F →
      (∫⁻ x, ENNReal.ofReal (taggedCount (radialCoreBall (Λ.supercell l hl) c (2 * D + a)) x)
          ∂tagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
            (cellPoint (Λ.supercell l hl) c) v) ≤ ENNReal.ofReal N →
      M.q / Λ.vol * (D ^ 3 * ∫ u : Phys, cutoff u ^ 2) -
          C * (Real.sqrt (F * D) + N / D + D ^ 2 + 1) ≤
        ∫ θ, cutoffAt c D (chartPoint (Λ.supercell l hl) c θ) ^ 2 * ρ θ
          ∂cellMeasure (Λ.supercell l hl) := by
  have hψ : ContDiff ℝ 1 fun u : Phys => cutoff u ^ 2 :=
    (cutoff_contDiff.pow 2).of_le (mod_cast le_top)
  have hsupp : ∀ u : Phys, 2 < ‖u‖ → cutoff u ^ 2 = 0 := fun u hu => by
    rw [cutoff_eq_zero hu.le, zero_pow two_ne_zero]
  obtain ⟨C₀, hC₀, hC⟩ := local_neutrality_of_margin_budgets M η hη hψ hsupp
  refine ⟨C₀ + 1, by positivity, fun l hl G hG c D F N v ρ hD hfit hF0 hN0 hv hρ hF hN => ?_⟩
  have hm : (tagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
      (cellPoint (Λ.supercell l hl) c) v).real univ = 1 := by
    rw [Measure.real, columnTag_tagConfigLaw_univ, hv, one_pow,
      ENNReal.toReal_ofReal zero_le_one]
  have h := hC l hl hG _ c D hD hfit hF0 hN0 hF hN
  rw [hm, one_mul, one_mul, one_mul,
    columnTag_cutoff_split (Λ.supercell l hl) (particles_succ M hl) c D v hv hρ] at h
  have hT : cutoffAt c D (chartPoint (Λ.supercell l hl) c (cellPoint (Λ.supercell l hl) c)) ^ 2
      ≤ 1 := pow_le_one₀ (cutoffAt_nonneg c D _) (cutoffAt_le_one c D _)
  have hX : 0 ≤ Real.sqrt (F * D) + N / D + D ^ 2 :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg _) (div_nonneg hN0 (by linarith))) (sq_nonneg _)
  have habs := (abs_le.mp h).1
  have hCX := mul_nonneg hC₀ hX
  linarith

/-! ## 3. The tag term (S3b-b) -/

section TagGeometry

/-- The inverse-square weight `|p|⁻²` of a displacement in the open annulus `b < |p| < R`, and
`0` elsewhere. -/
private def columnTag_weight (b R : ℝ) (p : Phys) : ℝ :=
  {p : Phys | b < ‖p‖ ∧ ‖p‖ < R}.indicator (fun p => ‖p‖⁻¹ ^ 2) p

/-- The radial majorant `K (1 + |u|)⁻²` of the weights over balls of radius `r`. -/
private def columnTag_major (b r : ℝ) (u : Phys) : ℝ :=
  ((1 + r) / b + 1) ^ 2 * ((1 + ‖u‖) ^ 2)⁻¹

private theorem columnTag_measurable_weight (b R : ℝ) : Measurable (columnTag_weight b R) :=
  Measurable.indicator (continuous_norm.measurable.inv.pow_const 2)
    ((measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const))

private theorem columnTag_weight_nonneg (b R : ℝ) (p : Phys) : 0 ≤ columnTag_weight b R p :=
  indicator_nonneg (fun _ _ => sq_nonneg _) p

private theorem columnTag_weight_le {b : ℝ} (hb : 0 < b) (R : ℝ) (p : Phys) :
    columnTag_weight b R p ≤ b⁻¹ ^ 2 := by
  unfold columnTag_weight
  by_cases hp : p ∈ {p : Phys | b < ‖p‖ ∧ ‖p‖ < R}
  · rw [indicator_of_mem hp]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hb hp.1.le) 2
  · rw [indicator_of_notMem hp]
    positivity

private theorem columnTag_major_nonneg (b r : ℝ) (u : Phys) : 0 ≤ columnTag_major b r u := by
  unfold columnTag_major
  positivity

/-- On a ball of radius `r` about a point of the annulus, the majorant dominates the weight. -/
private theorem columnTag_weight_le_major {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (R : ℝ)
    {p u : Phys} (hpu : ‖u - p‖ ≤ r) : columnTag_weight b R p ≤ columnTag_major b r u := by
  by_cases hp : p ∈ {p : Phys | b < ‖p‖ ∧ ‖p‖ < R}
  · unfold columnTag_weight columnTag_major
    rw [indicator_of_mem hp]
    have hp0 : 0 < ‖p‖ := hb.trans hp.1
    have hu : ‖u‖ ≤ ‖p‖ + r := by
      calc ‖u‖ = ‖(u - p) + p‖ := by rw [sub_add_cancel]
        _ ≤ ‖u - p‖ + ‖p‖ := norm_add_le _ _
        _ ≤ ‖p‖ + r := by linarith
    have h2 : 1 + r ≤ (1 + r) / b * ‖p‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]
      exact mul_le_mul_of_nonneg_left hp.1.le (by linarith)
    have h1 : 1 + ‖u‖ ≤ ((1 + r) / b + 1) * ‖p‖ := by nlinarith
    have hK : 0 < (1 + r) / b + 1 := by positivity
    have h3 : (1 + ‖u‖) ^ 2 ≤ ((1 + r) / b + 1) ^ 2 * ‖p‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 2
    calc ‖p‖⁻¹ ^ 2 = ((1 + r) / b + 1) ^ 2 * (((1 + r) / b + 1) ^ 2 * ‖p‖ ^ 2)⁻¹ := by
          field_simp
      _ ≤ ((1 + r) / b + 1) ^ 2 * ((1 + ‖u‖) ^ 2)⁻¹ := by
          gcongr
  · unfold columnTag_weight
    rw [indicator_of_notMem hp]
    exact columnTag_major_nonneg b r u

/-- The square of the majorant is integrable on physical space. -/
private theorem columnTag_integrable_major_sq (b r : ℝ) :
    Integrable (fun u : Phys => columnTag_major b r u ^ 2) volume := by
  have h := integrable_one_add_norm (E := Phys) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine (h.const_mul ((((1 + r) / b + 1) ^ 2) ^ 2)).congr (ae_of_all _ fun u => ?_)
  have hu : 0 < 1 + ‖u‖ := by positivity
  simp only [columnTag_major]
  rw [Real.rpow_neg hu.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- A ball of radius `min r 2 / 2` inside both the ball of radius `R ≥ 2` about the origin and
the ball of radius `r` about a point of the former. -/
private theorem columnTag_exists_ball {r R : ℝ} (hr : 0 < r) (hR : 2 ≤ R) {p : Phys}
    (hp : ‖p‖ ≤ R) :
    ∃ q₀ : Phys, closedBall q₀ (min r 2 / 2) ⊆ closedBall p r ∩ closedBall 0 R := by
  set s := min r 2 with hs
  have hs0 : 0 < s := lt_min hr two_pos
  have hs2 : s ≤ 2 := min_le_right _ _
  have hsr : s ≤ r := min_le_left _ _
  have hR0 : 0 < R := by linarith
  have hlam : s / (2 * R) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hlam0 : 0 ≤ s / (2 * R) := by positivity
  refine ⟨(1 - s / (2 * R)) • p, fun w hw => ?_⟩
  have hw' : ‖w - (1 - s / (2 * R)) • p‖ ≤ s / 2 := mem_closedBall_iff_norm.mp hw
  have hq : ‖(1 - s / (2 * R)) • p‖ ≤ R - s / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (1 - s / (2 * R)) * ‖p‖ ≤ (1 - s / (2 * R)) * R :=
          mul_le_mul_of_nonneg_left hp (by linarith)
      _ = R - s / 2 := by field_simp
  have hqp : ‖(1 - s / (2 * R)) • p - p‖ ≤ s / 2 := by
    have e : (1 - s / (2 * R)) • p - p = (-(s / (2 * R))) • p := by
      rw [sub_smul, one_smul, neg_smul]
      abel
    rw [e, norm_smul, norm_neg, Real.norm_of_nonneg hlam0]
    calc s / (2 * R) * ‖p‖ ≤ s / (2 * R) * R := mul_le_mul_of_nonneg_left hp hlam0
      _ = s / 2 := by field_simp
  refine ⟨mem_closedBall_iff_norm.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
  · calc ‖w - p‖ = ‖(w - (1 - s / (2 * R)) • p) + ((1 - s / (2 * R)) • p - p)‖ := by
          congr 1
          abel
      _ ≤ ‖w - (1 - s / (2 * R)) • p‖ + ‖(1 - s / (2 * R)) • p - p‖ := norm_add_le _ _
      _ ≤ r := by linarith
  · calc ‖w‖ = ‖(w - (1 - s / (2 * R)) • p) + (1 - s / (2 * R)) • p‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖w - (1 - s / (2 * R)) • p‖ + ‖(1 - s / (2 * R)) • p‖ := norm_add_le _ _
      _ ≤ R := by linarith

/-- `F N ≤ (s F² + N²/s)/2` for `s > 0`. -/
private theorem columnTag_mul_le {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    x * y ≤ (s * x ^ 2 + y ^ 2 / s) / 2 := by
  have e : (s * x ^ 2 + y ^ 2 / s) / 2 - x * y = (s * x - y) ^ 2 / (2 * s) := by
    field_simp
    ring
  have h : 0 ≤ (s * x - y) ^ 2 / (2 * s) := by positivity
  linarith

/-- **Averaging over a ball of centres.** For points `P k` and a count function `N(u)` that is at
least the number of points within `r` of `u`, `m Σ_k w(P k) ≤ (s ‖F‖₂² + (∫_{B_R} N²)/s)/2` for
every `s > 0`, with `m` the volume of the ball of radius `min r 2 / 2`, `w` the inverse-square
weight of the annulus `b < |p| < R` and `F` its majorant. -/
private theorem columnTag_average {n : ℕ} {b r R : ℝ} (hb : 0 < b) (hr : 0 < r) (hR : 2 ≤ R)
    (P : Fin n → Phys) (Nc : Phys → ℝ) (hNm : Measurable Nc) (hN0 : ∀ u, 0 ≤ Nc u)
    (hNb : ∀ u, Nc u ≤ n)
    (hcount : ∀ u, ∑ k, (closedBall (P k) r).indicator (fun _ => (1 : ℝ)) u ≤ Nc u)
    {s : ℝ} (hs : 0 < s) :
    volume.real (closedBall (0 : Phys) (min r 2 / 2)) * ∑ k, columnTag_weight b R (P k) ≤
      (s * (∫ u, columnTag_major b r u ^ 2) +
        (∫ u in closedBall (0 : Phys) R, Nc u ^ 2) / s) / 2 := by
  set O := closedBall (0 : Phys) R with hO
  set m := volume.real (closedBall (0 : Phys) (min r 2 / 2)) with hm
  have hOfin : volume O ≠ ⊤ := measure_closedBall_lt_top.ne
  -- one weight is at most the average of the indicator of its ball of centres
  have hone (k : Fin n) : m * columnTag_weight b R (P k) ≤
      ∫ u in O, (closedBall (P k) r).indicator (fun _ => columnTag_weight b R (P k)) u := by
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, Measure.real,
      Measure.restrict_apply measurableSet_closedBall]
    by_cases hk : P k ∈ {p : Phys | b < ‖p‖ ∧ ‖p‖ < R}
    · refine mul_le_mul_of_nonneg_right ?_ (columnTag_weight_nonneg b R _)
      obtain ⟨q₀, hq₀⟩ := columnTag_exists_ball hr hR hk.2.le
      calc m = volume.real (closedBall q₀ (min r 2 / 2)) := by
            rw [hm, Measure.real, Measure.real, Measure.addHaar_closedBall_center volume q₀]
        _ ≤ (volume (closedBall (P k) r ∩ O)).toReal :=
            measureReal_mono hq₀ (measure_ne_top_of_subset inter_subset_right hOfin)
    · have h0 : columnTag_weight b R (P k) = 0 := indicator_of_notMem hk _
      rw [h0, mul_zero, mul_zero]
  have hint (k : Fin n) : IntegrableOn
      (fun u => (closedBall (P k) r).indicator (fun _ => columnTag_weight b R (P k)) u) O :=
    (integrableOn_const hOfin).indicator measurableSet_closedBall
  have hN2 : IntegrableOn (fun u => Nc u ^ 2) O := by
    refine Measure.integrableOn_of_bounded (M := (n : ℝ) ^ 2) hOfin
      (hNm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hN0 u) (hNb u) 2
  have hF2 := columnTag_integrable_major_sq b r
  have hrhs : IntegrableOn (fun u => (s * columnTag_major b r u ^ 2 + Nc u ^ 2 / s) / 2) O :=
    ((hF2.integrableOn.const_mul s).add (hN2.div_const s)).div_const 2
  -- pointwise: the weighted indicators are below the product `F N`
  have hpt (u : Phys) : ∑ k, (closedBall (P k) r).indicator
      (fun _ => columnTag_weight b R (P k)) u ≤
        (s * columnTag_major b r u ^ 2 + Nc u ^ 2 / s) / 2 := by
    calc ∑ k, (closedBall (P k) r).indicator (fun _ => columnTag_weight b R (P k)) u
        ≤ ∑ k, columnTag_major b r u * (closedBall (P k) r).indicator (fun _ => (1 : ℝ)) u := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hu : u ∈ closedBall (P k) r
          · rw [indicator_of_mem hu, indicator_of_mem hu, mul_one]
            exact columnTag_weight_le_major hb hr.le R (mem_closedBall_iff_norm.mp hu)
          · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero]
      _ = columnTag_major b r u * ∑ k, (closedBall (P k) r).indicator (fun _ => (1 : ℝ)) u :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ columnTag_major b r u * Nc u :=
          mul_le_mul_of_nonneg_left (hcount u) (columnTag_major_nonneg b r u)
      _ ≤ _ := columnTag_mul_le hs _ _
  calc m * ∑ k, columnTag_weight b R (P k) = ∑ k, m * columnTag_weight b R (P k) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ k, ∫ u in O, (closedBall (P k) r).indicator (fun _ => columnTag_weight b R (P k)) u :=
        Finset.sum_le_sum fun k _ => hone k
    _ = ∫ u in O, ∑ k, (closedBall (P k) r).indicator
          (fun _ => columnTag_weight b R (P k)) u :=
        (integral_finsetSum _ fun k _ => hint k).symm
    _ ≤ ∫ u in O, (s * columnTag_major b r u ^ 2 + Nc u ^ 2 / s) / 2 :=
        integral_mono (integrable_finsetSum _ fun k _ => hint k) hrhs hpt
    _ = (s * (∫ u in O, columnTag_major b r u ^ 2) + (∫ u in O, Nc u ^ 2) / s) / 2 := by
        rw [integral_div, integral_add (hF2.integrableOn.const_mul s) (hN2.div_const s),
          integral_const_mul, integral_div]
    _ ≤ (s * (∫ u, columnTag_major b r u ^ 2) + (∫ u in O, Nc u ^ 2) / s) / 2 := by
        have h1 := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (s := O) hF2 (ae_of_all _ fun u => sq_nonneg _)) hs.le
        linarith

end TagGeometry

section TagGreen

/-- The supercell lattice vector of zero coefficients is the origin. -/
private theorem columnTag_greenLatticeVector_zero (S : Lattice) : greenLatticeVector S 0 = 0 := by
  have h : (fun i : Fin 3 => (((0 : Fin 3 → ℤ) i : ℤ) : ℝ)) = 0 := by
    funext i
    simp
  rw [greenLatticeVector, h]
  simp [fromCoord]

/-- **Mean value step.** A point `x` at distance `d > 0` from `c` inside the flow ball and a
point `x'` within `δ ≤ d/2` of it, also in the flow ball: if the lifted kernel has the gradient
bound `ρ⁻² + B` at distance `ρ` from the lattice, then
`|g(x' - c) - g(x - c)| ≤ δ (4 d⁻² + B)`. -/
private theorem columnTag_lift_sub_le {S : Lattice} {g : Phys → ℝ} {c x x' : Phys} {D δ B : ℝ}
    (hfit : ChartFits S (3 * D)) (hB : 0 ≤ B)
    (hgrad : ∀ (y : Phys) (ρ : ℝ), 0 < ρ → (∀ n, ρ ≤ ‖y - greenLatticeVector S n‖) →
      DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ ρ⁻¹ ^ 2 + B)
    (hx0 : 0 < ‖x - c‖) (hx : ‖x - c‖ < 2 * D) (hx' : ‖x' - c‖ ≤ 2 * D)
    (hδ : ‖x' - x‖ ≤ δ) (hδx : 2 * δ ≤ ‖x - c‖) :
    |g (x' - c) - g (x - c)| ≤ δ * (4 * ‖x - c‖⁻¹ ^ 2 + B) := by
  set ρ := ‖x - c‖ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hD : 0 < D := by linarith
  have hball : segment ℝ (x - c) (x' - c) ⊆ closedBall 0 (2 * D) :=
    (convex_closedBall 0 (2 * D)).segment_subset (mem_closedBall_zero_iff.mpr hx.le)
      (mem_closedBall_zero_iff.mpr hx')
  have hfar : ∀ u ∈ segment ℝ (x - c) (x' - c), ∀ n, ρ ≤ ‖u - greenLatticeVector S n‖ := by
    intro u hu n
    have hu1 : ‖u - (x - c)‖ ≤ δ := by
      have h := dist_add_dist_of_mem_segment hu
      have e : dist (x - c) (x' - c) = ‖x' - x‖ := by
        rw [dist_eq_norm, norm_sub_rev]
        congr 1
        abel
      rw [e, dist_comm] at h
      rw [← dist_eq_norm]
      linarith [dist_nonneg (x := u) (y := x' - c)]
    have hu2 : ‖u‖ ≤ 2 * D := mem_closedBall_zero_iff.mp (hball hu)
    have hu3 : ρ ≤ ‖u‖ := by
      have h : ‖x - c‖ ≤ ‖u‖ + ‖u - (x - c)‖ := by
        calc ‖x - c‖ = ‖u - (u - (x - c))‖ := by
              congr 1
              abel
          _ ≤ ‖u‖ + ‖u - (x - c)‖ := norm_sub_le _ _
      rw [hρ]
      linarith
    by_cases hn : n = 0
    · rw [hn, columnTag_greenLatticeVector_zero, sub_zero]
      exact hu3
    · have hgap := chartFits_gap S (3 * D) hfit n hn
      have hge : ‖greenLatticeVector S n‖ - ‖u‖ ≤ ‖u - greenLatticeVector S n‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      have hgn : 4 * (3 * D) < ‖greenLatticeVector S n‖ := hgap
      have hρD : ρ < D := by rw [hρ]; linarith
      linarith
  have hdiff : ∀ u ∈ segment ℝ (x - c) (x' - c), DifferentiableAt ℝ g u :=
    fun u hu => (hgrad u ρ hρ0 (hfar u hu)).1
  have hbound : ∀ u ∈ segment ℝ (x - c) (x' - c), ‖fderiv ℝ g u‖ ≤ 4 * ‖x - c‖⁻¹ ^ 2 + B := by
    intro u hu
    have h := (hgrad u ρ hρ0 (hfar u hu)).2
    have e : ρ⁻¹ ^ 2 = 4 * ‖x - c‖⁻¹ ^ 2 := by
      rw [hρ]
      field_simp
      norm_num
    linarith
  have h := (convex_segment (x - c) (x' - c)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [Real.norm_eq_abs, show x' - c - (x - c) = x' - x by abel] at h
  calc |g (x' - c) - g (x - c)| ≤ (4 * ‖x - c‖⁻¹ ^ 2 + B) * ‖x' - x‖ := h
    _ ≤ (4 * ‖x - c‖⁻¹ ^ 2 + B) * δ := mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = δ * (4 * ‖x - c‖⁻¹ ^ 2 + B) := mul_comm _ _

/-- **One spectator.** A spectator outside the hole of radius `b` changes its repulsion from the
tag by at most `δ (4 w + B 1_{B_{2D}})` under a map that moves points by at most `δ ≤ b/2`, fixes
the outside of the flow ball and maps the flow ball into itself, provided the kernel agrees with
its representative at the two differences. -/
private theorem columnTag_spectator_le {S : Lattice} {f G : Cell → ℝ} {c : Phys} {D b δ B : ℝ}
    {φ : Phys → Phys} (hfit : ChartFits S (3 * D)) (hb : 0 < b) (hδ : 0 ≤ δ) (hδb : 2 * δ ≤ b)
    (hB : 0 ≤ B) (hfix : ∀ x, 2 * D ≤ ‖x - c‖ → φ x = x)
    (hmaps : ∀ x, ‖x - c‖ ≤ 2 * D → ‖φ x - c‖ ≤ 2 * D) (hdisp : ∀ x, ‖φ x - x‖ ≤ δ)
    (hgrad : ∀ (y : Phys) (ρ : ℝ), 0 < ρ → (∀ n, ρ ≤ ‖y - greenLatticeVector S n‖) →
      DifferentiableAt ℝ (S.lift f) y ∧ ‖fderiv ℝ (S.lift f) y‖ ≤ ρ⁻¹ ^ 2 + B)
    {y : Cell} (hy : y ∉ radialCoreBall S c b)
    (h1 : G (cellPush S c φ y - cellPoint S c) = f (cellPush S c φ y - cellPoint S c))
    (h2 : G (y - cellPoint S c) = f (y - cellPoint S c)) :
    |G (cellPush S c φ y - cellPoint S c) - G (y - cellPoint S c)| ≤
      δ * (4 * columnTag_weight b (2 * D) (chartPoint S c y - c) +
        B * (radialCoreBall S c (2 * D)).indicator (fun _ => (1 : ℝ)) y) := by
  set x := chartPoint S c y with hxdef
  have hxy : cellPoint S x = y := cellPoint_chartPoint S c y
  have hxb : b < ‖x - c‖ := by
    by_contra hc
    exact hy ⟨x, mem_closedBall_iff_norm.mpr (not_lt.mp hc), hxy⟩
  have hRHS : 0 ≤ δ * (4 * columnTag_weight b (2 * D) (x - c) +
      B * (radialCoreBall S c (2 * D)).indicator (fun _ => (1 : ℝ)) y) :=
    mul_nonneg hδ (add_nonneg (mul_nonneg (by norm_num) (columnTag_weight_nonneg _ _ _))
      (mul_nonneg hB (indicator_nonneg (fun _ _ => zero_le_one) _)))
  rcases le_or_gt (2 * D) ‖x - c‖ with hfar | hnear
  · have e : cellPush S c φ y = y := by
      change cellPoint S (φ x) = y
      rw [hfix x hfar, hxy]
    rw [e, sub_self, abs_zero]
    exact hRHS
  · have e1 : cellPush S c φ y - cellPoint S c = cellPoint S (φ x - c) := by
      rw [cellPoint_sub]
      rfl
    have e2 : y - cellPoint S c = cellPoint S (x - c) := by
      rw [cellPoint_sub, hxy]
    rw [h1, h2, e1, e2]
    change |S.lift f (φ x - c) - S.lift f (x - c)| ≤ _
    have hw : columnTag_weight b (2 * D) (x - c) = ‖x - c‖⁻¹ ^ 2 :=
      indicator_of_mem (show x - c ∈ {p : Phys | b < ‖p‖ ∧ ‖p‖ < 2 * D} from ⟨hxb, hnear⟩) _
    have hi : (radialCoreBall S c (2 * D)).indicator (fun _ => (1 : ℝ)) y = 1 :=
      indicator_of_mem (show y ∈ radialCoreBall S c (2 * D) from
        ⟨x, mem_closedBall_iff_norm.mpr hnear.le, hxy⟩) _
    rw [hw, hi, mul_one]
    exact columnTag_lift_sub_le hfit hB hgrad (hb.trans hxb) hnear (hmaps x hnear.le) (hdisp x)
      (by linarith)

end TagGreen

section TagCore

variable {n : ℕ}

/-- The total mass of `columnLaw` is `‖v‖²`. -/
private theorem columnTag_columnLaw_univ (S : Lattice) (v : ColumnSpace S n) :
    columnLaw S v univ = ENNReal.ofReal (‖v‖ ^ 2) := by
  unfold columnLaw
  rw [Measure.map_apply (f := fun p : ColumnIndex n => p.2.2)
      (measurable_snd.comp measurable_snd) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, columnTag_lintegral_norm_sq]

/-- A weighted column integral of a measurable nonnegative configuration observable is its
expectation under `columnLaw`. -/
private theorem columnTag_integral_columnLaw (S : Lattice) (v : ColumnSpace S n)
    {g : (Fin n → Cell × Fin 2) → ℝ} (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q) :
    ∫ p, g p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n =
      (∫⁻ q, ENNReal.ofReal (g q) ∂columnLaw S v).toReal := by
  rw [← columnTag_integral_withDensity S v (fun p => g p.2.2)]
  have hmap : ∫ q, g q ∂columnLaw S v =
      ∫ p, g p.2.2 ∂(columnMeasure S n).withDensity (fun p => ‖v p‖ₑ ^ 2) :=
    integral_map (measurable_snd.comp measurable_snd).aemeasurable hg.aestronglyMeasurable
  rw [← hmap, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.aestronglyMeasurable]

private theorem columnTag_integral_le (S : Lattice) (v : ColumnSpace S n)
    {g : (Fin n → Cell × Fin 2) → ℝ} (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q) {B : ℝ}
    (hB : 0 ≤ B) (h : ∫⁻ q, ENNReal.ofReal (g q) ∂columnLaw S v ≤ ENNReal.ofReal B) :
    ∫ p, g p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n ≤ B := by
  rw [columnTag_integral_columnLaw S v hg hg0]
  exact ENNReal.toReal_le_of_le_ofReal hB h

private theorem columnTag_measurable_weightSum (S : Lattice) (c : Phys) (b R : ℝ) :
    Measurable fun q : Fin n → Cell × Fin 2 =>
      ∑ k, columnTag_weight b R (chartPoint S c (q k).1 - c) :=
  Finset.measurable_sum _ fun k _ => (columnTag_measurable_weight b R).comp
    (((measurable_chartPoint S c).comp (measurable_fst.comp (measurable_pi_apply k))).sub_const c)

/-- The spectator weights of one configuration against its count budget, for every `s > 0`. -/
private theorem columnTag_weightSum_le (S : Lattice) (c : Phys) {b r D : ℝ} (hb : 0 < b)
    (hr : 0 < r) (hD : 1 ≤ D) (q : Fin n → Cell × Fin 2) {s : ℝ} (hs : 0 < s) :
    volume.real (closedBall (0 : Phys) (min r 2 / 2)) *
        ∑ k, columnTag_weight b (2 * D) (chartPoint S c (q k).1 - c) ≤
      (s * (∫ u, columnTag_major b r u ^ 2) +
        countBudget S c (closedBall 0 (2 * D)) r q / s) / 2 := by
  have hcount (u : Phys) : ∑ k, (closedBall (chartPoint S c (q k).1 - c) r).indicator
      (fun _ => (1 : ℝ)) u ≤ taggedCount (radialCoreBall S (c + u) r) q := by
    rw [LocalBudget.taggedCount_eq_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hu : u ∈ closedBall (chartPoint S c (q k).1 - c) r
    · have hmem : (q k).1 ∈ radialCoreBall S (c + u) r := by
        refine ⟨chartPoint S c (q k).1, mem_closedBall_iff_norm.mpr ?_,
          cellPoint_chartPoint S c (q k).1⟩
        have h := mem_closedBall_iff_norm.mp hu
        rw [norm_sub_rev] at h
        calc ‖chartPoint S c (q k).1 - (c + u)‖ = ‖chartPoint S c (q k).1 - c - u‖ := by
              congr 1
              abel
          _ ≤ r := h
      rw [indicator_of_mem hu, indicator_of_mem hmem]
    · rw [indicator_of_notMem hu]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  exact columnTag_average hb hr (by linarith) (fun k => chartPoint S c (q k).1 - c)
    (fun u => taggedCount (radialCoreBall S (c + u) r) q)
    ((measurable_taggedCount_center S r q).comp (measurable_const_add c))
    (fun u => LocalBudget.taggedCount_nonneg _ q) (fun u => LocalBudget.taggedCount_le_card _ q)
    hcount hs

/-- **The inverse-square part.** The expected spectator weight is at most
`m⁻¹ ‖F‖₂ √(‖v‖² Q)`: average the pointwise bound of `columnTag_weightSum_le` and optimize
in `s`. -/
private theorem columnTag_weight_expectation (S : Lattice) (c : Phys) {b r D Q : ℝ} (hb : 0 < b)
    (hr : 0 < r) (hD : 1 ≤ D) (v : ColumnSpace S n)
    (hQ : ∫⁻ q, ENNReal.ofReal (countBudget S c (closedBall 0 (2 * D)) r q) ∂columnLaw S v ≤
      ENNReal.ofReal Q) :
    ∫ p, (∑ k, columnTag_weight b (2 * D) (chartPoint S c (p.2.2 k).1 - c)) * ‖v p‖ ^ 2
        ∂columnMeasure S n ≤
      (volume.real (closedBall (0 : Phys) (min r 2 / 2)))⁻¹ *
        Real.sqrt (∫ u, columnTag_major b r u ^ 2) * Real.sqrt (‖v‖ ^ 2 * Q) := by
  set m := volume.real (closedBall (0 : Phys) (min r 2 / 2)) with hmdef
  have hm : 0 < m := by
    have hpos : 0 < volume (closedBall (0 : Phys) (min r 2 / 2)) :=
      measure_closedBall_pos volume 0 (by positivity)
    exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne
  set K := ∫ u, columnTag_major b r u ^ 2 with hKdef
  have hK : 0 ≤ K := integral_nonneg fun u => sq_nonneg _
  set W : (Fin n → Cell × Fin 2) → ℝ :=
    fun q => ∑ k, columnTag_weight b (2 * D) (chartPoint S c (q k).1 - c) with hW
  have hWm : Measurable W := columnTag_measurable_weightSum S c b (2 * D)
  have hW0 (q : Fin n → Cell × Fin 2) : 0 ≤ W q :=
    Finset.sum_nonneg fun k _ => columnTag_weight_nonneg _ _ _
  have hcb0 (q : Fin n → Cell × Fin 2) : 0 ≤ countBudget S c (closedBall 0 (2 * D)) r q := by
    unfold countBudget
    exact integral_nonneg fun _ => sq_nonneg _
  set Q' := max Q 0 with hQ'def
  have hQ'0 : 0 ≤ Q' := le_max_right _ _
  have hQ' : ∫⁻ q, ENNReal.ofReal (countBudget S c (closedBall 0 (2 * D)) r q) ∂columnLaw S v ≤
      ENNReal.ofReal Q' := hQ.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have key : ∀ s : ℝ, 0 < s → ∫ p, W p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n ≤
      m⁻¹ * ((Q' / s + s * (K * ‖v‖ ^ 2)) / 2) + 0 := by
    intro s hs
    rw [add_zero]
    refine columnTag_integral_le S v hWm hW0 (by positivity) ?_
    calc ∫⁻ q, ENNReal.ofReal (W q) ∂columnLaw S v
        ≤ ∫⁻ q, (ENNReal.ofReal (m⁻¹ * s * K / 2) + ENNReal.ofReal (m⁻¹ / (2 * s)) *
            ENNReal.ofReal (countBudget S c (closedBall 0 (2 * D)) r q)) ∂columnLaw S v := by
          refine lintegral_mono fun q => ?_
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (hcb0 q))]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := columnTag_weightSum_le S c hb hr hD q hs
          have e : m⁻¹ * s * K / 2 + m⁻¹ / (2 * s) * countBudget S c (closedBall 0 (2 * D)) r q =
              m⁻¹ * ((s * K + countBudget S c (closedBall 0 (2 * D)) r q / s) / 2) := by
            field_simp
          rw [e, le_inv_mul_iff₀ hm]
          exact h
      _ = ENNReal.ofReal (m⁻¹ * s * K / 2) * columnLaw S v univ +
            ENNReal.ofReal (m⁻¹ / (2 * s)) *
              ∫⁻ q, ENNReal.ofReal (countBudget S c (closedBall 0 (2 * D)) r q) ∂columnLaw S v := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (m⁻¹ * s * K / 2) * ENNReal.ofReal (‖v‖ ^ 2) +
            ENNReal.ofReal (m⁻¹ / (2 * s)) * ENNReal.ofReal Q' := by
          rw [columnTag_columnLaw_univ]
          gcongr
      _ = ENNReal.ofReal (m⁻¹ * ((Q' / s + s * (K * ‖v‖ ^ 2)) / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          ring
  have h := le_sqrt_of_forall_pos (inv_nonneg.mpr hm.le) (mul_nonneg hK hv2) hQ'0 key
  rw [add_zero] at h
  have e : Real.sqrt (K * ‖v‖ ^ 2 * Q') = Real.sqrt K * Real.sqrt (‖v‖ ^ 2 * Q) := by
    rw [mul_assoc, Real.sqrt_mul hK]
    congr 1
    rcases le_or_gt 0 Q with hQ0 | hQ0
    · rw [hQ'def, max_eq_left hQ0]
    · rw [hQ'def, max_eq_right hQ0.le, mul_zero, Real.sqrt_zero,
        Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonneg_of_nonpos hv2 hQ0.le)]
  rw [e, ← mul_assoc] at h
  exact h

/-- **The tag term for a general transport map.** A map of physical space that fixes the
outside of the ball of radius `2D` about `c`, maps that ball into itself, moves points by at most
`δ ≤ b/2` and induces a measure-preserving torus map; a periodic kernel `G` with a representative
`f` whose lift has the gradient bound `ρ⁻² + B` at distance `ρ` from the lattice. For a column
with a hole of radius `b` the change of the tag–spectator repulsion is integrable against `|v|²`
and its expectation is at most `δ (4 m⁻¹ ‖F‖₂ √(‖v‖² Q) + B N)`. -/
private theorem columnTag_core {S : Lattice} {G f : Cell → ℝ} (hG : Integrable G μcell)
    (hf : f =ᵐ[μcell] G) {c : Phys} {D b r δ B Q N : ℝ} {φ : Phys → Phys}
    (hfit : ChartFits S (3 * D)) (hD : 1 ≤ D) (hb : 0 < b) (hr : 0 < r) (hδ : 0 ≤ δ)
    (hδb : 2 * δ ≤ b) (hB : 0 ≤ B) (hN0 : 0 ≤ N)
    (hpush : MeasurePreserving (cellPush S c φ) (cellMeasure S) (cellMeasure S))
    (hfix : ∀ x, 2 * D ≤ ‖x - c‖ → φ x = x)
    (hmaps : ∀ x, ‖x - c‖ ≤ 2 * D → ‖φ x - c‖ ≤ 2 * D) (hdisp : ∀ x, ‖φ x - x‖ ≤ δ)
    (hgrad : ∀ (y : Phys) (ρ : ℝ), 0 < ρ → (∀ n, ρ ≤ ‖y - greenLatticeVector S n‖) →
      DifferentiableAt ℝ (S.lift f) y ∧ ‖fderiv ℝ (S.lift f) y‖ ≤ ρ⁻¹ ^ 2 + B)
    (v : ColumnSpace S n) (hv : HasHole S c b v)
    (hQ : ∫⁻ q, ENNReal.ofReal (countBudget S c (closedBall 0 (2 * D)) r q) ∂columnLaw S v ≤
      ENNReal.ofReal Q)
    (hN : ∫⁻ q, ENNReal.ofReal (taggedCount (radialCoreBall S c (2 * D)) q) ∂columnLaw S v ≤
      ENNReal.ofReal N) :
    Integrable (fun p : ColumnIndex n => (∑ k, (G (cellPush S c φ (p.2.2 k).1 - cellPoint S c) -
        G ((p.2.2 k).1 - cellPoint S c))) * ‖v p‖ ^ 2) (columnMeasure S n) ∧
      ∫ p, (∑ k, (G (cellPush S c φ (p.2.2 k).1 - cellPoint S c) -
          G ((p.2.2 k).1 - cellPoint S c))) * ‖v p‖ ^ 2 ∂columnMeasure S n ≤
        δ * (4 * ((volume.real (closedBall (0 : Phys) (min r 2 / 2)))⁻¹ *
          Real.sqrt (∫ u, columnTag_major b r u ^ 2) * Real.sqrt (‖v‖ ^ 2 * Q)) + B * N) := by
  set Fp : ColumnIndex n → ℝ := fun p => ∑ k, (G (cellPush S c φ (p.2.2 k).1 - cellPoint S c) -
    G ((p.2.2 k).1 - cellPoint S c)) with hFp
  set W : (Fin n → Cell × Fin 2) → ℝ :=
    fun q => ∑ k, columnTag_weight b (2 * D) (chartPoint S c (q k).1 - c) with hW
  set T : (Fin n → Cell × Fin 2) → ℝ := fun q => taggedCount (radialCoreBall S c (2 * D)) q
    with hT
  have hWm : Measurable W := columnTag_measurable_weightSum S c b (2 * D)
  have hTm : Measurable T := measurable_taggedCount (measurableSet_radialCoreBall S c (2 * D))
  have hW0 (q : Fin n → Cell × Fin 2) : 0 ≤ W q :=
    Finset.sum_nonneg fun k _ => columnTag_weight_nonneg _ _ _
  have hT0 (q : Fin n → Cell × Fin 2) : 0 ≤ T q := LocalBudget.taggedCount_nonneg _ q
  have hWb (q : Fin n → Cell × Fin 2) : W q ≤ n * b⁻¹ ^ 2 := by
    calc W q ≤ ∑ _k : Fin n, b⁻¹ ^ 2 := Finset.sum_le_sum fun k _ => columnTag_weight_le hb _ _
      _ = n * b⁻¹ ^ 2 := by simp
  have hTb (q : Fin n → Cell × Fin 2) : T q ≤ n := LocalBudget.taggedCount_le_card _ q
  have hsnd : Measurable fun p : ColumnIndex n => p.2.2 := measurable_snd.comp measurable_snd
  have hv2m : Measurable fun p : ColumnIndex n => ‖v p‖ ^ 2 :=
    (Lp.stronglyMeasurable v).measurable.norm.pow_const 2
  -- the spectator maps are quasi-measure-preserving
  have hfst : QuasiMeasurePreserving (fun y : Cell × Fin 2 => y.1) (spaceSpinMeasure S)
      (cellMeasure S) := Measure.quasiMeasurePreserving_fst
  have hconf : QuasiMeasurePreserving (fun p : ColumnIndex n => p.2.2) (columnMeasure S n)
      (fermionConfigMeasure S n) :=
    Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
  have hsp (k : Fin n) : QuasiMeasurePreserving (fun p : ColumnIndex n => (p.2.2 k).1)
      (columnMeasure S n) (cellMeasure S) :=
    (hfst.comp (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => spaceSpinMeasure S) k)).comp
      hconf
  have hshift : QuasiMeasurePreserving (fun θ : Cell => θ - cellPoint S c) (cellMeasure S)
      μcell := by
    have h : MeasurePreserving (fun θ : Cell => θ + -cellPoint S c) μcell μcell :=
      measurePreserving_add_right μcell _
    have e : (fun θ : Cell => θ - cellPoint S c) = fun θ => θ + -cellPoint S c :=
      funext fun θ => sub_eq_add_neg _ _
    rw [e]
    refine ⟨h.measurable.aemeasurable, ?_⟩
    rw [cellMeasure, Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]
    exact Measure.smul_absolutelyContinuous
  have hq1 (k : Fin n) : QuasiMeasurePreserving
      (fun p : ColumnIndex n => cellPush S c φ (p.2.2 k).1 - cellPoint S c)
      (columnMeasure S n) μcell :=
    hshift.comp (hpush.quasiMeasurePreserving.comp (hsp k))
  have hq2 (k : Fin n) : QuasiMeasurePreserving
      (fun p : ColumnIndex n => (p.2.2 k).1 - cellPoint S c) (columnMeasure S n) μcell :=
    hshift.comp (hsp k)
  have hFm : AEStronglyMeasurable Fp (columnMeasure S n) :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (hG.aestronglyMeasurable.comp_quasiMeasurePreserving (hq1 k)).sub
        (hG.aestronglyMeasurable.comp_quasiMeasurePreserving (hq2 k))
  -- almost every configuration sees the representative at both differences
  have hgood : ∀ᵐ p ∂columnMeasure S n, ∀ k,
      G (cellPush S c φ (p.2.2 k).1 - cellPoint S c) =
          f (cellPush S c φ (p.2.2 k).1 - cellPoint S c) ∧
        G ((p.2.2 k).1 - cellPoint S c) = f ((p.2.2 k).1 - cellPoint S c) := by
    rw [ae_all_iff]
    intro k
    filter_upwards [(hq1 k).ae_eq_comp hf, (hq2 k).ae_eq_comp hf] with p h1 h2
    exact ⟨h1.symm, h2.symm⟩
  -- the pointwise bound
  have hpt : ∀ᵐ p ∂columnMeasure S n,
      |Fp p| * ‖v p‖ ^ 2 ≤ δ * (4 * W p.2.2 + B * T p.2.2) * ‖v p‖ ^ 2 := by
    filter_upwards [hgood, hv] with p hp hhole
    by_cases hvp : v p = 0
    · rw [hvp, norm_zero]
      simp
    · have hnot (k : Fin n) : (p.2.2 k).1 ∉ radialCoreBall S c b := by
        intro hk
        have h0 := hhole hvp
        rw [LocalBudget.taggedCount_eq_sum] at h0
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          indicator_nonneg (fun _ _ => zero_le_one) _)).mp h0 k (Finset.mem_univ k)
        rw [indicator_of_mem hk] at h1
        exact one_ne_zero h1
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc |Fp p| ≤ ∑ k, |G (cellPush S c φ (p.2.2 k).1 - cellPoint S c) -
            G ((p.2.2 k).1 - cellPoint S c)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, δ * (4 * columnTag_weight b (2 * D) (chartPoint S c (p.2.2 k).1 - c) +
            B * (radialCoreBall S c (2 * D)).indicator (fun _ => (1 : ℝ)) (p.2.2 k).1) :=
          Finset.sum_le_sum fun k _ => columnTag_spectator_le hfit hb hδ hδb hB hfix hmaps hdisp
            hgrad (hnot k) (hp k).1 (hp k).2
        _ = δ * (4 * W p.2.2 + B * T p.2.2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [hW, hT, LocalBudget.taggedCount_eq_sum]
  -- integrability of the majorant and of its parts
  have hWI : Integrable (fun p : ColumnIndex n => W p.2.2 * ‖v p‖ ^ 2) (columnMeasure S n) := by
    refine (columnTag_integrable_sq S v).bdd_mul (c := n * b⁻¹ ^ 2)
      (hWm.comp hsnd).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hW0 _)]
    exact hWb _
  have hTI : Integrable (fun p : ColumnIndex n => T p.2.2 * ‖v p‖ ^ 2) (columnMeasure S n) := by
    refine (columnTag_integrable_sq S v).bdd_mul (c := n)
      (hTm.comp hsnd).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hT0 _)]
    exact hTb _
  have e (p : ColumnIndex n) : δ * (4 * W p.2.2 + B * T p.2.2) * ‖v p‖ ^ 2 =
      (δ * 4) * (W p.2.2 * ‖v p‖ ^ 2) + (δ * B) * (T p.2.2 * ‖v p‖ ^ 2) := by ring
  have hgI : Integrable (fun p : ColumnIndex n => δ * (4 * W p.2.2 + B * T p.2.2) * ‖v p‖ ^ 2)
      (columnMeasure S n) := by
    simp only [e]
    exact (hWI.const_mul _).add (hTI.const_mul _)
  have hFI : Integrable (fun p => Fp p * ‖v p‖ ^ 2) (columnMeasure S n) := by
    refine Integrable.mono' hgI (hFm.mul hv2m.aestronglyMeasurable) ?_
    filter_upwards [hpt] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖v p‖)]
    exact hp
  refine ⟨hFI, ?_⟩
  have hX := columnTag_weight_expectation S c hb hr hD v hQ
  have hY := columnTag_integral_le S v hTm hT0 hN0 hN
  calc ∫ p, Fp p * ‖v p‖ ^ 2 ∂columnMeasure S n
      ≤ ∫ p, δ * (4 * W p.2.2 + B * T p.2.2) * ‖v p‖ ^ 2 ∂columnMeasure S n :=
        integral_mono_ae hFI hgI (hpt.mono fun p hp =>
          (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans hp)
    _ = δ * (4 * ∫ p, W p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n +
          B * ∫ p, T p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n) := by
        rw [integral_congr_ae (ae_of_all _ e), integral_add (hWI.const_mul _) (hTI.const_mul _),
          integral_const_mul, integral_const_mul]
        ring
    _ ≤ _ := by
        gcongr

end TagCore

/-- **Fixed tag term of (C12).** For a column with a hole of radius `b` about the tag point,
the change of the tag–spectator repulsion under the flow of one coefficient vector is at most
`C t (√(‖v‖² Q) + N/l²)`, with `Q` the expected count budget at radius `r` and `N ≥ 0` the
expected count on the flow ball. The constants depend only on the lattice, `b` and `r`. Route:
no spectator comes within `b/2` of the tag; there `|∇G_L(y)| ≤ C(|y|⁻² + l⁻²)`; the
inverse-square part is summed with the count budget by Cauchy–Schwarz.

The statement needs the hypothesis `0 ≤ N`; without it the zero column with `N < 0`
forces `C = 0`. -/
theorem tag_transport {Λ : Lattice} (M : NeutralMotif Λ) (b r : ℝ) (hb : 0 < b) (hr : 0 < r) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧
    ∀ (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ), IsPeriodicGreen (Λ.supercell l hl) G →
    ∀ (c : Phys) (D ℓ t Q N : ℝ) (coef : Coeff), 1 ≤ ℓ → ℓ ≤ D → ‖coef‖ ≤ 1 → 0 ≤ t → t ≤ t₀ →
      0 ≤ N → ChartFits (Λ.supercell l hl) (3 * D) →
    ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l), HasHole (Λ.supercell l hl) c b v →
      (∫⁻ q, ENNReal.ofReal (countBudget (Λ.supercell l hl) c (closedBall 0 (2 * D)) r q)
        ∂columnLaw (Λ.supercell l hl) v) ≤ ENNReal.ofReal Q →
      (∫⁻ q, ENNReal.ofReal (taggedCount (radialCoreBall (Λ.supercell l hl) c (2 * D)) q)
        ∂columnLaw (Λ.supercell l hl) v) ≤ ENNReal.ofReal N →
      let F : ColumnIndex (spectators M l) → ℝ := fun p =>
        ∑ k, (G (cellPush (Λ.supercell l hl) c (flow c D ℓ coef t) (p.2.2 k).1 -
            cellPoint (Λ.supercell l hl) c) -
          G ((p.2.2 k).1 - cellPoint (Λ.supercell l hl) c))
      Integrable (fun p => F p * ‖v p‖ ^ 2) (columnMeasure (Λ.supercell l hl) (spectators M l)) ∧
        ∫ p, F p * ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) ≤
          C * t * (Real.sqrt (‖v‖ ^ 2 * Q) + N / (l : ℝ) ^ 2) := by
  obtain ⟨Cf, hCf, hflow⟩ := flow_bounds
  obtain ⟨Cl, -, hL⟩ := field_localFlow
  obtain ⟨Cg, hCg, hgrad⟩ := supercellGreen_fderiv_le Λ
  set m := volume.real (closedBall (0 : Phys) (min r 2 / 2)) with hmdef
  set K := ∫ u, columnTag_major b r u ^ 2 with hKdef
  have hm : 0 ≤ m⁻¹ := inv_nonneg.mpr measureReal_nonneg
  refine ⟨Cf * (4 * (m⁻¹ * Real.sqrt K) + Cg), b / (2 * (Cf + 1)), by positivity, by positivity,
    ?_⟩
  intro l hl G hG c D ℓ t Q N coef hℓ hℓD hcoef ht0 htt₀ hN0 hfit v hv hQ hN F
  obtain ⟨h⟩ := green_local_regular green_euclidean_regularity hG
  have hℓ0 : 0 < ℓ := by linarith
  have hD : 1 ≤ D := hℓ.trans hℓD
  have hδb : 2 * (Cf * t) ≤ b := by
    have h1 := mul_le_mul_of_nonneg_left htt₀ (by positivity : (0 : ℝ) ≤ 2 * (Cf + 1))
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    nlinarith
  have hpush := (cellPush_flow (Λ.supercell l hl) c (2 * D) Cl (Cl / ℓ) (Cl / ℓ ^ 2)
    (field c D ℓ coef) (flow c D ℓ coef) (hL c D ℓ coef hℓ0 hℓD hcoef _
      (isFlowOf_flow c coef hℓ0 hℓD)) (chartFits_mono hfit (by linarith)) t).1
  have hcore := columnTag_core (S := Λ.supercell l hl) (G := G) (f := h.value) (Q := Q)
    (N := N) hG.1 h.ae_eq hfit hD hb hr (by positivity) hδb
    (by positivity : (0 : ℝ) ≤ Cg * (l : ℝ)⁻¹ ^ 2) hN0 hpush
    (fun x hx => flow_eq_self coef hℓ0 hℓD hx t)
    (fun x hx => mem_closedBall_iff_norm.mp
      (flow_mapsTo_closedBall c coef hℓ0 hℓD t (mem_closedBall_iff_norm.mpr hx)))
    (fun x => (hflow c D ℓ coef hℓ0 hℓD hcoef t x).1.trans_eq (by rw [abs_of_nonneg ht0]))
    (fun y ρ hρ hy => hgrad l hl hG h y ρ hρ hy) v hv hQ hN
  refine ⟨hcore.1, hcore.2.trans ?_⟩
  have ha : 0 ≤ Real.sqrt (‖v‖ ^ 2 * Q) := Real.sqrt_nonneg _
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hNl : 0 ≤ N / (l : ℝ) ^ 2 := by positivity
  have e : Cf * (4 * (m⁻¹ * Real.sqrt K) + Cg) * t * (Real.sqrt (‖v‖ ^ 2 * Q) + N / (l : ℝ) ^ 2) -
      Cf * t * (4 * (m⁻¹ * Real.sqrt K * Real.sqrt (‖v‖ ^ 2 * Q)) + Cg * (l : ℝ)⁻¹ ^ 2 * N) =
      Cf * t * (4 * (m⁻¹ * Real.sqrt K) * (N / (l : ℝ) ^ 2) + Cg * Real.sqrt (‖v‖ ^ 2 * Q)) := by
    rw [div_eq_mul_inv, inv_pow]
    ring
  have hpos : 0 ≤ Cf * t * (4 * (m⁻¹ * Real.sqrt K) * (N / (l : ℝ) ^ 2) +
      Cg * Real.sqrt (‖v‖ ^ 2 * Q)) := by positivity
  linarith

end Transport

end ThermalCrystals.Ground
