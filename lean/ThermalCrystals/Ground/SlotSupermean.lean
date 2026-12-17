import ThermalCrystals.Ground.SlotChartEquation
import ThermalCrystals.Ground.FrequencyCeilingAssembly

/-!
# ball supermean of the shifted form and the off-diagonal double integral

Throughout `S = Λ.supercell l hl`, `U = radialCoreBall S c (2a)` is the count patch,
`W^K_y[v] = E.shiftedForm c a K y v` and `D` is the constant of Prop N (`nuclear_form_lower`).

* `offDiagonal_form_of_inputs` (B5 from B1) and `offDiagonal_form` (B5,
  unscaled): with the same `D` and `C₀`, for every centre `c` with `ChartSeparated M c a`, every
  `ρ > 0` with `4ρ ≤ a/24` and every `K ≥ D/a²`, the shifted stress `W(c + x)` is integrable on
  `B_ρ(0)`, the inner integral `z ↦ ∫_{B_ρ(0)} W^K_{c+x}[F(z)] dx` (`F(z) = E.chartColumn c z`)
  is integrable on `B_ρ(0)`, and
  `∫_{B_ρ} ∫_{B_ρ} W^K_{c+x}[F(z)] dx dz ≤ C₀ ρ³ ∫_{B_ρ} W(c + z) dz`.

Route of B4. The smear `η_ρ(t) = (ρ³ m)⁻¹ s((9 - ‖t/ρ‖²)/5)` (`s` the smooth transition,
`m` the mass of the unit profile) is a smooth radial probability supported in `B_{3ρ}` and equal
to `(ρ³ m)⁻¹` on `B_{2ρ}`. Prop SH (`supermean_greenSmear`) at `y` with radius `3ρ` gives
`∫ η_ρ(t) W_{y+t}[v] dt ≤ W_y[v]` (the count term is constant in the receiver and `∫ η_ρ = 1`).
Prop N at the receivers `y + t`, `‖y + t - c‖ < 4ρ ≤ a/24`, with `K ≥ D/a²` and `countForm ≥ 0`,
gives `W_{y+t}[v] ≥ 0` for almost every `t` in the support of `η_ρ`. The ball `B_ρ(0)` in the
chart coordinate `x = y - c + t` is `B_ρ(c - y) ⊆ B_{2ρ}(0)` in `t`, where `η_ρ = (ρ³ m)⁻¹`.

Route of B5. For almost every `z`, `F(z)` lies in the form domain at every receiver
(`GroundCell.column_mem_formDomain_receiver`), so B4 at `y = c + z` and B1 bound the inner
integral by `C₀ ρ³ W(c + z)`, and Prop N at the receivers `c + x` makes it nonnegative. The
shifted stress is integrable on the ball because the Gaussian weight of radius `ρ` is at least
`e^{-1/2}` there (`GroundCell.freqAsm_integrable_weight`). Measurability of the inner integral in
`z`: the receiver average of the spectator form with the indicator weight of the ball
(`GroundCell.integral_receiverAverage_spectatorForm`) and the split of the Coulomb form at the
receiver `θ_z = greenProjection S (c + z)` give, almost everywhere,
`∫_{B_ρ} W^K_{c+x}[F(z)] dx = |B_ρ| (S(θ_z) + K C(c + z)) + Ψ(θ_z) + (∫_{B_ρ} Z/‖x‖) n(θ_z)`,
with `Ψ(θ) = ∫ (A(p) - |B_ρ| T(θ; p)) |F(θ)(p)|²`, `A` the ball average of the tag potential
`T`. After replacing the raw Green kernel by its measurable even representative (`evenGreen`,
equal almost everywhere at every difference that occurs) and the column by its entries
`columnFun`, `Ψ` is the integral of a jointly measurable function.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator

open private integrableOn_inv_norm_ball from ThermalCrystals.Ground.SmearKernel

variable {Λ : Lattice}

/-! ## A radial smear of radius `3ρ`, constant on `B_{2ρ}` -/

/-- The unit profile `x ↦ s((9 - ‖x‖²)/5)`, `s` the smooth transition. -/
private def slotMean_bump (x : Phys) : ℝ := Real.smoothTransition ((9 - ‖x‖ ^ 2) / 5)

private theorem slotMean_bump_contDiff : ContDiff ℝ ∞ slotMean_bump :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 5)

private theorem slotMean_bump_nonneg (x : Phys) : 0 ≤ slotMean_bump x :=
  Real.smoothTransition.nonneg _

private theorem slotMean_bump_eq_one {x : Phys} (hx : ‖x‖ ≤ 2) : slotMean_bump x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
  nlinarith [norm_nonneg x]

private theorem slotMean_bump_eq_zero {x : Phys} (hx : 3 ≤ ‖x‖) : slotMean_bump x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  nlinarith

private theorem slotMean_bump_support : Function.support slotMean_bump ⊆ ball 0 3 := by
  intro x hx
  rw [mem_ball_zero_iff]
  by_contra h
  exact hx (slotMean_bump_eq_zero (not_lt.1 h))

private theorem slotMean_bump_hasCompactSupport : HasCompactSupport slotMean_bump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 3)
    (slotMean_bump_support.trans ball_subset_closedBall)

/-- The mass of the unit profile. -/
private def slotMean_mass : ℝ := ∫ x, slotMean_bump x

private theorem slotMean_mass_pos : 0 < slotMean_mass :=
  slotMean_bump_contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    slotMean_bump_hasCompactSupport slotMean_bump_nonneg (x := 0)
    (by rw [slotMean_bump_eq_one (by simp)]; norm_num)

/-- The smear `η_ρ(t) = (ρ³ m)⁻¹ s((9 - ‖t/ρ‖²)/5)`. -/
private def slotMean_smear (ρ : ℝ) (x : Phys) : ℝ :=
  (ρ ^ 3 * slotMean_mass)⁻¹ * slotMean_bump (ρ⁻¹ • x)

private theorem slotMean_smear_greenSmear {ρ : ℝ} (hρ : 0 < ρ) :
    GreenSmear (3 * ρ) (slotMean_smear ρ) := by
  have hs : ContDiff ℝ ∞ (fun x : Phys => ρ⁻¹ • x) := by fun_prop
  have hc : 0 < ρ ^ 3 * slotMean_mass := mul_pos (pow_pos hρ 3) slotMean_mass_pos
  have hsm : ContDiff ℝ ∞ (slotMean_smear ρ) :=
    contDiff_const.mul (slotMean_bump_contDiff.comp hs)
  have hsupp : Function.support (slotMean_smear ρ) ⊆ ball 0 (3 * ρ) := by
    intro x hx
    have hb : slotMean_bump (ρ⁻¹ • x) ≠ 0 := fun h => hx (by simp [slotMean_smear, h])
    have h3 := mem_ball_zero_iff.1 (slotMean_bump_support hb)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), ← div_eq_inv_mul,
      div_lt_iff₀ hρ] at h3
    exact mem_ball_zero_iff.2 (by linarith)
  have hcs : HasCompactSupport (slotMean_smear ρ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 * ρ))
      (hsupp.trans ball_subset_closedBall)
  refine ⟨by positivity, hsm, ?_, ?_, hsupp, hsm.continuous.integrable_of_hasCompactSupport hcs,
    ?_⟩
  · intro x y h
    simp only [slotMean_smear, slotMean_bump, norm_smul, h]
  · intro x
    exact mul_nonneg (inv_nonneg.2 hc.le) (slotMean_bump_nonneg _)
  · simp only [slotMean_smear]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume slotMean_bump hρ.le,
      finrank_euclideanSpace_fin, smul_eq_mul]
    exact inv_mul_cancel₀ hc.ne'

private theorem slotMean_smear_eq {ρ : ℝ} (hρ : 0 < ρ) {t : Phys} (ht : ‖t‖ ≤ 2 * ρ) :
    slotMean_smear ρ t = (ρ ^ 3 * slotMean_mass)⁻¹ := by
  rw [slotMean_smear, slotMean_bump_eq_one, mul_one]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), ← div_eq_inv_mul, div_le_iff₀ hρ]
  linarith

/-! ## B4: the ball supermean -/

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **B4 at one tag point.** Given Prop SH at `y` for the smear `η_ρ` and Prop N at the receivers
`y + t` (almost every `t`), the shifted form is integrable on `B_ρ(0)` in the chart coordinate
and its integral is at most `m ρ³ W^K_y[v]`. -/
private theorem slotMean_core (E : GroundCell M l hl) {D a K ρ : ℝ} {c y : Phys}
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) (hρ : 0 < ρ)
    (hρa : 4 * ρ ≤ a / 24) (hyc : ‖y - c‖ < ρ) (hK : D / a ^ 2 ≤ K)
    (hSH : Integrable (fun t => slotMean_smear ρ t *
        (E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
          centreCharge M c / ‖y + t - c‖ * ‖v‖ ^ 2)) ∧
      ∫ t, slotMean_smear ρ t *
          (E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
            centreCharge M c / ‖y + t - c‖ * ‖v‖ ^ 2) ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
          centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2)
    (hN : ∀ᵐ t : Phys, ‖y + t - c‖ < a / 24 →
      -(D / a ^ 2) * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
          centreCharge M c / ‖y + t - c‖ * ‖v‖ ^ 2) :
    IntegrableOn (fun x => E.shiftedForm c a K (c + x) v) (ball (0 : Phys) ρ) ∧
      ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v ≤
        slotMean_mass * ρ ^ 3 * E.shiftedForm c a K y v := by
  set η := slotMean_smear ρ with hηdef
  have hη := slotMean_smear_greenSmear hρ
  set Kc := K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v with hKc
  set Wh : Phys → ℝ := fun y' => E.shiftedForm c a K y' v with hWh
  have hWy : ∀ y', Wh y' = E.spectatorForm (greenProjection (Λ.supercell l hl) y') v +
      centreCharge M c / ‖y' - c‖ * ‖v‖ ^ 2 + Kc := fun _ => rfl
  -- Prop SH for the shifted form.
  have hsplit : ∀ t, η t * Wh (y + t) = η t *
      (E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
        centreCharge M c / ‖y + t - c‖ * ‖v‖ ^ 2) + η t * Kc := fun t => by
    rw [hWy]; ring
  have hint : Integrable (fun t => η t * Wh (y + t)) := by
    refine (hSH.1.add (hη.integrable.mul_const Kc)).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply]
    exact (hsplit t).symm
  have hmean : ∫ t, η t * Wh (y + t) ≤ Wh y := by
    rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hSH.1 (hη.integrable.mul_const Kc),
      integral_mul_const, hη.mass_one, one_mul, hWy]
    linarith [hSH.2]
  -- Prop N: the shifted form is nonnegative on the support of the smear.
  have hcount := countForm_nonneg (radialCoreBall (Λ.supercell l hl) c (2 * a)) v
  have hpos : ∀ᵐ t : Phys, 0 ≤ η t * Wh (y + t) := by
    filter_upwards [hN] with t ht
    by_cases h0 : η t = 0
    · rw [h0, zero_mul]
    have hts := mem_ball_zero_iff.1 (hη.support_ball h0)
    have hd : ‖y + t - c‖ < a / 24 := by
      have e : y + t - c = (y - c) + t := by abel
      rw [e]
      linarith [norm_add_le (y - c) t]
    have h1 := ht hd
    have h2 : D / a ^ 2 * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤ Kc :=
      mul_le_mul_of_nonneg_right hK hcount
    refine mul_nonneg (hη.nonneg t) ?_
    rw [hWy]
    linarith
  -- On `B_ρ(c - y) ⊆ B_{2ρ}(0)` the smear is the constant `κ = (ρ³ m)⁻¹`.
  have hκ : 0 < ρ ^ 3 * slotMean_mass := mul_pos (pow_pos hρ 3) slotMean_mass_pos
  set d : Phys := c - y with hd
  have hball : ∀ t ∈ ball d ρ, η t = (ρ ^ 3 * slotMean_mass)⁻¹ := fun t ht => by
    refine slotMean_smear_eq hρ ?_
    have h1 : ‖t - d‖ < ρ := by rwa [mem_ball, dist_eq_norm] at ht
    have h2 : ‖d‖ < ρ := by rw [hd, norm_sub_rev]; exact hyc
    have h3 : ‖t‖ ≤ ‖t - d‖ + ‖d‖ := by
      have e : t = (t - d) + d := by abel
      calc ‖t‖ = ‖(t - d) + d‖ := by rw [← e]
        _ ≤ ‖t - d‖ + ‖d‖ := norm_add_le _ _
    linarith
  have heq : EqOn (fun t => Wh (y + t)) (fun t => (ρ ^ 3 * slotMean_mass) * (η t * Wh (y + t)))
      (ball d ρ) := fun t ht => by
    simp only
    rw [hball t ht, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  have hon : IntegrableOn (fun t => Wh (y + t)) (ball d ρ) :=
    ((hint.const_mul (ρ ^ 3 * slotMean_mass)).integrableOn).congr_fun heq.symm measurableSet_ball
  have hle : ∫ t in ball d ρ, Wh (y + t) ≤ slotMean_mass * ρ ^ 3 * Wh y := by
    rw [setIntegral_congr_fun measurableSet_ball heq, integral_const_mul]
    calc (ρ ^ 3 * slotMean_mass) * ∫ t in ball d ρ, η t * Wh (y + t)
        ≤ (ρ ^ 3 * slotMean_mass) * ∫ t, η t * Wh (y + t) :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hint hpos) hκ.le
      _ ≤ (ρ ^ 3 * slotMean_mass) * Wh y := mul_le_mul_of_nonneg_left hmean hκ.le
      _ = slotMean_mass * ρ ^ 3 * Wh y := by ring
  -- The chart ball `B_ρ(0)` is `B_ρ(c - y)` translated by `c - y`.
  have hmp := measurePreserving_add_right (volume : Measure Phys) d
  have hme := measurableEmbedding_addRight d
  have hpre : (fun x : Phys => x + d) ⁻¹' ball d ρ = ball (0 : Phys) ρ := by
    ext x
    simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  have hfx : (fun x => E.shiftedForm c a K (c + x) v) =
      (fun t => Wh (y + t)) ∘ fun x : Phys => x + d := by
    funext x
    simp only [Function.comp_apply, hWh, hd]
    congr 1
    abel
  refine ⟨?_, ?_⟩
  · rw [hfx, ← hpre]
    exact (hmp.integrableOn_comp_preimage hme).2 hon
  · rw [hfx, ← hpre]
    exact (hmp.setIntegral_preimage_emb hme (fun t => Wh (y + t)) (ball d ρ)).trans_le hle

/-- Prop N in vector form, with the constant `D` and the size threshold `L₀` of
`nuclear_form_lower`. -/
private theorem slotMean_propN :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
    ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
        -(D / a ^ 2) * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
          E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
            centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2 := by
  obtain ⟨D, hD, h⟩ := nuclear_form_lower
  refine ⟨D, hD, fun {Λ a} ha => ?_⟩
  obtain ⟨L₀, hL⟩ := h ha
  refine ⟨L₀, fun l hl hle M E => ?_⟩
  filter_upwards [hL l hl hle E] with y hy c hc hd
  exact (hy c hc hd).1

/-- **B4 for one ground cell**, from Prop N for that cell (with `C₀ = m`). -/
private theorem slotMean_ae (E : GroundCell M l hl) {D a : ℝ}
    (hNE : ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
        -(D / a ^ 2) * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
          E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
            centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2) :
    ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ∀ ρ > (0 : ℝ), 4 * ρ ≤ a / 24 →
      ‖y - c‖ < ρ → ∀ K ≥ D / a ^ 2,
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
        IntegrableOn (fun x => E.shiftedForm c a K (c + x) v) (ball (0 : Phys) ρ) ∧
        ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v ≤
          slotMean_mass * ρ ^ 3 * E.shiftedForm c a K y v := by
  filter_upwards [supermean_greenSmear E] with y hSH
  intro c hsep ρ hρ hρa hyc K hK v hv
  have hya : ‖y - c‖ + 3 * ρ ≤ a := by linarith
  have hN : ∀ᵐ t : Phys, ‖y + t - c‖ < a / 24 →
      -(D / a ^ 2) * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
          centreCharge M c / ‖y + t - c‖ * ‖v‖ ^ 2 := by
    filter_upwards [(measurePreserving_add_left (volume : Measure Phys) y).quasiMeasurePreserving.ae
      hNE] with t ht hd
    exact ht c hsep hd v (spectatorFormDomain_receiver E _ _ v hv)
  exact slotMean_core E v hρ hρa hyc hK
    (hSH c a hsep (3 * ρ) (slotMean_smear ρ) (slotMean_smear_greenSmear hρ) hya v hv) hN

/-! ## B5: the off-diagonal double integral -/

/-- On `B_ρ(0)` the Gaussian weight of radius `ρ` is at least `e^{-1/2}`, so the shifted stress
is integrable there (`GroundCell.freqAsm_integrable_weight` with the cutoff `1`). -/
private theorem slotMean_integrableOn_shiftedStress (E : GroundCell M l hl) (c : Phys)
    (a K : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρ) := by
  have hw := (E.freqAsm_integrable_weight c a K hρ (χ₀ := fun _ => 1) continuous_const
    (fun _ => zero_le_one) (fun _ => le_rfl)).2.2.2
  have hkc : Continuous fun x : Phys => gaussKernel ρ x := by unfold gaussKernel; fun_prop
  have hinv : AEStronglyMeasurable (fun x : Phys => (gaussKernel ρ x)⁻¹)
      (volume.restrict (ball (0 : Phys) ρ)) :=
    (hkc.inv₀ fun x => (gaussKernel_pos ρ x).ne').aestronglyMeasurable
  have hbd : ∀ᵐ x ∂(volume.restrict (ball (0 : Phys) ρ)),
      ‖(gaussKernel ρ x)⁻¹‖ ≤ Real.exp (1 / 2) := by
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
    have hx' : ‖x‖ < ρ := mem_ball_zero_iff.1 hx
    rw [Real.norm_of_nonneg (inv_nonneg.2 (gaussKernel_pos ρ x).le), gaussKernel,
      ← Real.exp_neg]
    apply Real.exp_le_exp.2
    rw [neg_div, neg_neg, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg x]
  refine IntegrableOn.congr_fun (hw.integrableOn.bdd_mul hinv hbd) (fun x _ => ?_)
    measurableSet_ball
  rw [mul_one, ← mul_assoc, inv_mul_cancel₀ (gaussKernel_pos ρ x).ne', one_mul]

/-- The tag potential is jointly measurable in the receiver and the spectators for a measurable
kernel. -/
private theorem slotMean_measurable_tagPotential {H : Cell → ℝ} (hH : Measurable H) :
    Measurable (fun θq : Cell × (Fin (spectators M l) → Cell × Fin 2) =>
      tagPotential M l hl H θq.1 θq.2) := by
  let _ := M.fintypeSite
  have h1 : Measurable (fun θq : Cell × (Fin (spectators M l) → Cell × Fin 2) =>
      ∑ k : Fin (spectators M l), H ((θq.2 k).1 - θq.1)) :=
    Finset.measurable_sum _ fun k _ =>
      hH.comp ((((measurable_pi_apply k).comp measurable_snd).fst).sub measurable_fst)
  have h2 : Measurable (fun θq : Cell × (Fin (spectators M l) → Cell × Fin 2) =>
      ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * H (θq.1 - nucleusCell M l hl j s)) :=
    Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun s _ =>
      (hH.comp (measurable_fst.sub_const _)).const_mul _
  exact h1.sub h2

/-- The receiver average `A(p) = ∫ 1_{B_ρ}(t) T(greenProjection S (c + t); p) dt` of the tag
potential over the chart ball. -/
private def slotMean_avg (E : GroundCell M l hl) (c : Phys) (ρ : ℝ)
    (p : ColumnIndex (spectators M l)) : ℝ :=
  ∫ t, (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t *
    tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) (c + t)) p.2.2

/-- The receiver average does not see the null set where the raw kernel differs from its
measurable even representative; so it is measurable. -/
private theorem slotMean_avg_eq (E : GroundCell M l hl) (c : Phys) (ρ : ℝ) :
    slotMean_avg E c ρ = fun p => ∫ t, (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t *
      tagPotential M l hl (evenGreen E.cell.green_eq)
        (greenProjection (Λ.supercell l hl) (c + t)) p.2.2 := by
  funext p
  unfold slotMean_avg
  refine integral_congr_ae ?_
  let _ := M.fintypeSite
  have hG := E.cell.green_eq
  have hk : ∀ k : Fin (spectators M l), ∀ᵐ t : Phys,
      evenGreen hG ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) (c + t)) =
        E.cell.green ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) (c + t)) := by
    intro k
    filter_upwards [(quasiMeasurePreserving_sub_greenProjection (Λ.supercell l hl) (p.2.2 k).1
      c).ae_eq_comp (evenGreen_ae hG)] with t ht
    exact ht
  have hj : ∀ (j : Fin 3 → Fin l) (s : M.Site), ∀ᵐ t : Phys,
      evenGreen hG (greenProjection (Λ.supercell l hl) (c + t) - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) (c + t) - nucleusCell M l hl j s) := by
    intro j s
    filter_upwards [(quasiMeasurePreserving_greenProjection_sub (Λ.supercell l hl) c
      (nucleusCell M l hl j s)).ae_eq_comp (evenGreen_ae hG)] with t ht
    exact ht
  filter_upwards [ae_all_iff.2 hk, ae_all_iff.2 fun j => ae_all_iff.2 (hj j)] with t h1 h2
  rw [tagPotential_congr M hl (fun k => (h1 k).symm) (fun j s => (h2 j s).symm)]

private theorem slotMean_avg_measurable (E : GroundCell M l hl) (c : Phys) (ρ : ℝ) :
    StronglyMeasurable (slotMean_avg E c ρ) := by
  rw [slotMean_avg_eq]
  have hT := slotMean_measurable_tagPotential (M := M) (hl := hl)
    (evenGreen_measurable E.cell.green_eq)
  have h1 : Measurable (fun tp : Phys × ColumnIndex (spectators M l) =>
      (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) tp.1) :=
    (measurable_one.indicator measurableSet_ball).comp measurable_fst
  have h2 : Measurable (fun tp : Phys × ColumnIndex (spectators M l) =>
      ((greenProjection (Λ.supercell l hl) (c + tp.1), tp.2.2.2) :
        Cell × (Fin (spectators M l) → Cell × Fin 2))) :=
    ((measurable_greenProjection _).comp ((measurable_const_add c).comp measurable_fst)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have h3 : Measurable (fun tp : Phys × ColumnIndex (spectators M l) =>
      tagPotential M l hl (evenGreen E.cell.green_eq)
        (greenProjection (Λ.supercell l hl) (c + tp.1)) tp.2.2.2) := by
    simpa only [Function.comp_def] using hT.comp h2
  exact (h1.mul h3).stronglyMeasurable.integral_prod_left'

/-- The off-diagonal Coulomb remainder `Ψ(θ, v) = ∫ (A(p) - |B_ρ| T(θ; p)) |v(p)|²`. -/
private def slotMean_offAt (E : GroundCell M l hl) (c : Phys) (ρ : ℝ) (θ : Cell)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : ℝ :=
  ∫ p, (slotMean_avg E c ρ p - volume.real (ball (0 : Phys) ρ) *
      tagPotential M l hl E.cell.green θ p.2.2) * ‖v p‖ ^ 2
    ∂columnMeasure (Λ.supercell l hl) (spectators M l)

/-- `z ↦ Ψ(θ_z, F(θ_z))`, `θ_z = greenProjection S (c + z)`, is almost everywhere strongly
measurable: almost everywhere it is the integral over the column index of a jointly measurable
function (the entries `columnFun` of the column and the measurable even representative of the
kernel). -/
private theorem slotMean_off_aesm (E : GroundCell M l hl) (c : Phys) (ρ : ℝ) :
    AEStronglyMeasurable
      (fun z : Phys => slotMean_offAt E c ρ (greenProjection (Λ.supercell l hl) (c + z))
        (E.column (greenProjection (Λ.supercell l hl) (c + z)))) volume := by
  let _ := M.fintypeSite
  have hG := E.cell.green_eq
  have hπ : Measurable fun z : Phys => greenProjection (Λ.supercell l hl) (c + z) :=
    (measurable_greenProjection _).comp (measurable_const_add c)
  have hA := (slotMean_avg_measurable E c ρ).measurable
  have hT := slotMean_measurable_tagPotential (M := M) (hl := hl) (evenGreen_measurable hG)
  have h1 : Measurable (fun θp : Cell × ColumnIndex (spectators M l) =>
      slotMean_avg E c ρ θp.2) := hA.comp measurable_snd
  have h2 : Measurable (fun θp : Cell × ColumnIndex (spectators M l) =>
      ((θp.1, θp.2.2.2) : Cell × (Fin (spectators M l) → Cell × Fin 2))) :=
    measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have h3 : Measurable (fun θp : Cell × ColumnIndex (spectators M l) =>
      tagPotential M l hl (evenGreen hG) θp.1 θp.2.2.2) := by
    simpa only [Function.comp_def] using hT.comp h2
  have h4 : Measurable (fun θp : Cell × ColumnIndex (spectators M l) =>
      ‖E.columnFun θp.1 θp.2‖ ^ 2) :=
    E.columnFun_stronglyMeasurable.measurable.norm.pow_const 2
  have hf : StronglyMeasurable (Function.uncurry fun (θ : Cell)
      (p : ColumnIndex (spectators M l)) => (slotMean_avg E c ρ p -
        volume.real (ball (0 : Phys) ρ) * tagPotential M l hl (evenGreen hG) θ p.2.2) *
          ‖E.columnFun θ p‖ ^ 2) :=
    ((h1.sub (h3.const_mul _)).mul h4).stronglyMeasurable
  have hint := (hf.integral_prod_right
    (ν := columnMeasure (Λ.supercell l hl) (spectators M l))).measurable.comp hπ
  refine hint.aestronglyMeasurable.congr ?_
  have hC := ae_memLp_slice E.columnFun_stronglyMeasurable
    (by rw [E.lintegral_columnFun_total]; exact ENNReal.natCast_lt_top _)
  have hCz := (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae
    (ae_greenProjection_of_ae_cellMeasure _ hC)
  have hn : ∀ (j : Fin 3 → Fin l) (s : M.Site), ∀ᵐ z : Phys,
      evenGreen hG (greenProjection (Λ.supercell l hl) (c + z) - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) (c + z) - nucleusCell M l hl j s) := by
    intro j s
    filter_upwards [(quasiMeasurePreserving_greenProjection_sub (Λ.supercell l hl) c
      (nucleusCell M l hl j s)).ae_eq_comp (evenGreen_ae hG)] with t ht
    exact ht
  filter_upwards [hCz, ae_all_iff.2 fun j => ae_all_iff.2 (hn j)] with z hz hnz
  have hF : ⇑(E.column (greenProjection (Λ.supercell l hl) (c + z)))
      =ᵐ[columnMeasure (Λ.supercell l hl) (spectators M l)]
        E.columnFun (greenProjection (Λ.supercell l hl) (c + z)) := coeFn_curryL2 hz
  have hk : ∀ k : Fin (spectators M l),
      ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
        evenGreen hG ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) (c + z)) =
          E.cell.green ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) (c + z)) := by
    intro k
    have hq : QuasiMeasurePreserving (fun p : ColumnIndex (spectators M l) => p.2.2)
        (columnMeasure (Λ.supercell l hl) (spectators M l))
        (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) :=
      Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
    have hf' : QuasiMeasurePreserving (fun p : ColumnIndex (spectators M l) =>
        (p.2.2 k).1 - greenProjection (Λ.supercell l hl) (c + z))
        (columnMeasure (Λ.supercell l hl) (spectators M l)) μcell :=
      (reloc_shift_qmp (Λ.supercell l hl) _).comp
        ((Measure.quasiMeasurePreserving_eval _ k).comp hq)
    filter_upwards [hf'.ae_eq_comp (evenGreen_ae hG)] with p hp
    exact hp
  simp only [Function.comp_apply]
  unfold slotMean_offAt
  refine integral_congr_ae ?_
  filter_upwards [hF, ae_all_iff.2 hk] with p h1 h2
  rw [h1, tagPotential_congr M hl (fun k => h2 k) (fun j s => hnz j s)]

/-- **The chart-ball average of the shifted form on one vector.** For `v` in the form domain
at a receiver `θ₀`,
`∫_{B_ρ(0)} W^K_{c+x}[v] dx = |B_ρ| (𝔳_{θ₀}[v] + K C[v]) + ∫ (A - |B_ρ| T(θ₀)) |v|²
  + (∫_{B_ρ(0)} Z/‖x‖ dx) ‖v‖²`. The receiver average of the spectator form
(`GroundCell.integral_receiverAverage_spectatorForm`) with the indicator weight of the ball, and
the split of the Coulomb form at `θ₀`. -/
private theorem slotMean_ball_eq (E : GroundCell M l hl) (c : Phys) (a K ρ : ℝ) {θ₀ : Cell}
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)} (hv : SpectatorFormDomain E θ₀ v) :
    ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v =
      volume.real (ball (0 : Phys) ρ) * (E.spectatorForm θ₀ v +
          K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v) +
        slotMean_offAt E c ρ θ₀ v +
        (∫ x in ball (0 : Phys) ρ, centreCharge M c / ‖c + x - c‖) * ‖v‖ ^ 2 := by
  have hw : Measurable ((ball (0 : Phys) ρ).indicator (1 : Phys → ℝ)) :=
    measurable_one.indicator measurableSet_ball
  have hB : ∃ C, ∀ t, |(ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t| ≤ C :=
    ⟨1, fun t => by by_cases ht : t ∈ ball (0 : Phys) ρ <;> simp [ht]⟩
  have hR : ∃ R, ∀ t, R ≤ ‖t‖ → (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t = 0 :=
    ⟨ρ, fun t ht => indicator_of_notMem (by rw [mem_ball_zero_iff]; exact not_lt.2 ht) _⟩
  have hV : ∫ t, (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t =
      volume.real (ball (0 : Phys) ρ) := integral_indicator_one measurableSet_ball
  have hind : ∀ f : Phys → ℝ, ∫ t, (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t * f t =
      ∫ t in ball (0 : Phys) ρ, f t := by
    intro f
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext t
    by_cases ht : t ∈ ball (0 : Phys) ρ <;> simp [ht]
  have hindI : ∀ f : Phys → ℝ,
      Integrable (fun t => (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t * f t) →
        IntegrableOn f (ball (0 : Phys) ρ) := by
    intro f hf
    rw [← integrable_indicator_iff measurableSet_ball]
    refine hf.congr (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ ball (0 : Phys) ρ <;> simp [ht]
  have i1 := hindI _ (E.integrable_receiverAverage_spectatorForm hv c hw hB hR)
  have e1 := E.integral_receiverAverage_spectatorForm hv c hw hB hR
  rw [hind, hV] at e1
  have i2 : IntegrableOn (fun x : Phys => centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2)
      (ball (0 : Phys) ρ) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_inv_norm_ball ρ).mul_const (centreCharge M c * ‖v‖ ^ 2))
      (fun x _ => ?_) measurableSet_ball
    simp only [add_sub_cancel_left]
    ring
  have i3 : IntegrableOn
      (fun _ : Phys => K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v)
      (ball (0 : Phys) ρ) := integrableOn_const measure_ball_lt_top.ne
  have htot : ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v =
      (∫ x in ball (0 : Phys) ρ, E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v) +
        (∫ x in ball (0 : Phys) ρ, centreCharge M c / ‖c + x - c‖) * ‖v‖ ^ 2 +
        volume.real (ball (0 : Phys) ρ) *
          (K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v) := by
    have e : ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v =
        ∫ x in ball (0 : Phys) ρ,
          ((E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
            centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2) +
              K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v) := rfl
    have i12 : IntegrableOn (fun x : Phys =>
        E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
          centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2) (ball (0 : Phys) ρ) := i1.add i2
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_mul_const, setIntegral_const,
      smul_eq_mul]
  have iQ := integrable_receiverAverage_tagPotential_column E c hw hB hR v
  have iT := E.integrable_tagPotential_column hv
  have hΨ : slotMean_offAt E c ρ θ₀ v =
      (∫ p, (∫ t, (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t *
          tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) (c + t)) p.2.2) *
            ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
        volume.real (ball (0 : Phys) ρ) * ∫ p, tagPotential M l hl E.cell.green θ₀ p.2.2 *
          ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
    rw [← integral_const_mul, ← integral_sub iQ (iT.const_mul _)]
    unfold slotMean_offAt slotMean_avg
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    ring
  have hsf : E.spectatorForm θ₀ v = columnKinForm v +
      ((∫ p, tagPotential M l hl E.cell.green θ₀ p.2.2 * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l)) +
        ∫ p, spectatorCoulomb M l hl E.cell.green p.2.2 * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
      E.groundEnergy * ‖v‖ ^ 2 := by
    rw [GroundCell.spectatorForm, E.columnCoulombForm_eq_tagPotential_add hv]
  linear_combination htot + e1 - volume.real (ball (0 : Phys) ρ) * hsf - hΨ

/-- **B5 for one ground cell and one centre.** The double integral of the shifted form of the
column `F(z)` over the receivers `c + x` is bounded by B4 at `y = c + z` and B1, for almost
every `z`; Prop N makes the inner integral nonnegative; the inner integral is almost everywhere
measurable in `z` by `slotMean_ball_eq` and `slotMean_off_aesm`. -/
private theorem slotMean_offDiagonal (E : GroundCell M l hl) {D a K ρ : ℝ} {c : Phys}
    (hB1 : ∀ᵐ y : Phys, ∀ (c : Phys) (a K : ℝ),
      E.shiftedForm c a K y (E.column (greenProjection (Λ.supercell l hl) y)) =
        E.shiftedStress c a K y)
    (hNE : ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
        -(D / a ^ 2) * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
          E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
            centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2)
    (hsep : ChartSeparated M c a) (hρ : 0 < ρ) (hρa : 4 * ρ ≤ a / 24) (hK : D / a ^ 2 ≤ K) :
    IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρ) ∧
      IntegrableOn (fun z => ∫ x in ball (0 : Phys) ρ,
          E.shiftedForm c a K (c + x) (E.chartColumn c z)) (ball (0 : Phys) ρ) ∧
      ∫ z in ball (0 : Phys) ρ, ∫ x in ball (0 : Phys) ρ,
          E.shiftedForm c a K (c + x) (E.chartColumn c z) ≤
        slotMean_mass * ρ ^ 3 * ∫ z in ball (0 : Phys) ρ, E.shiftedStress c a K (c + z) := by
  have hI := slotMean_integrableOn_shiftedStress E c a K hρ
  have hq : QuasiMeasurePreserving (fun z : Phys => c + z) volume volume :=
    (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving
  -- Prop N: the inner integrand is nonnegative on the chart ball, for every form-domain vector.
  have hNx := hq.ae hNE
  have hnonneg : ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      (∀ θ, SpectatorFormDomain E θ v) →
        0 ≤ ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v := by
    intro v hv
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae hNx, ae_restrict_mem measurableSet_ball] with x hx hxB
    have hd : ‖c + x - c‖ < a / 24 := by
      rw [add_sub_cancel_left]
      linarith [mem_ball_zero_iff.1 hxB]
    have h1 : -(D / a ^ 2) * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
          centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2 := hx c hsep hd v (hv _)
    have h2 : D / a ^ 2 * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
        K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v :=
      mul_le_mul_of_nonneg_right hK (countForm_nonneg _ _)
    show 0 ≤ E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
      centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2 +
        K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v
    linarith
  have hdom := hq.ae (ae_greenProjection_of_ae_cellMeasure _ E.column_mem_formDomain_receiver)
  -- B4 at `y = c + z` and B1: the inner integral is at most `m ρ³ W(c + z)`.
  have hup : ∀ᵐ z : Phys, z ∈ ball (0 : Phys) ρ →
      ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) (E.chartColumn c z) ≤
        slotMean_mass * ρ ^ 3 * E.shiftedStress c a K (c + z) := by
    filter_upwards [hq.ae (slotMean_ae E hNE), hq.ae hB1, hdom] with z h4 h1 hd hz
    have hz' : ‖c + z - c‖ < ρ := by
      rw [add_sub_cancel_left]
      exact mem_ball_zero_iff.1 hz
    have e1 : E.shiftedForm c a K (c + z)
        (E.column (greenProjection (Λ.supercell l hl) (c + z))) = E.shiftedStress c a K (c + z) :=
      h1 c a K
    have key : ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x)
          (E.column (greenProjection (Λ.supercell l hl) (c + z))) ≤
        slotMean_mass * ρ ^ 3 * E.shiftedForm c a K (c + z)
          (E.column (greenProjection (Λ.supercell l hl) (c + z))) :=
      (h4 c hsep ρ hρ hρa hz' K hK _ (hd _)).2
    rw [e1] at key
    exact key
  -- The inner integral, almost everywhere, as a sum of measurable functions of `z`.
  have heq : ∀ᵐ z : Phys, volume.real (ball (0 : Phys) ρ) *
        (E.rellichStress (greenProjection (Λ.supercell l hl) (c + z)) +
          K * E.chartCount c a (c + z)) +
      slotMean_offAt E c ρ (greenProjection (Λ.supercell l hl) (c + z))
        (E.column (greenProjection (Λ.supercell l hl) (c + z))) +
      (∫ x in ball (0 : Phys) ρ, centreCharge M c / ‖c + x - c‖) *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + z)) =
      ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) (E.chartColumn c z) := by
    filter_upwards [hdom, hq.ae (ae_greenProjection_of_ae_cellMeasure _ E.spectatorForm_column)]
      with z hd hs
    have hsz : E.spectatorForm (greenProjection (Λ.supercell l hl) (c + z))
        (E.column (greenProjection (Λ.supercell l hl) (c + z))) =
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + z)) := hs
    rw [← hsz]
    exact (slotMean_ball_eq E c a K ρ (hd _)).symm
  have hπ : QuasiMeasurePreserving
      (fun z : Phys => greenProjection (Λ.supercell l hl) (c + z)) volume μcell :=
    (quasiMeasurePreserving_greenProjection _).comp hq
  have m1 : AEStronglyMeasurable
      (fun z : Phys => E.rellichStress (greenProjection (Λ.supercell l hl) (c + z))) volume := by
    simpa only [Function.comp_def] using
      E.integrable_rellichStress_μcell.aestronglyMeasurable.comp_quasiMeasurePreserving hπ
  have m2 : AEStronglyMeasurable (fun z : Phys => E.chartCount c a (c + z)) volume := by
    simpa only [Function.comp_def] using
      (E.aemeasurable_chartCount c a).aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have m4 : AEStronglyMeasurable
      (fun z : Phys => E.rellichDensity (greenProjection (Λ.supercell l hl) (c + z))) volume :=
    (E.measurable_rellichDensity.comp
      ((measurable_greenProjection _).comp (measurable_const_add c))).aestronglyMeasurable
  have mg : AEStronglyMeasurable (fun z => ∫ x in ball (0 : Phys) ρ,
      E.shiftedForm c a K (c + x) (E.chartColumn c z)) volume :=
    ((((m1.add (m2.const_mul K)).const_mul _).add (slotMean_off_aesm E c ρ)).add
      (m4.const_mul _)).congr heq
  have hg : IntegrableOn (fun z => ∫ x in ball (0 : Phys) ρ,
      E.shiftedForm c a K (c + x) (E.chartColumn c z)) (ball (0 : Phys) ρ) := by
    refine Integrable.mono' (hI.const_mul (slotMean_mass * ρ ^ 3)) mg.restrict ?_
    filter_upwards [ae_restrict_of_ae hup, ae_restrict_of_ae hdom,
      ae_restrict_mem measurableSet_ball] with z hu hd hz
    exact (Real.norm_of_nonneg (hnonneg _ hd)).trans_le (hu hz)
  refine ⟨hI, hg, ?_⟩
  calc ∫ z in ball (0 : Phys) ρ, ∫ x in ball (0 : Phys) ρ,
        E.shiftedForm c a K (c + x) (E.chartColumn c z)
      ≤ ∫ z in ball (0 : Phys) ρ, slotMean_mass * ρ ^ 3 * E.shiftedStress c a K (c + z) := by
        refine setIntegral_mono_ae_restrict hg (hI.const_mul _) ?_
        filter_upwards [ae_restrict_of_ae hup, ae_restrict_mem measurableSet_ball] with z hu hz
        exact hu hz
    _ = slotMean_mass * ρ ^ 3 * ∫ z in ball (0 : Phys) ρ, E.shiftedStress c a K (c + z) :=
        integral_const_mul _ _

/-- **B5 from B1 (unscaled).** Given B1 (the shifted form of the column at
its own tag point is the shifted stress, almost everywhere), with Prop N's constant `D` and the
mass `C₀` of the unit profile (`slotMean_mass`): for every centre `c` with `ChartSeparated M c a`, every
`ρ > 0` with `4ρ ≤ a/24` and every `K ≥ D/a²`, the shifted stress is integrable on `B_ρ(0)`,
`z ↦ ∫_{B_ρ(0)} W^K_{c+x}[F(z)] dx` is integrable on `B_ρ(0)`, and
`∫_{B_ρ} ∫_{B_ρ} W^K_{c+x}[F(z)] dx dz ≤ C₀ ρ³ ∫_{B_ρ} W(c + z) dz`. -/
theorem offDiagonal_form_of_inputs
    (hB1 : ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl),
      ∀ᵐ y : Phys, ∀ (c : Phys) (a K : ℝ),
        E.shiftedForm c a K y (E.column (greenProjection (Λ.supercell l hl) y)) =
          E.shiftedStress c a K y) :
    ∃ D ≥ (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
    ChartSeparated M c a → ∀ ρ > (0 : ℝ), 4 * ρ ≤ a / 24 → ∀ K ≥ D / a ^ 2,
      IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρ) ∧
      IntegrableOn (fun z => ∫ x in ball (0 : Phys) ρ,
          E.shiftedForm c a K (c + x) (E.chartColumn c z)) (ball (0 : Phys) ρ) ∧
      ∫ z in ball (0 : Phys) ρ, ∫ x in ball (0 : Phys) ρ,
          E.shiftedForm c a K (c + x) (E.chartColumn c z) ≤
        C₀ * ρ ^ 3 * ∫ z in ball (0 : Phys) ρ, E.shiftedStress c a K (c + z) := by
  obtain ⟨D, hD, hNF⟩ := slotMean_propN
  refine ⟨D, hD, slotMean_mass, slotMean_mass_pos.le, fun {Λ a} ha => ?_⟩
  obtain ⟨L₀, hL⟩ := hNF ha
  exact ⟨L₀, fun l hl hle M E c hsep ρ hρ hρa K hK =>
    slotMean_offDiagonal E (hB1 E) (hL l hl hle E) hsep hρ hρa hK⟩

/-- **B5 (unscaled).** `offDiagonal_form_of_inputs` with B1
(`shiftedForm_column`). -/
theorem offDiagonal_form :
    ∃ D ≥ (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
    ChartSeparated M c a → ∀ ρ > (0 : ℝ), 4 * ρ ≤ a / 24 → ∀ K ≥ D / a ^ 2,
      IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρ) ∧
      IntegrableOn (fun z => ∫ x in ball (0 : Phys) ρ,
          E.shiftedForm c a K (c + x) (E.chartColumn c z)) (ball (0 : Phys) ρ) ∧
      ∫ z in ball (0 : Phys) ρ, ∫ x in ball (0 : Phys) ρ,
          E.shiftedForm c a K (c + x) (E.chartColumn c z) ≤
        C₀ * ρ ^ 3 * ∫ z in ball (0 : Phys) ρ, E.shiftedStress c a K (c + z) :=
  offDiagonal_form_of_inputs fun E => shiftedForm_column E

end Cell

end ThermalCrystals.Ground
