module

public import ThermalCrystals.Ground.ColumnChartEquation
public import ThermalCrystals.Ground.FrequencyBounds
public import ThermalCrystals.EuclideanCalculus
public import ThermalCrystals.Ground.TransportHoleLower

/-!
# The ball supermean of the shifted form

Throughout `S = Λ.supercell l hl`, `U = torusBall S c (2a)` is the ball of the count,
`W^K_y[v] = E.shiftedForm c a K y v` and `D` is the constant of the nuclear form bound
(`nuclear_form_lower`).

* `ae_shiftedForm_ball_le`: for almost every `y` near `c` and every `v` in the form domain at `y`, the average
  of `x ↦ W^K_{c+x}[v]` over `B_ρ(0)` is at most a constant times `W^K_y[v]`.
* `shiftedForm_ball_average_eq`: the inner integral `∫_{B_ρ(0)} W^K_{c+x}[F(z)] dx` in terms of the spectator
  form at the tag point, and `aestronglyMeasurable_coulombRemainder`: its measurability in `z`.

The smear `η_ρ(t) = (ρ³ m)⁻¹ s((9 - ‖t/ρ‖²)/5)` (`s` the smooth transition, `m` the mass of the unit
profile) is a smooth radial probability supported in `B_{3ρ}` and equal to `(ρ³ m)⁻¹` on `B_{2ρ}`.
The supermean inequality (`spectatorForm_add_pole_average_le`) at `y` with radius `3ρ` gives
`∫ η_ρ(t) W_{y+t}[v] dt ≤ W_y[v]` (the count term does not depend on the position of the tag and
`∫ η_ρ = 1`). The nuclear form bound at the points `y + t`,
`‖y + t - c‖ < 4ρ ≤ a/24`, with `K ≥ D/a²` and `countForm ≥ 0`, gives `W_{y+t}[v] ≥ 0` for almost
every `t` in the support of `η_ρ`. The ball `B_ρ(0)` in the chart coordinate `x = y - c + t` is
`B_ρ(c - y) ⊆ B_{2ρ}(0)` in `t`, where `η_ρ = (ρ³ m)⁻¹`.

For the measurability in `z`, the average of the spectator form with the indicator weight
of the ball (`GroundCell.integral_tagAverage_spectatorForm`) and the split of the Coulomb form
with the tag at `θ_z = greenProjection S (c + z)` give, almost everywhere,
`∫_{B_ρ} W^K_{c+x}[F(z)] dx = |B_ρ| (S(θ_z) + K C(c + z)) + Ψ(θ_z) + (∫_{B_ρ} Z/‖x‖) n(θ_z)`,
with `Ψ(θ) = ∫ (A(p) - |B_ρ| T(θ; p)) |F(θ)(p)|²`, `A` the ball average of the tag potential
`T`. After replacing the raw Green kernel by its measurable even representative (`evenGreen`,
equal almost everywhere at every difference that occurs) and the column by its entries
`columnFun`, `Ψ` is the integral of a jointly measurable function.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting Spectator

variable {Λ : Lattice}

/-! ## A radial smear of radius `3ρ`, constant on `B_{2ρ}` -/

/-- The unit profile `x ↦ s((9 - ‖x‖²)/5)`, `s` the smooth transition. -/
def plateauBump (x : Phys) : ℝ := Real.smoothTransition ((9 - ‖x‖ ^ 2) / 5)

private theorem plateauBump_contDiff : ContDiff ℝ ∞ plateauBump :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 5)

private theorem plateauBump_nonneg (x : Phys) : 0 ≤ plateauBump x :=
  Real.smoothTransition.nonneg _

private theorem plateauBump_eq_one {x : Phys} (hx : ‖x‖ ≤ 2) : plateauBump x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
  nlinarith [norm_nonneg x]

private theorem plateauBump_eq_zero {x : Phys} (hx : 3 ≤ ‖x‖) : plateauBump x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  nlinarith

private theorem plateauBump_support : Function.support plateauBump ⊆ ball 0 3 := by
  intro x hx
  rw [mem_ball_zero_iff]
  by_contra h
  exact hx (plateauBump_eq_zero (not_lt.1 h))

private theorem plateauBump_hasCompactSupport : HasCompactSupport plateauBump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 3)
    (plateauBump_support.trans ball_subset_closedBall)

/-- The mass of the unit profile. -/
def plateauBumpMass : ℝ := ∫ x, plateauBump x

theorem plateauBumpMass_pos : 0 < plateauBumpMass :=
  plateauBump_contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    plateauBump_hasCompactSupport plateauBump_nonneg (x := 0)
    (by rw [plateauBump_eq_one (by simp)]; norm_num)

/-- The smear `η_ρ(t) = (ρ³ m)⁻¹ s((9 - ‖t/ρ‖²)/5)`. -/
def plateauSmear (ρ : ℝ) (x : Phys) : ℝ :=
  (ρ ^ 3 * plateauBumpMass)⁻¹ * plateauBump (ρ⁻¹ • x)

theorem plateauSmear_greenSmear {ρ : ℝ} (hρ : 0 < ρ) :
    GreenSmear (3 * ρ) (plateauSmear ρ) := by
  have hs : ContDiff ℝ ∞ (fun x : Phys => ρ⁻¹ • x) := by fun_prop
  have hc : 0 < ρ ^ 3 * plateauBumpMass := mul_pos (pow_pos hρ 3) plateauBumpMass_pos
  have hsm : ContDiff ℝ ∞ (plateauSmear ρ) :=
    contDiff_const.mul (plateauBump_contDiff.comp hs)
  have hsupp : Function.support (plateauSmear ρ) ⊆ ball 0 (3 * ρ) := by
    intro x hx
    have hb : plateauBump (ρ⁻¹ • x) ≠ 0 := fun h => hx (by simp [plateauSmear, h])
    have h3 := mem_ball_zero_iff.1 (plateauBump_support hb)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), ← div_eq_inv_mul,
      div_lt_iff₀ hρ] at h3
    exact mem_ball_zero_iff.2 (by linarith)
  refine ⟨by positivity, hsm, ?_, ?_, hsupp, ?_⟩
  · intro x y h
    simp only [plateauSmear, plateauBump, norm_smul, h]
  · intro x
    exact mul_nonneg (inv_nonneg.2 hc.le) (plateauBump_nonneg _)
  · simp only [plateauSmear]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume plateauBump hρ.le,
      finrank_euclideanSpace_fin, smul_eq_mul]
    exact inv_mul_cancel₀ hc.ne'

theorem plateauSmear_eq_on_ball {ρ : ℝ} (hρ : 0 < ρ) {t : Phys} (ht : ‖t‖ ≤ 2 * ρ) :
    plateauSmear ρ t = (ρ ^ 3 * plateauBumpMass)⁻¹ := by
  rw [plateauSmear, plateauBump_eq_one, mul_one]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), ← div_eq_inv_mul, div_le_iff₀ hρ]
  linarith

/-! ## The ball supermean -/

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The ball supermean at one tag point.** Given the supermean inequality at `y` for the smear
`η_ρ` and the nuclear form bound at the points `y + t` (almost every `t`), the shifted form is
integrable on `B_ρ(0)` in the chart coordinate and its integral is at most `m ρ³ W^K_y[v]`. -/
private theorem shiftedForm_ball_integral_le (E : GroundCell M l hl) {D a K ρ : ℝ} {c y : Phys}
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) (hρ : 0 < ρ)
    (hρa : 4 * ρ ≤ a / 24) (hyc : ‖y - c‖ < ρ) (hK : D / a ^ 2 ≤ K)
    (hSH : Integrable (fun t => plateauSmear ρ t *
        (E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
          centreCharge M c / ‖y + t - c‖ * ‖v‖ ^ 2)) ∧
      ∫ t, plateauSmear ρ t *
          (E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
            centreCharge M c / ‖y + t - c‖ * ‖v‖ ^ 2) ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
          centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2)
    (hN : ∀ᵐ t : Phys, ‖y + t - c‖ < a / 24 →
      -(D / a ^ 2) * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
          centreCharge M c / ‖y + t - c‖ * ‖v‖ ^ 2) :
    IntegrableOn (fun x => E.shiftedForm c a K (c + x) v) (ball (0 : Phys) ρ) ∧
      ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v ≤
        plateauBumpMass * ρ ^ 3 * E.shiftedForm c a K y v := by
  set η := plateauSmear ρ with hηdef
  have hη := plateauSmear_greenSmear hρ
  set Kc := K * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v with hKc
  set Wh : Phys → ℝ := fun y' => E.shiftedForm c a K y' v with hWh
  have hWy : ∀ y', Wh y' = E.spectatorForm (greenProjection (Λ.supercell l hl) y') v +
      centreCharge M c / ‖y' - c‖ * ‖v‖ ^ 2 + Kc := fun _ => rfl
  -- The supermean inequality for the shifted form.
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
  -- The nuclear form bound: the shifted form is nonnegative on the support of the smear.
  have hcount := countForm_nonneg (torusBall (Λ.supercell l hl) c (2 * a)) v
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
    have h2 : D / a ^ 2 * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v ≤ Kc :=
      mul_le_mul_of_nonneg_right hK hcount
    refine mul_nonneg (hη.nonneg t) ?_
    rw [hWy]
    linarith
  -- On `B_ρ(c - y) ⊆ B_{2ρ}(0)` the smear is the constant `κ = (ρ³ m)⁻¹`.
  have hκ : 0 < ρ ^ 3 * plateauBumpMass := mul_pos (pow_pos hρ 3) plateauBumpMass_pos
  set d : Phys := c - y with hd
  have hball : ∀ t ∈ ball d ρ, η t = (ρ ^ 3 * plateauBumpMass)⁻¹ := fun t ht => by
    refine plateauSmear_eq_on_ball hρ ?_
    have h1 : ‖t - d‖ < ρ := by rwa [mem_ball, dist_eq_norm] at ht
    have h2 : ‖d‖ < ρ := by rw [hd, norm_sub_rev]; exact hyc
    have h3 : ‖t‖ ≤ ‖t - d‖ + ‖d‖ := by
      have e : t = (t - d) + d := by abel
      calc ‖t‖ = ‖(t - d) + d‖ := by rw [← e]
        _ ≤ ‖t - d‖ + ‖d‖ := norm_add_le _ _
    linarith
  have heq : EqOn (fun t => Wh (y + t)) (fun t => (ρ ^ 3 * plateauBumpMass) * (η t * Wh (y + t)))
      (ball d ρ) := fun t ht => by
    simp only
    rw [hball t ht, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  have hon : IntegrableOn (fun t => Wh (y + t)) (ball d ρ) :=
    ((hint.const_mul (ρ ^ 3 * plateauBumpMass)).integrableOn).congr_fun heq.symm measurableSet_ball
  have hle : ∫ t in ball d ρ, Wh (y + t) ≤ plateauBumpMass * ρ ^ 3 * Wh y := by
    rw [setIntegral_congr_fun measurableSet_ball heq, integral_const_mul]
    calc (ρ ^ 3 * plateauBumpMass) * ∫ t in ball d ρ, η t * Wh (y + t)
        ≤ (ρ ^ 3 * plateauBumpMass) * ∫ t, η t * Wh (y + t) :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hint hpos) hκ.le
      _ ≤ (ρ ^ 3 * plateauBumpMass) * Wh y := mul_le_mul_of_nonneg_left hmean hκ.le
      _ = plateauBumpMass * ρ ^ 3 * Wh y := by ring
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

/-- **The ball supermean for one ground cell**, from the nuclear form bound for that cell. -/
theorem ae_shiftedForm_ball_le (E : GroundCell M l hl) {D a : ℝ}
    (hNE : ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
        -(D / a ^ 2) * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v ≤
          E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
            centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2) :
    ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ∀ ρ > (0 : ℝ), 4 * ρ ≤ a / 24 →
      ‖y - c‖ < ρ → ∀ K ≥ D / a ^ 2,
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
        IntegrableOn (fun x => E.shiftedForm c a K (c + x) v) (ball (0 : Phys) ρ) ∧
        ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v ≤
          plateauBumpMass * ρ ^ 3 * E.shiftedForm c a K y v := by
  filter_upwards [spectatorForm_add_pole_average_le E] with y hSH
  intro c hsep ρ hρ hρa hyc K hK v hv
  have hya : ‖y - c‖ + 3 * ρ ≤ a := by linarith
  have hN : ∀ᵐ t : Phys, ‖y + t - c‖ < a / 24 →
      -(D / a ^ 2) * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
          centreCharge M c / ‖y + t - c‖ * ‖v‖ ^ 2 := by
    filter_upwards [(measurePreserving_add_left (volume : Measure Phys) y).quasiMeasurePreserving.ae
      hNE] with t ht hd
    exact ht c hsep hd v (spectatorFormDomain_of_tag E _ _ v hv)
  exact shiftedForm_ball_integral_le E v hρ hρa hyc hK
    (hSH c a hsep (3 * ρ) (plateauSmear ρ) (plateauSmear_greenSmear hρ) hya v hv) hN

/-! ## The inner integral over a ball -/

/-- On `B_ρ(0)` the Gaussian weight of radius `ρ` is at least `e^{-1/2}`, so the shifted stress
is integrable there (`GroundCell.integrable_countForm_weight` with the cutoff `1`). -/
theorem shiftedStress_integrableOn_ball (E : GroundCell M l hl) (c : Phys)
    (a K : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρ) := by
  have hw := (E.integrable_countForm_weight c a K hρ (χ₀ := fun _ => 1) continuous_const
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

/-- The tag potential of a measurable kernel is jointly measurable in the positions of the tag and
of the spectators. -/
private theorem measurable_tagPotential {H : Cell → ℝ} (hH : Measurable H) :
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

/-- The integral `A(p) = ∫ 1_{B_ρ}(t) T(greenProjection S (c + t); p) dt` of the tag potential over
the positions of the tag in the chart ball. -/
def tagPotentialBallIntegral (E : GroundCell M l hl) (c : Phys) (ρ : ℝ)
    (p : ColumnIndex (spectators M l)) : ℝ :=
  ∫ t, (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t *
    tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) (c + t)) p.2.2

/-- The integral does not depend on the null set where the raw kernel differs from its measurable
even representative; so it is measurable. -/
private theorem tagPotentialBallIntegral_eq (E : GroundCell M l hl) (c : Phys) (ρ : ℝ) :
    tagPotentialBallIntegral E c ρ = fun p => ∫ t, (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t *
      tagPotential M l hl (evenGreen E.cell.green_eq)
        (greenProjection (Λ.supercell l hl) (c + t)) p.2.2 := by
  funext p
  unfold tagPotentialBallIntegral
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

private theorem measurable_tagPotentialBallIntegral (E : GroundCell M l hl) (c : Phys) (ρ : ℝ) :
    StronglyMeasurable (tagPotentialBallIntegral E c ρ) := by
  rw [tagPotentialBallIntegral_eq]
  have hT := measurable_tagPotential (M := M) (hl := hl)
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
def coulombRemainder (E : GroundCell M l hl) (c : Phys) (ρ : ℝ) (θ : Cell)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : ℝ :=
  ∫ p, (tagPotentialBallIntegral E c ρ p - volume.real (ball (0 : Phys) ρ) *
      tagPotential M l hl E.cell.green θ p.2.2) * ‖v p‖ ^ 2
    ∂columnMeasure (Λ.supercell l hl) (spectators M l)

/-- `z ↦ Ψ(θ_z, F(θ_z))`, `θ_z = greenProjection S (c + z)`, is almost everywhere strongly
measurable: almost everywhere it is the integral over the column index of a jointly measurable
function (the entries `columnFun` of the column and the measurable even representative of the
kernel). -/
theorem aestronglyMeasurable_coulombRemainder (E : GroundCell M l hl) (c : Phys) (ρ : ℝ) :
    AEStronglyMeasurable
      (fun z : Phys => coulombRemainder E c ρ (greenProjection (Λ.supercell l hl) (c + z))
        (E.column (greenProjection (Λ.supercell l hl) (c + z)))) volume := by
  let _ := M.fintypeSite
  have hG := E.cell.green_eq
  have hπ : Measurable fun z : Phys => greenProjection (Λ.supercell l hl) (c + z) :=
    (measurable_greenProjection _).comp (measurable_const_add c)
  have hA := (measurable_tagPotentialBallIntegral E c ρ).measurable
  have hT := measurable_tagPotential (M := M) (hl := hl) (evenGreen_measurable hG)
  have h1 : Measurable (fun θp : Cell × ColumnIndex (spectators M l) =>
      tagPotentialBallIntegral E c ρ θp.2) := hA.comp measurable_snd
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
      (p : ColumnIndex (spectators M l)) => (tagPotentialBallIntegral E c ρ p -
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
      (quasiMeasurePreserving_position_sub (Λ.supercell l hl) _).comp
        ((Measure.quasiMeasurePreserving_eval _ k).comp hq)
    filter_upwards [hf'.ae_eq_comp (evenGreen_ae hG)] with p hp
    exact hp
  simp only [Function.comp_apply]
  unfold coulombRemainder
  refine integral_congr_ae ?_
  filter_upwards [hF, ae_all_iff.2 hk] with p h1 h2
  rw [h1, tagPotential_congr M hl (fun k => h2 k) (fun j s => hnz j s)]

/-- **The chart-ball average of the shifted form on one vector.** For `v` in the form domain
at a point `θ₀`,
`∫_{B_ρ(0)} W^K_{c+x}[v] dx = |B_ρ| (𝔳_{θ₀}[v] + K C[v]) + ∫ (A - |B_ρ| T(θ₀)) |v|²
  + (∫_{B_ρ(0)} Z/‖x‖ dx) ‖v‖²`. This is the average of the spectator form
(`GroundCell.integral_tagAverage_spectatorForm`) with the indicator weight of the ball, and
the split of the Coulomb form at `θ₀`. -/
theorem shiftedForm_ball_average_eq (E : GroundCell M l hl) (c : Phys) (a K ρ : ℝ) {θ₀ : Cell}
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)} (hv : SpectatorFormDomain E θ₀ v) :
    ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v =
      volume.real (ball (0 : Phys) ρ) * (E.spectatorForm θ₀ v +
          K * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v) +
        coulombRemainder E c ρ θ₀ v +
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
  have i1 := hindI _ (E.integrable_tagAverage_spectatorForm hv c hw hB hR)
  have e1 := E.integral_tagAverage_spectatorForm hv c hw hB hR
  rw [hind, hV] at e1
  have i2 : IntegrableOn (fun x : Phys => centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2)
      (ball (0 : Phys) ρ) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_inv_norm_ball ρ).mul_const (centreCharge M c * ‖v‖ ^ 2))
      (fun x _ => ?_) measurableSet_ball
    simp only [add_sub_cancel_left]
    ring
  have i3 : IntegrableOn
      (fun _ : Phys => K * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v)
      (ball (0 : Phys) ρ) := integrableOn_const measure_ball_lt_top.ne
  have htot : ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v =
      (∫ x in ball (0 : Phys) ρ, E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v) +
        (∫ x in ball (0 : Phys) ρ, centreCharge M c / ‖c + x - c‖) * ‖v‖ ^ 2 +
        volume.real (ball (0 : Phys) ρ) *
          (K * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v) := by
    have e : ∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v =
        ∫ x in ball (0 : Phys) ρ,
          ((E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
            centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2) +
              K * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v) := rfl
    have i12 : IntegrableOn (fun x : Phys =>
        E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
          centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2) (ball (0 : Phys) ρ) := i1.add i2
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_mul_const, setIntegral_const,
      smul_eq_mul]
  have iQ := integrable_tagAverage_tagPotential_column E c hw hB hR v
  have iT := E.integrable_tagPotential_column hv
  have hΨ : coulombRemainder E c ρ θ₀ v =
      (∫ p, (∫ t, (ball (0 : Phys) ρ).indicator (1 : Phys → ℝ) t *
          tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) (c + t)) p.2.2) *
            ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
        volume.real (ball (0 : Phys) ρ) * ∫ p, tagPotential M l hl E.cell.green θ₀ p.2.2 *
          ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
    rw [← integral_const_mul, ← integral_sub iQ (iT.const_mul _)]
    unfold coulombRemainder tagPotentialBallIntegral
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

end Cell

end ThermalCrystals.Ground
