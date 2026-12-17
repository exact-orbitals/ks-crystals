import ThermalCrystals.Ground.SlotHarmonicInterface
import ThermalCrystals.Ground.SlotBallMass
import ThermalCrystals.Ground.SlotLocalBounds
import ThermalCrystals.Ground.FrequencyBounds

/-!
# slot harmonicity along a tangent diagonal

* `slotHarm_integrableOn_shiftedStress`: the shifted stress `W = S + Z n/|x| + K C` is integrable
  on every ball about the centre.
* `diagonal_form_vanish` (C3): along a tangent diagonal, `r_i²/M ∫_{B_{B r_i}} W → 0`. Proof:
  (F3) at aperture `B` bounds the frequency derivative on `[r, 2r]` from below by
  `κ r/(2^{3+2N*} M(r)) ∫_{B_{Br}} W - C - C B_log` (`W ≥ 0` a.e. near the centre by Prop N, and
  doubling (F1)); the mean value inequality gives
  `r²/M(r) ∫_{B_{Br}} W ≤ (2^{3+2N*}/κ) (N(2r) - N(r) + C' r)`, and the frequency differences
  tend to `ℓ - ℓ = 0` along the diagonal.
* `slot_harmonic_of_inputs` (C5): along every tangent diagonal, for all tests,
  `Λ_i(Δφ, h) → 0` and `Λ_i(φ, Δh) → 0` for the tangent family, from the scaled pairing bound
  (B8), stated as a hypothesis with the body of its statement; C3 (`diagonal_form_vanish`), the
  Hardy pole bound C2 (`pole_square`) and the diagonal count estimate C4
  (`diagonal_count_vanish`, both in `SlotLocalBounds`) are used directly.
* `slot_harmonic_harm_of_inputs`: the composition with `harm_of_slot_limits`, giving the
  harmonic-tangent hypothesis `harm` for a limit form along a subsequence.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

/-! ## Finite-volume facts about the shifted stress -/

section Cell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The shifted stress is integrable on every ball** about the centre:
`x ↦ W(c + x) = S + Z n/|x| + K C` is integrable on `B_ρ(0)` for every `ρ`. It is integrable
against the Gaussian `k_1` (`GroundCell.freqAsm_integrable_weight` with the cutoff `1`), and
`k_1⁻¹` is bounded on the ball. -/
theorem slotHarm_integrableOn_shiftedStress (E : GroundCell M l hl) (c : Phys) (a K ρ : ℝ) :
    IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρ) := by
  have hw := (E.freqAsm_integrable_weight c a K one_pos (χ₀ := fun _ => (1 : ℝ))
    continuous_const (fun _ => zero_le_one) (fun _ => le_rfl)).2.2.2
  have hkc : Continuous fun x : Phys => gaussKernel 1 x := by unfold gaussKernel; fun_prop
  have hki : Continuous fun x : Phys => (gaussKernel 1 x)⁻¹ :=
    hkc.inv₀ fun x => (gaussKernel_pos 1 x).ne'
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall (0 : Phys) ρ).exists_bound_of_continuousOn
    hki.continuousOn
  have hb : ∀ᵐ x ∂(volume.restrict (ball (0 : Phys) ρ)), ‖(gaussKernel 1 x)⁻¹‖ ≤ Cb := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hCb x (ball_subset_closedBall hx)
  have h := (hw.integrableOn (s := ball (0 : Phys) ρ)).bdd_mul hki.aestronglyMeasurable hb
  refine h.congr (ae_of_all _ fun x => ?_)
  change (gaussKernel 1 x)⁻¹ * (gaussKernel 1 x * 1 * E.shiftedStress c a K (c + x)) =
    E.shiftedStress c a K (c + x)
  rw [mul_one, ← mul_assoc, inv_mul_cancel₀ (gaussKernel_pos 1 x).ne', one_mul]

/-- Prop N in density form at the receivers `c + x` gives `W ≥ 0` a.e. on `B_{a/24}(0)` for every
count coefficient `K ≥ D/a²`. -/
private theorem slotHarm_ae_nonneg (E : GroundCell M l hl) (c : Phys) {a D K : ℝ}
    (hK : D / a ^ 2 ≤ K)
    (hN : ∀ᵐ y : Phys, ‖y - c‖ < a / 24 →
      -(D / a ^ 2) * E.chartCount c a y ≤
        E.rellichStress (greenProjection (Λ.supercell l hl) y) +
          centreCharge M c / ‖y - c‖ * E.rellichDensity (greenProjection (Λ.supercell l hl) y)) :
    ∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ E.shiftedStress c a K (c + x) := by
  have hN' := (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae hN
  filter_upwards [hN'] with x hx hxa
  have hy : ‖(c + x) - c‖ < a / 24 := by rwa [add_sub_cancel_left]
  have h1 := hx hy
  have hC0 : 0 ≤ E.chartCount c a (c + x) := countForm_nonneg _ _
  have h2 : D / a ^ 2 * E.chartCount c a (c + x) ≤ K * E.chartCount c a (c + x) :=
    mul_le_mul_of_nonneg_right hK hC0
  unfold GroundCell.shiftedStress
  linarith

/-- The ball integrals of an a.e. nonnegative shifted stress increase with the radius, and are
nonnegative. -/
private theorem slotHarm_ball_mono (E : GroundCell M l hl) (c : Phys) {a K ρ ρ' : ℝ}
    (hρ : ρ ≤ ρ') (hρ' : ρ' ≤ a / 24)
    (hpos : ∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ E.shiftedStress c a K (c + x)) :
    0 ≤ ∫ x in ball (0 : Phys) ρ, E.shiftedStress c a K (c + x) ∧
      ∫ x in ball (0 : Phys) ρ, E.shiftedStress c a K (c + x) ≤
        ∫ x in ball (0 : Phys) ρ', E.shiftedStress c a K (c + x) := by
  have hnn : ∀ s : ℝ, s ≤ a / 24 → ∀ᵐ x ∂(volume.restrict (ball (0 : Phys) s)),
      0 ≤ E.shiftedStress c a K (c + x) := fun s hs => by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hpos] with x hx h
    rw [mem_ball_zero_iff] at hx
    exact h (lt_of_lt_of_le hx hs)
  exact ⟨setIntegral_nonneg_of_ae_restrict (hnn ρ (hρ.trans hρ')),
    setIntegral_mono_set (slotHarm_integrableOn_shiftedStress E c a K ρ') (hnn ρ' hρ')
      (ae_of_all _ fun x hx => ball_subset_ball hρ hx)⟩

end Cell

/-! ## The window estimate -/

/-- **The window estimate** (mean value inequality on `[ρ, 2ρ]`). If on the window the mass `m`
is positive and at most `Q m(ρ)`, the form integral `I` is at least `I(ρ) ≥ 0`, and every
derivative value of `f` at `t` is at least `κ t/m(t) I(t) - C₀`, then
`ρ²/m(ρ) I(ρ) ≤ (Q/κ) (f(2ρ) - f(ρ) + C₀ ρ)`. -/
private theorem slotHarm_window {f m I : ℝ → ℝ} {ρ κ C₀ Q : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hQ : 0 < Q) (hm : ∀ t, ρ ≤ t → t ≤ 2 * ρ → 0 < m t)
    (hmQ : ∀ t, ρ ≤ t → t ≤ 2 * ρ → m t ≤ Q * m ρ)
    (hI0 : 0 ≤ I ρ) (hI : ∀ t, ρ ≤ t → t ≤ 2 * ρ → I ρ ≤ I t)
    (hdiff : ∀ t, ρ ≤ t → t ≤ 2 * ρ → ∃ D, HasDerivAt f D t)
    (hlow : ∀ t, ρ ≤ t → t ≤ 2 * ρ → ∀ D, HasDerivAt f D t → κ * t / m t * I t - C₀ ≤ D) :
    ρ ^ 2 / m ρ * I ρ ≤ Q / κ * (f (2 * ρ) - f ρ + C₀ * ρ) := by
  have hmρ : 0 < m ρ := hm ρ le_rfl (by linarith)
  set L := κ * ρ / (Q * m ρ) * I ρ - C₀ with hL
  have hLD : ∀ t, ρ ≤ t → t ≤ 2 * ρ → ∀ D, HasDerivAt f D t → L ≤ D := by
    intro t h1 h2 D hD
    have hmt := hm t h1 h2
    have hcoef : κ * ρ / (Q * m ρ) ≤ κ * t / m t := by
      rw [div_le_div_iff₀ (mul_pos hQ hmρ) hmt]
      have := mul_le_mul h1 (hmQ t h1 h2) hmt.le (by linarith)
      nlinarith
    have hc0 : 0 ≤ κ * t / m t := div_nonneg (by nlinarith) hmt.le
    have := hlow t h1 h2 D hD
    have e1 := mul_le_mul_of_nonneg_right hcoef hI0
    have e2 := mul_le_mul_of_nonneg_left (hI t h1 h2) hc0
    linarith
  have hmvt := (convex_Icc ρ (2 * ρ)).mul_sub_le_image_sub_of_le_deriv (f := f) (C := L)
    (fun t ht => by
      obtain ⟨D, hD⟩ := hdiff t ht.1 ht.2
      exact hD.continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      obtain ⟨D, hD⟩ := hdiff t ht'.1 ht'.2
      exact hD.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      obtain ⟨D, hD⟩ := hdiff t ht'.1 ht'.2
      rw [hD.deriv]
      exact hLD t ht'.1 ht'.2 D hD)
    ρ ⟨le_rfl, by linarith⟩ (2 * ρ) ⟨by linarith, le_rfl⟩ (by linarith)
  have hmain : κ * ρ ^ 2 / (Q * m ρ) * I ρ ≤ f (2 * ρ) - f ρ + C₀ * ρ := by
    have e : L * (2 * ρ - ρ) = κ * ρ ^ 2 / (Q * m ρ) * I ρ - C₀ * ρ := by
      rw [hL]; field_simp; ring
    linarith
  have e : ρ ^ 2 / m ρ * I ρ = Q / κ * (κ * ρ ^ 2 / (Q * m ρ) * I ρ) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hmain (div_nonneg hQ.le hκ.le)

/-! ## C3: the diagonal form estimate -/

/-- **Diagonal W estimate along a tangent diagonal** (C3). With Prop N's constant `D`, for every count coefficient `K ≥ D/a²` and every
aperture `B > 0`, `r_i²/M_{j_i}(r_i) ∫_{B_{B r_i}} W_{j_i} → 0` along every tangent diagonal
`(r, j)`. -/
theorem diagonal_form_vanish :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} (M : NeutralMotif Λ), GroundCountExpMoment M →
      GroundUniformH2 M → GroundUniformTagKinetic M →
      ∀ (c : Phys) (a : ℝ), 0 < a → ChartSeparated M c a →
      ∀ G : GroundSequence M, G.Anchored c (a / 96) →
      ∀ K ≥ D / a ^ 2, ∀ (ℓ : ℝ) (r : ℕ → ℝ) (j : ℕ → ℕ), G.TangentDiagonal c ℓ r j →
      ∀ B > (0 : ℝ),
        Tendsto (fun i => r i ^ 2 / G.mass c (j i) (r i) *
            ∫ x in ball (0 : Phys) (B * r i), (G.ensemble (j i)).shiftedStress c a K (c + x))
          atTop (𝓝 0) := by
  obtain ⟨D, hD, hN⟩ := nuclear_form_lower
  refine ⟨D, hD, fun {Λ} M hmom hH hT c a ha hsep G hanc K hK ℓ r j hd B hB => ?_⟩
  obtain ⟨L₀, hL⟩ := hN (Λ := Λ) ha
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  obtain ⟨Nstar, hN0, r₁, hr₁, m₀, -, hF1⟩ := frequency_ceiling M hmom hH hT c a ha hsep G hanc
  obtain ⟨κ, hκ, C, hC, r₃, hr₃, hF3⟩ :=
    frequency_form_lower M hmom hH hT c a ha hsep G hanc K hK0 B hB
  obtain ⟨Cb, -, hlog⟩ := Ground.freqAsm_mul_log_le r₃
  set p : ℝ := 3 + 2 * Nstar with hp
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  set Q : ℝ := (2 : ℝ) ^ p with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos two_pos p
  set I : ℕ → ℝ → ℝ := fun j' t =>
    ∫ x in ball (0 : Phys) (B * t), (G.ensemble j').shiftedStress c a K (c + x) with hI
  -- The estimate for one member, at every admissible radius.
  have key : ∀ᶠ j' in atTop, ∀ ρ, 0 < ρ → 2 * ρ ≤ r₁ → 2 * ρ ≤ r₃ → B * (2 * ρ) ≤ a / 24 →
      0 ≤ ρ ^ 2 / G.mass c j' ρ * I j' ρ ∧
        ρ ^ 2 / G.mass c j' ρ * I j' ρ ≤
          Q / κ * (G.freq c j' (2 * ρ) - G.freq c j' ρ + (C + C * Cb) * ρ) := by
    filter_upwards [hF1, hF3, G.size_tendsto.eventually_ge_atTop L₀] with j' h1 h3 hj'
    intro ρ hρ h2r₁ h2r₃ h2a
    set E := G.ensemble j'
    have hpos : ∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ E.shiftedStress c a K (c + x) :=
      slotHarm_ae_nonneg E c hK ((hL (G.size j') (G.size_pos j') hj' E).mono
        fun y hy hyc => (hy c hsep hyc).2)
    have hmpos : ∀ t, 0 < t → 0 < G.mass c j' t := fun t ht =>
      ENNReal.toReal_pos (E.gaussMass_pos c t).ne' (E.gaussMass_lt_top c ht).ne
    have hmono : ∀ t, ρ ≤ t → t ≤ 2 * ρ → 0 ≤ I j' ρ ∧ I j' ρ ≤ I j' t := fun t ht1 ht2 =>
      slotHarm_ball_mono E c (mul_le_mul_of_nonneg_left ht1 hB.le)
        ((mul_le_mul_of_nonneg_left ht2 hB.le).trans h2a) hpos
    have hwin := slotHarm_window (f := G.freq c j') (m := G.mass c j') (I := I j') (ρ := ρ)
      (κ := κ) (C₀ := C + C * Cb) (Q := Q) hρ hκ hQ0
      (fun t ht1 _ => hmpos t (hρ.trans_le ht1))
      (fun t ht1 ht2 => by
        have hs1 : 1 ≤ t / ρ := (one_le_div hρ).2 ht1
        have hs2 : t / ρ ≤ 2 := (div_le_iff₀ hρ).2 (by linarith)
        have hsr : t / ρ * ρ = t := div_mul_cancel₀ t hρ.ne'
        have hd2 := h1.2.1 ρ (t / ρ) hρ hs1 (by rw [hsr]; linarith)
        rw [hsr] at hd2
        have hsp : (t / ρ) ^ p ≤ Q :=
          Real.rpow_le_rpow (by positivity) hs2 hp0
        exact hd2.trans (mul_le_mul_of_nonneg_right hsp (hmpos ρ hρ).le))
      (hmono ρ le_rfl (by linarith)).1 (fun t ht1 ht2 => (hmono t ht1 ht2).2)
      (fun t ht1 _ => by
        obtain ⟨D', hD', -⟩ := E.hasDerivAt_frequency_gaussMass c (hρ.trans_le ht1)
        exact ⟨D', hD'⟩)
      (fun t ht1 ht2 D' hD' => by
        have ht := hρ.trans_le ht1
        have hlow := h3 t ht (by linarith) D' hD'
        have hlg := hlog t ht (by linarith)
        have : C * t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ C * Cb := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlg hC
        change κ * t / G.mass c j' t * I j' t - (C + C * Cb) ≤ D'
        linarith)
    exact ⟨mul_nonneg (div_nonneg (sq_nonneg ρ) (hmpos ρ hρ).le) (hmono ρ le_rfl (by linarith)).1,
      hwin⟩
  -- Along the diagonal.
  have hr0 := hd.radius_tendsto
  have ev : ∀ᶠ i in atTop, 0 ≤ r i ^ 2 / G.mass c (j i) (r i) * I (j i) (r i) ∧
      r i ^ 2 / G.mass c (j i) (r i) * I (j i) (r i) ≤
        Q / κ * (G.freq c (j i) (2 * r i) - G.freq c (j i) (r i) + (C + C * Cb) * r i) := by
    have hδ : 0 < min (min (r₁ / 2) (r₃ / 2)) (a / 24 / (2 * B)) := by positivity
    filter_upwards [hd.index_tendsto.eventually key, hr0.eventually (gt_mem_nhds hδ)]
      with i hi hri
    have hri1 : r i < r₁ / 2 := hri.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hri3 : r i < r₃ / 2 := hri.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hria : r i < a / 24 / (2 * B) := hri.trans_le (min_le_right _ _)
    have hBa : B * (2 * r i) ≤ a / 24 := by
      rw [lt_div_iff₀ (by positivity)] at hria
      linarith
    exact hi (r i) (hd.radius_pos i) (by linarith) (by linarith) hBa
  have hup : Tendsto (fun i =>
      Q / κ * (G.freq c (j i) (2 * r i) - G.freq c (j i) (r i) + (C + C * Cb) * r i))
      atTop (𝓝 0) := by
    have h2 := hd.freq_tendsto 2 two_pos
    have h1 : Tendsto (fun i => G.freq c (j i) (r i)) atTop (𝓝 ℓ) :=
      (hd.freq_tendsto 1 one_pos).congr fun i => by rw [one_mul]
    have h := ((h2.sub h1).add (hr0.const_mul (C + C * Cb))).const_mul (Q / κ)
    rwa [sub_self, mul_zero, add_zero, mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (ev.mono fun i hi => hi.1) (ev.mono fun i hi => hi.2)

/-! ## C5: slot harmonicity -/

/-- A test is supported in a ball of positive radius and is bounded. -/
private theorem slotHarm_test_data {φ : Space → ℂ} (hφ : IsTest φ) :
    ∃ R > (0 : ℝ), tsupport φ ⊆ ball 0 R ∧ ∃ Cφ : ℝ, ∀ x, ‖φ x‖ ≤ Cφ := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (0 : Space)).1 hφ.2.isCompact.isBounded
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    hR.trans (ball_subset_ball (le_max_left _ _)), ?_⟩
  exact hφ.1.continuous.bounded_above_of_compact_support hφ.2

/-- **The pole factor vanishes**: if `0 ≤ X_i ≤ X`, `0 ≤ Y_i ≤ Y` eventually and `r_i → 0`, then
`Z r_i √X_i √Y_i → 0`. -/
private theorem slotHarm_pole_tendsto {r X Y : ℕ → ℝ} {Z Xb Yb : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hr0 : ∀ i, 0 < r i)
    (hX : ∀ᶠ i in atTop, X i ≤ Xb) (hY : ∀ᶠ i in atTop, Y i ≤ Yb) :
    Tendsto (fun i => Z * r i * Real.sqrt (X i) * Real.sqrt (Y i)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => |Z| * r i * Real.sqrt Xb * Real.sqrt Yb) atTop (𝓝 0) := by
    have h := ((hr.const_mul |Z|).mul_const (Real.sqrt Xb)).mul_const (Real.sqrt Yb)
    rwa [mul_zero, zero_mul, zero_mul] at h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hX, hY] with i hXi hYi
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (hr0 i),
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := Real.sqrt_le_sqrt hXi
  have h2 := Real.sqrt_le_sqrt hYi
  have hZr : 0 ≤ |Z| * r i := mul_nonneg (abs_nonneg Z) (hr0 i).le
  calc |Z| * r i * Real.sqrt (X i) * Real.sqrt (Y i)
      ≤ |Z| * r i * Real.sqrt Xb * Real.sqrt (Y i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hZr) (Real.sqrt_nonneg _)
    _ ≤ |Z| * r i * Real.sqrt Xb * Real.sqrt Yb :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hZr (Real.sqrt_nonneg _))

/-- **Slot harmonicity from the input B8.** Along every tangent diagonal, for all tests,
`Λ_i(Δφ, h) → 0` and `Λ_i(φ, Δh) → 0` for the tangent family in the common Hilbert space. `hB8`
is the scaled pairing bound (B8, `scaled_pairing_bound_statement`); C3 is `diagonal_form_vanish`,
C2 is `pole_square` and C4 is `diagonal_count_vanish`. Proof: B8 with `B` a support radius of
`φ, h` and `Cφ, Ch` their sup norms, at `K = max(D₈, D₃)/a²`; the form term vanishes by C3, the
count term by C4, and the pole factor
`Z r_i (∫n/M)^{1/2} (r_i² ∫n/|x|²/M)^{1/2} ≤ |Z| r_i e^{B²/4} C₂^{1/2}` by B6
(`ball_mass_le_gauss`) and C2. -/
theorem slot_harmonic_of_inputs
    (hB8 : ∃ D ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∃ ρ₀ > (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ K ≥ D / a ^ 2, ∀ B > (0 : ℝ), ∀ r > (0 : ℝ),
        4 * (B * r) ≤ a / 24 → B * r ≤ ρ₀ →
      ∀ φ h : Space → ℂ, IsTest φ → IsTest h →
        tsupport φ ⊆ ball 0 B → tsupport h ⊆ ball 0 B →
      ∀ Cφ Ch : ℝ, (∀ x, ‖φ x‖ ≤ Cφ) → (∀ x, ‖h x‖ ≤ Ch) →
        let m := (E.gaussMass c r).toReal
        let n : Phys → ℝ :=
          fun x => E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))
        let bound := C₁ * B ^ 3 * Cφ * Ch *
          (r ^ 2 / m * (∫ x in ball (0 : Phys) (B * r), E.shiftedStress c a K (c + x)) +
            K * (r ^ 2 / m * ∫ x in ball (0 : Phys) (B * r), E.chartCount c a (c + x)) +
            centreCharge M c * r * Real.sqrt ((∫ x in ball (0 : Phys) (B * r), n x) / m) *
              Real.sqrt (r ^ 2 * (∫ x in ball (0 : Phys) (B * r), n x / ‖x‖ ^ 2) / m))
        ‖pairForm (E.scaledColumn c r) (Δ φ) h‖ ≤ bound ∧
          ‖pairForm (E.scaledColumn c r) φ (Δ h)‖ ≤ bound) :
    ∀ {Λ : Lattice} (M : NeutralMotif Λ), GroundCountExpMoment M → GroundUniformH2 M →
      GroundUniformTagKinetic M →
      ∀ (c : Phys) (a : ℝ), 0 < a → ChartSeparated M c a →
      ∀ G : GroundSequence M, G.Anchored c (a / 96) →
      ∀ (ℓ : ℝ) (r : ℕ → ℝ) (j : ℕ → ℕ), G.TangentDiagonal c ℓ r j →
      ∀ φ h : Space → ℂ, IsTest φ → IsTest h →
        Tendsto (fun i => pairForm (G.tangentColumn c r j i) (Δ φ) h) atTop (𝓝 0) ∧
          Tendsto (fun i => pairForm (G.tangentColumn c r j i) φ (Δ h)) atTop (𝓝 0) := by
  intro Λ M hmom hH hT c a ha hsep G hanc ℓ r j hd φ h hφ hh
  obtain ⟨D₈, -, C₁, -, h8⟩ := hB8
  obtain ⟨D₃, -, h3⟩ := diagonal_form_vanish
  obtain ⟨L₀, ρ₀, hρ₀, h8a⟩ := h8 (Λ := Λ) ha
  obtain ⟨Rφ, hRφ, hsφ, Cφ, hCφ⟩ := slotHarm_test_data hφ
  obtain ⟨Rh, hRh, hsh, Ch, hCh⟩ := slotHarm_test_data hh
  set B := max Rφ Rh with hBdef
  have hB : 0 < B := lt_of_lt_of_le hRφ (le_max_left _ _)
  have hsφ' : tsupport φ ⊆ ball 0 B := hsφ.trans (ball_subset_ball (le_max_left _ _))
  have hsh' : tsupport h ⊆ ball 0 B := hsh.trans (ball_subset_ball (le_max_right _ _))
  set K := max D₈ D₃ / a ^ 2 with hKdef
  have hK8 : K ≥ D₈ / a ^ 2 := by rw [hKdef]; gcongr; exact le_max_left _ _
  have hK3 : K ≥ D₃ / a ^ 2 := by rw [hKdef]; gcongr; exact le_max_right _ _
  obtain ⟨C₂, -, r₂, hr₂, hC2ev⟩ := pole_square M hmom hH hT c a ha hsep G hanc B hB
  have hT1 := h3 M hmom hH hT c a ha hsep G hanc K hK3 ℓ r j hd B hB
  have hT2 := diagonal_count_vanish M hmom hH hT c a ha hsep G hanc ℓ r j hd B hB
  -- The terms of the bound along the diagonal.
  set m : ℕ → ℝ := fun i => G.mass c (j i) (r i) with hm
  set nb : ℕ → Phys → ℝ := fun i x => (G.ensemble (j i)).rellichDensity
    (greenProjection (Λ.supercell (G.size (j i)) (G.size_pos (j i))) (c + x)) with hnb
  set X : ℕ → ℝ := fun i => (∫ x in ball (0 : Phys) (B * r i), nb i x) / m i with hX
  set Y : ℕ → ℝ := fun i => r i ^ 2 * (∫ x in ball (0 : Phys) (B * r i), nb i x / ‖x‖ ^ 2) / m i
    with hY
  have hmpos : ∀ i, 0 < m i := fun i =>
    ENNReal.toReal_pos ((G.ensemble (j i)).gaussMass_pos c (r i)).ne'
      ((G.ensemble (j i)).gaussMass_lt_top c (hd.radius_pos i)).ne
  have hXb : ∀ᶠ i in atTop, X i ≤ Real.exp (B ^ 2 / 2) := Eventually.of_forall fun i => by
    rw [hX, div_le_iff₀ (hmpos i)]
    exact (ball_mass_le_gauss (G.ensemble (j i)) c B (r i) (hd.radius_pos i)).2
  have hYb : ∀ᶠ i in atTop, Y i ≤ C₂ := by
    filter_upwards [hd.index_tendsto.eventually hC2ev, hd.radius_tendsto.eventually
      (gt_mem_nhds hr₂)] with i hi hri
    rw [hY, div_le_iff₀ (hmpos i)]
    exact (hi (r i) (hd.radius_pos i) hri.le).2
  have hP := slotHarm_pole_tendsto (Z := centreCharge M c) hd.radius_tendsto hd.radius_pos hXb hYb
  set bnd : ℕ → ℝ := fun i => C₁ * B ^ 3 * Cφ * Ch *
    (r i ^ 2 / m i * (∫ x in ball (0 : Phys) (B * r i),
        (G.ensemble (j i)).shiftedStress c a K (c + x)) +
      K * (r i ^ 2 / m i * ∫ x in ball (0 : Phys) (B * r i),
        (G.ensemble (j i)).chartCount c a (c + x)) +
      centreCharge M c * r i * Real.sqrt (X i) * Real.sqrt (Y i)) with hbnd
  have hbnd0 : Tendsto bnd atTop (𝓝 0) := by
    have h := ((hT1.add (hT2.const_mul K)).add hP).const_mul (C₁ * B ^ 3 * Cφ * Ch)
    rwa [mul_zero, add_zero, add_zero, mul_zero] at h
  -- Eventually B8 applies to the member `j i` at the radius `r i`.
  have hev : ∀ᶠ i in atTop,
      ‖pairForm (G.tangentColumn c r j i) (Δ φ) h‖ ≤ bnd i ∧
        ‖pairForm (G.tangentColumn c r j i) φ (Δ h)‖ ≤ bnd i := by
    have hδ : 0 < min (a / 24 / (4 * B)) (ρ₀ / B) := by positivity
    filter_upwards [hd.index_tendsto.eventually (G.size_tendsto.eventually_ge_atTop L₀),
      hd.radius_tendsto.eventually (gt_mem_nhds hδ)] with i hL hri
    have hr4 : r i < a / 24 / (4 * B) := hri.trans_le (min_le_left _ _)
    have hrρ : r i < ρ₀ / B := hri.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hr4 hrρ
    have hb := h8a (G.size (j i)) (G.size_pos (j i)) hL (G.ensemble (j i)) c hsep K hK8 B hB
      (r i) (hd.radius_pos i) (by linarith) (by linarith) φ h hφ hh hsφ' hsh' Cφ Ch hCφ hCh
    rw [tangentColumn_pairForm, tangentColumn_pairForm]
    exact hb
  exact ⟨squeeze_zero_norm' (hev.mono fun i hi => hi.1) hbnd0,
    squeeze_zero_norm' (hev.mono fun i hi => hi.2) hbnd0⟩

/-- **Slot harmonicity composed with the harmonic-tangent package, from the input B8.** For any
subsequence `σ` and limit form `Λf` of the pair forms of the tangent family along `σ`, the hypothesis `harm` holds: `Λf(Δφ, h) = 0` and `Λf(φ, Δh) = 0` for all tests
(`harm_of_slot_limits` with `slot_harmonic_of_inputs`). -/
theorem slot_harmonic_harm_of_inputs
    (hB8 : ∃ D ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∃ ρ₀ > (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ K ≥ D / a ^ 2, ∀ B > (0 : ℝ), ∀ r > (0 : ℝ),
        4 * (B * r) ≤ a / 24 → B * r ≤ ρ₀ →
      ∀ φ h : Space → ℂ, IsTest φ → IsTest h →
        tsupport φ ⊆ ball 0 B → tsupport h ⊆ ball 0 B →
      ∀ Cφ Ch : ℝ, (∀ x, ‖φ x‖ ≤ Cφ) → (∀ x, ‖h x‖ ≤ Ch) →
        let m := (E.gaussMass c r).toReal
        let n : Phys → ℝ :=
          fun x => E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))
        let bound := C₁ * B ^ 3 * Cφ * Ch *
          (r ^ 2 / m * (∫ x in ball (0 : Phys) (B * r), E.shiftedStress c a K (c + x)) +
            K * (r ^ 2 / m * ∫ x in ball (0 : Phys) (B * r), E.chartCount c a (c + x)) +
            centreCharge M c * r * Real.sqrt ((∫ x in ball (0 : Phys) (B * r), n x) / m) *
              Real.sqrt (r ^ 2 * (∫ x in ball (0 : Phys) (B * r), n x / ‖x‖ ^ 2) / m))
        ‖pairForm (E.scaledColumn c r) (Δ φ) h‖ ≤ bound ∧
          ‖pairForm (E.scaledColumn c r) φ (Δ h)‖ ≤ bound)
    {Λ : Lattice} {M : NeutralMotif Λ} (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a)
    {G : GroundSequence M} (hG : G.Anchored c (a / 96)) {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (hd : G.TangentDiagonal c ℓ r j) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Λf : (Space → ℂ) → (Space → ℂ) → ℂ}
    (lim : ∀ φ h, IsTest φ → IsTest h →
      Tendsto (fun k => pairForm (G.tangentColumn c r j (σ k)) φ h) atTop (𝓝 (Λf φ h))) :
    ∀ φ h, IsTest φ → IsTest h → Λf (Δ φ) h = 0 ∧ Λf φ (Δ h) = 0 :=
  harm_of_slot_limits hσ lim fun φ h hφ hh =>
    slot_harmonic_of_inputs hB8 M hmom hH hT c a ha hsep G hG ℓ r j hd φ h hφ hh

end ThermalCrystals.Ground
