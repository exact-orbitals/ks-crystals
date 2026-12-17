import ThermalCrystals.Ground.LocalNeutralityGauss
import ThermalCrystals.Ground.GroundLocalBudgetCount
import ThermalCrystals.Ground.GroundLocalBudgetField
import ThermalCrystals.Ground.GroundLocalBudgetKinetic
import ThermalCrystals.Ground.GroundLocalBudgetPair
import ThermalCrystals.PhysicalSmearChoice

/-!
# Local neutrality from the restored field (expectation level)

Consequences of the configuration form `cutoffCharge_gauss_ball` of Gauss' law.

* `nuclear_chargeCount_le`, `nuclear_cutoff_sum`: for the clamped nuclei
  of the fixed motif, the cutoff-weighted point charge is `ρ_ion ∫ ψ` up to the Lipschitz constant
  of the cutoff times the volume of its support ball, with `ρ_ion = M.q / Λ.vol`. At scale `D`
  the error is `O(D²)`. The proof applies the Gauss law to the nuclear list alone, whose field
  is uniformly bounded (`ground_nuclear_field_bound`).
* `cutoff_expectation`: the expectation of the configuration form under any finite measure on
  electron configurations, for the charge lists `Y ++ electronCharges x` with a fixed list `Y`.
* `local_neutrality_of_budgets`: local neutrality (C4) at scale `D` for any finite measure on
  the configurations of the neutral supercell with given budgets for the expected full field
  energy on the ball of radius `2D` and the expected count in the ball of radius `2D + a`.

Throughout, a cutoff is a function of the displacement from the centre `c`, and the scaled
cutoff is `v ↦ ψ (D⁻¹ • v)` for a `C¹` profile `ψ` that vanishes outside the closed ball of
radius 2.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

open LocalBudget

variable {Λ : Lattice}

/-! ## The clamped nuclei -/

private theorem electronCharges_sum {n : ℕ} (x : Fin n → Cell × Fin 2) :
    ((electronCharges x).map Prod.fst).sum = -(n : ℝ) := by
  simp [electronCharges, List.map_ofFn, Function.comp_def]

/-- The total charge of the clamped nuclei is the number of electrons. -/
private theorem clampedCharges_sum (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    ((clampedCharges M l hl).map Prod.fst).sum = ((M.q * l ^ 3 : ℕ) : ℝ) := by
  have h := chargeList_neutral M hl (fun _ => ((0 : Cell), (0 : Fin 2)))
  have split : chargeList M hl (fun _ => ((0 : Cell), (0 : Fin 2))) =
      clampedCharges M l hl ++ electronCharges (fun _ => ((0 : Cell), (0 : Fin 2))) := rfl
  rw [split, List.map_append, List.sum_append, electronCharges_sum] at h
  linarith

/-- The nuclear charge per volume of the supercell is `ρ_ion = M.q / Λ.vol`. -/
private theorem clamped_charge_density (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    ((clampedCharges M l hl).map Prod.fst).sum / (Λ.supercell l hl).vol = M.q / Λ.vol := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv := (vol_pos Λ).ne'
  rw [clampedCharges_sum, supercell_volume]
  push_cast
  field_simp

private theorem chargeCount_clampedCharges (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (c : Phys)
    (R : ℝ) :
    letI := M.fintypeSite
    chargeCount (Λ.supercell l hl) c R (clampedCharges M l hl) =
      ∑ s : M.Site, M.charge s * ∑ j : Fin 3 → Fin l,
        (radialCoreBall (Λ.supercell l hl) c R).indicator (fun _ => (1 : ℝ))
          (toCell (toCoord (Λ.supercell l hl) (M.site s)) + ClampedCopies.copyPoint l j) := by
  classical
  let _ := M.fintypeSite
  simp only [chargeCount, clampedCharges, List.map_map, Function.comp_def,
    Finset.sum_map_toList, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_of_pos (M.charge_pos s), ClampedCopies.nuclear_copy_point M l hl j s]

/-- **The number of nuclei in a ball.** The charge-weighted number of clamped nuclei in the
projected ball of radius `R ≥ 1` about any centre is at most `C R³`, with `C` independent of
the supercell size, the centre and `R`. -/
theorem nuclear_chargeCount_le (M : NeutralMotif Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (c : Phys) (R : ℝ), 1 ≤ R →
      chargeCount (Λ.supercell l hl) c R (clampedCharges M l hl) ≤ C * R ^ 3 := by
  classical
  let _ := M.fintypeSite
  obtain ⟨K, hK0, hK⟩ := primitive_window_overlap M (R := 2 * 1) (by norm_num)
  refine ⟨125 * K * M.q, by positivity, fun l hl c R hR => ?_⟩
  let S := Λ.supercell l hl
  let m := ⌈R / 1⌉₊
  let U (g : Fin 3 → Fin (2 * m + 1)) : Set Cell :=
    radialCoreBall S (c + budgetGrid 1 m g) (2 * 1)
  have cover : radialCoreBall S c R ⊆ ⋃ g, U g := radialCoreBall_subset_grid S c R one_pos
  have hpt (θ : Cell) : (radialCoreBall S c R).indicator (fun _ => (1 : ℝ)) θ ≤
      ∑ g, (U g).indicator (fun _ => (1 : ℝ)) θ :=
    (indicator_le_indicator_of_subset cover (fun _ => zero_le_one) θ).trans
      (indicator_iUnion_le_sum U zero_le_one θ)
  have hsite (θ : Cell) : ∑ j : Fin 3 → Fin l,
      (radialCoreBall S c R).indicator (fun _ => (1 : ℝ)) (θ + ClampedCopies.copyPoint l j) ≤
        125 * R ^ 3 * K := by
    calc ∑ j : Fin 3 → Fin l,
          (radialCoreBall S c R).indicator (fun _ => (1 : ℝ)) (θ + ClampedCopies.copyPoint l j)
        ≤ ∑ j : Fin 3 → Fin l, ∑ g,
          (U g).indicator (fun _ => (1 : ℝ)) (θ + ClampedCopies.copyPoint l j) :=
          Finset.sum_le_sum fun j _ => hpt _
      _ = ∑ g, ∑ j : Fin 3 → Fin l,
          (U g).indicator (fun _ => (1 : ℝ)) (θ + ClampedCopies.copyPoint l j) :=
          Finset.sum_comm
      _ ≤ ∑ _g : Fin 3 → Fin (2 * m + 1), K :=
          Finset.sum_le_sum fun g _ => hK l hl (c + budgetGrid 1 m g) θ
      _ = (Fintype.card (Fin 3 → Fin (2 * m + 1)) : ℝ) * K := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 125 * R ^ 3 * K := mul_le_mul_of_nonneg_right (grid_card_le hR) hK0
  rw [chargeCount_clampedCharges]
  calc ∑ s : M.Site, M.charge s * ∑ j : Fin 3 → Fin l,
        (radialCoreBall S c R).indicator (fun _ => (1 : ℝ))
          (toCell (toCoord S (M.site s)) + ClampedCopies.copyPoint l j)
      ≤ ∑ s : M.Site, M.charge s * (125 * R ^ 3 * K) :=
        Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hsite _) (M.charge_pos s).le
    _ = 125 * K * M.q * R ^ 3 := by
        rw [← Finset.sum_mul, ← M.charge_sum]
        ring

/-- The chart field energy of a list with a bounded field is at most the squared bound times
the volume. -/
private theorem fieldEnergy_le_of_bound (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) {B : ℝ}
    (hB : ∀ θ : Cell, ‖neutralField S G η X θ‖ ≤ B) (p : Fin 3 → ℝ) (R : ℝ) :
    WardShell.fieldEnergy (closedBall 0 R) (smearChart S G η X p) ≤
      B ^ 2 * volume.real (closedBall (0 : Phys) R) := by
  calc WardShell.fieldEnergy (closedBall 0 R) (smearChart S G η X p)
      = ∫ v in closedBall (0 : Phys) R, ‖gradient (smearChart S G η X p) v‖ ^ 2 := rfl
    _ ≤ ∫ _v in closedBall (0 : Phys) R, B ^ 2 :=
        integral_mono_of_nonneg (ae_of_all _ fun v => sq_nonneg _)
          (integrableOn_const measure_closedBall_lt_top.ne) (ae_of_all _ fun v => by
            have hgrad : gradient (smearChart S G η X p) v =
                -neutralField S G η X (toCell (p + toCoord S v)) :=
              smeared_chart_gradient S hG η X p v
            change ‖gradient (smearChart S G η X p) v‖ ^ 2 ≤ B ^ 2
            rw [hgrad, norm_neg]
            exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2)
    _ = B ^ 2 * volume.real (closedBall (0 : Phys) R) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

private theorem closedBall_volume {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall (0 : Phys) R) = R ^ 3 * volume.real (ball (0 : Phys) 1) := by
  rw [Measure.addHaar_real_closedBall volume (0 : Phys) hR, finrank_euclideanSpace_fin]

/-- **The nuclear sum against a cutoff.** For every margin `a > 0` there is a constant `C` such
that, for every supercell, every centre and every `C¹` cutoff `ψ` that is `K`-Lipschitz and
vanishes outside the closed ball of radius `R ≥ 1` with `R + a ≤ 2ρ` and `ChartFits S ρ`, the
cutoff-weighted nuclear charge differs from `ρ_ion ∫ ψ` by at most `C K R³`. -/
theorem nuclear_cutoff_sum (M : NeutralMotif Λ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (c : Phys) {ρ R K : ℝ} {ψ : Phys → ℝ}, 1 ≤ R →
      ChartFits (Λ.supercell l hl) ρ → R + a ≤ 2 * ρ → ContDiff ℝ 1 ψ →
      (∀ v, R < ‖v‖ → ψ v = 0) → (∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) →
      |cutoffCharge (Λ.supercell l hl) c ψ (clampedCharges M l hl) -
          M.q / Λ.vol * ∫ v, ψ v| ≤ C * K * R ^ 3 := by
  obtain ⟨η, hη⟩ := small_green_smear ha
  obtain ⟨B, hB0, hB⟩ := ground_nuclear_field_bound M η
  obtain ⟨Cn, hCn0, hCn⟩ := nuclear_chargeCount_le M
  let V : ℝ := volume.real (ball (0 : Phys) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hpi : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
  refine ⟨(4 * Real.pi)⁻¹ * V * B + a * Cn * (1 + a) ^ 3, by positivity,
    fun l hl c ρ R K ψ hR hfit hRa hψ hsupp hK => ?_⟩
  let S := Λ.supercell l hl
  have hK0 := cutoffLipschitz_nonneg hK
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨G, hG, -, -⟩ := periodicGreen_exists S
  have h := cutoffCharge_gauss_ball S hG η hη hfit hRa (clampedCharges M l hl) c hψ hsupp hK
  rw [clamped_charge_density M l hl, closedBall_volume hR0] at h
  have hF := fieldEnergy_le_of_bound S hG η (clampedCharges M l hl) (hB l hl G hG)
    (toCoord S c) R
  rw [closedBall_volume hR0] at hF
  have hsqrt : Real.sqrt (R ^ 3 * V * WardShell.fieldEnergy (closedBall 0 R)
      (smearChart S G η (clampedCharges M l hl) (toCoord S c))) ≤ B * (R ^ 3 * V) := by
    have hRV : 0 ≤ R ^ 3 * V := by positivity
    calc Real.sqrt (R ^ 3 * V * WardShell.fieldEnergy (closedBall 0 R)
          (smearChart S G η (clampedCharges M l hl) (toCoord S c)))
        ≤ Real.sqrt (R ^ 3 * V * (B ^ 2 * (R ^ 3 * V))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hF hRV)
      _ = Real.sqrt ((B * (R ^ 3 * V)) ^ 2) := by
          congr 1
          ring
      _ = B * (R ^ 3 * V) := Real.sqrt_sq (by positivity)
  have hcount : chargeCount S c (R + a) (clampedCharges M l hl) ≤ Cn * ((1 + a) ^ 3 * R ^ 3) := by
    have h1 := hCn l hl c (R + a) (by linarith)
    have h2 : (R + a) ^ 3 ≤ ((1 + a) * R) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) 3
    calc chargeCount S c (R + a) (clampedCharges M l hl) ≤ Cn * (R + a) ^ 3 := h1
      _ ≤ Cn * ((1 + a) * R) ^ 3 := mul_le_mul_of_nonneg_left h2 hCn0
      _ = Cn * ((1 + a) ^ 3 * R ^ 3) := by ring
  calc |cutoffCharge S c ψ (clampedCharges M l hl) - M.q / Λ.vol * ∫ v, ψ v|
      ≤ K * ((4 * Real.pi)⁻¹ * Real.sqrt (R ^ 3 * V * WardShell.fieldEnergy (closedBall 0 R)
            (smearChart S G η (clampedCharges M l hl) (toCoord S c))) +
          a * chargeCount S c (R + a) (clampedCharges M l hl)) := h
    _ ≤ K * ((4 * Real.pi)⁻¹ * (B * (R ^ 3 * V)) + a * (Cn * ((1 + a) ^ 3 * R ^ 3))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsqrt hpi)
          (mul_le_mul_of_nonneg_left hcount ha.le)) hK0
    _ = ((4 * Real.pi)⁻¹ * V * B + a * Cn * (1 + a) ^ 3) * K * R ^ 3 := by ring

/-! ## Scaling a profile -/

/-- A compactly supported `C¹` function is Lipschitz. -/
private theorem profile_lipschitz {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) : ∃ K : ℝ, ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖ := by
  obtain ⟨K, hK⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  refine ⟨K, fun u v => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ψ) (s := univ)
    (fun x _ => (hψ.differentiable (by simp)) x) (fun x _ => hK x) convex_univ (mem_univ v)
    (mem_univ u)
  rwa [Real.norm_eq_abs] at h

private theorem scaled_contDiff {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ) (D : ℝ) :
    ContDiff ℝ 1 fun v : Phys => ψ (D⁻¹ • v) :=
  hψ.comp (contDiff_const_smul D⁻¹)

private theorem scaled_support {ψ : Phys → ℝ} (hsupp : ∀ v, 2 < ‖v‖ → ψ v = 0) {D : ℝ}
    (hD : 0 < D) (v : Phys) (hv : 2 * D < ‖v‖) : ψ (D⁻¹ • v) = 0 := by
  apply hsupp
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD), lt_inv_mul_iff₀ hD]
  linarith

private theorem scaled_lipschitz {ψ : Phys → ℝ} {K : ℝ}
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) {D : ℝ} (hD : 0 < D) (u v : Phys) :
    |ψ (D⁻¹ • u) - ψ (D⁻¹ • v)| ≤ K / D * ‖u - v‖ := by
  have h := hK (D⁻¹ • u) (D⁻¹ • v)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD)] at h
  refine h.trans_eq ?_
  field_simp

private theorem scaled_integral (ψ : Phys → ℝ) {D : ℝ} (hD : 0 < D) :
    ∫ v, ψ (D⁻¹ • v) = D ^ 3 * ∫ v, ψ v := by
  rw [Measure.integral_comp_smul volume ψ D⁻¹, finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hD 3), smul_eq_mul]

/-! ## Expectations -/

/-- A bound `x ≤ κ (Q/t + tP)/2 + d` for every `t > 0` gives `x ≤ κ √(PQ) + d`. -/
private theorem le_sqrt_of_forall_pos {x κ d P Q : ℝ} (hκ : 0 ≤ κ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ t : ℝ, 0 < t → x ≤ κ * ((Q / t + t * P) / 2) + d) :
    x ≤ κ * Real.sqrt (P * Q) + d := by
  rcases hP.eq_or_lt with hP0 | hP0
  · rw [← hP0, zero_mul, Real.sqrt_zero, mul_zero, zero_add]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hκQ : 0 ≤ κ * Q := mul_nonneg hκ hQ
    have ht : 0 < κ * Q / ε + 1 := by positivity
    have h1 := h _ ht
    rw [← hP0, mul_zero, add_zero] at h1
    have h2 : κ * (Q / (κ * Q / ε + 1) / 2) ≤ ε := by
      rw [div_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have e : ε * (κ * Q / ε) = κ * Q := by field_simp
      nlinarith
    linarith
  rcases hQ.eq_or_lt with hQ0 | hQ0
  · rw [← hQ0, mul_zero, Real.sqrt_zero, mul_zero, zero_add]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hκP : 0 ≤ κ * P := mul_nonneg hκ hP
    have hden : 0 < κ * P + 1 := by positivity
    have ht : 0 < ε / (κ * P + 1) := by positivity
    have h1 := h _ ht
    rw [← hQ0, zero_div, zero_add] at h1
    have h2 : κ * (ε / (κ * P + 1) * P / 2) ≤ ε := by
      have e : κ * (ε / (κ * P + 1) * P / 2) = ε * (κ * P) / ((κ * P + 1) * 2) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε.le hκP]
    linarith
  · have hPQ : 0 < P * Q := mul_pos hP0 hQ0
    have hs0 : 0 < Real.sqrt (P * Q) := Real.sqrt_pos.mpr hPQ
    have hss : Real.sqrt (P * Q) * Real.sqrt (P * Q) = P * Q := Real.mul_self_sqrt hPQ.le
    have h1 := h (Real.sqrt (P * Q) / P) (div_pos hs0 hP0)
    have e1 : Q / (Real.sqrt (P * Q) / P) = Real.sqrt (P * Q) := by
      rw [div_div_eq_mul_div, div_eq_iff hs0.ne']
      linarith
    have e2 : Real.sqrt (P * Q) / P * P = Real.sqrt (P * Q) := div_mul_cancel₀ _ hP0.ne'
    rw [e1, e2, add_self_div_two] at h1
    exact h1

/-- The integral of a nonnegative measurable function that is pointwise below a combination of
two nonnegative functions with budgets in the form of lower integrals. Only the second of the
two functions has to be measurable. -/
private theorem integral_le_of_two_budgets {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {h f g : α → ℝ} (hh : AEStronglyMeasurable h μ) (hh0 : ∀ x, 0 ≤ h x)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hg : Measurable g) {κ β γ F N : ℝ}
    (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hF0 : 0 ≤ F) (hN0 : 0 ≤ N)
    (hle : ∀ x, h x ≤ κ * f x + β * g x + γ)
    (hF : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal F)
    (hN : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal N) :
    ∫ x, h x ∂μ ≤ κ * F + β * N + γ * μ.real univ := by
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh0) hh]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ x, ENNReal.ofReal (h x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal κ * ENNReal.ofReal (f x) +
          (ENNReal.ofReal β * ENNReal.ofReal (g x) + ENNReal.ofReal γ)) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_mul hβ,
          ← ENNReal.ofReal_add (mul_nonneg hβ (hg0 x)) hγ,
          ← ENNReal.ofReal_add (mul_nonneg hκ (hf0 x))
            (add_nonneg (mul_nonneg hβ (hg0 x)) hγ)]
        exact ENNReal.ofReal_le_ofReal ((hle x).trans_eq (by ring))
    _ = ENNReal.ofReal κ * ∫⁻ x, ENNReal.ofReal (f x) ∂μ +
          (ENNReal.ofReal β * ∫⁻ x, ENNReal.ofReal (g x) ∂μ + ENNReal.ofReal γ * μ univ) := by
        have hm1 : Measurable fun x => ENNReal.ofReal β * ENNReal.ofReal (g x) :=
          hg.ennreal_ofReal.const_mul _
        have hm2 : Measurable fun x =>
            ENNReal.ofReal β * ENNReal.ofReal (g x) + ENNReal.ofReal γ :=
          hm1.add measurable_const
        rw [lintegral_add_right _ hm2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hm1, lintegral_const_mul _ hg.ennreal_ofReal, lintegral_const]
    _ ≤ ENNReal.ofReal κ * ENNReal.ofReal F +
          (ENNReal.ofReal β * ENNReal.ofReal N +
            ENNReal.ofReal γ * ENNReal.ofReal (μ.real univ)) := by
        rw [ofReal_measureReal]
        gcongr
    _ = ENNReal.ofReal (κ * F + β * N + γ * μ.real univ) := by
        rw [← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_mul hγ,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Expectation of the configuration form.** Let `μ` be a finite measure on configurations of
`n` electrons and `Y` a fixed signed charge list (the nuclei, a fixed tag). If the expected chart
field energy of the lists `Y ++ electronCharges x` on the support ball of the cutoff is at most
`F`, and the expected number of electrons in the projected ball of radius `R + a` is at most
`N`, then the expected sum of the cutoff over the electrons differs from the mass of `μ` times
`cutoffCharge Y - (Q_Y - n)/|Ω| ∫ ψ` by at most
`K ((4π)⁻¹ (|B_R| μ(univ) F)^{1/2} + a (μ(univ) chargeCount Y + N))`.
The field energy need not be measurable in the configuration. -/
theorem cutoff_expectation (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) {ρ R K : ℝ}
    (hfit : ChartFits S ρ) (hR : R + a ≤ 2 * ρ) (c : Phys) {ψ : Phys → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : ∀ v, R < ‖v‖ → ψ v = 0)
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) (Y : List (ℝ × Cell)) {n : ℕ}
    (μ : Measure (Fin n → Cell × Fin 2)) [IsFiniteMeasure μ] {F N : ℝ} (hF0 : 0 ≤ F)
    (hN0 : 0 ≤ N)
    (hF : ∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 R)
        (smearChart S G η (Y ++ electronCharges x) (toCoord S c))) ∂μ ≤ ENNReal.ofReal F)
    (hN : ∫⁻ x, ENNReal.ofReal (taggedCount (radialCoreBall S c (R + a)) x) ∂μ ≤
        ENNReal.ofReal N) :
    |∫ x, ∑ i, ψ (chartPoint S c (x i).1 - c) ∂μ -
        μ.real univ * (cutoffCharge S c ψ Y -
          ((Y.map Prod.fst).sum - n) / S.vol * ∫ v, ψ v)| ≤
      K * ((4 * Real.pi)⁻¹ * Real.sqrt (volume.real (closedBall (0 : Phys) R) *
          μ.real univ * F) + a * (μ.real univ * chargeCount S c (R + a) Y + N)) := by
  have hK0 := cutoffLipschitz_nonneg hK
  have ha := hη.radius_pos
  have hpi : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
  let m : ℝ := μ.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  let V : ℝ := volume.real (closedBall (0 : Phys) R)
  have hV : 0 ≤ V := measureReal_nonneg
  let A : ℝ := cutoffCharge S c ψ Y - ((Y.map Prod.fst).sum - n) / S.vol * ∫ v, ψ v
  let nY : ℝ := chargeCount S c (R + a) Y
  have hnY : 0 ≤ nY := chargeCount_nonneg S c (R + a) Y
  let g : (Fin n → Cell × Fin 2) → ℝ := fun x => ∑ i, ψ (chartPoint S c (x i).1 - c)
  let Fx : (Fin n → Cell × Fin 2) → ℝ := fun x =>
    WardShell.fieldEnergy (closedBall 0 R) (smearChart S G η (Y ++ electronCharges x) (toCoord S c))
  let Nx : (Fin n → Cell × Fin 2) → ℝ := fun x => taggedCount (radialCoreBall S c (R + a)) x
  have hFx0 (x : Fin n → Cell × Fin 2) : 0 ≤ Fx x := integral_nonneg fun _ => sq_nonneg _
  have hNx0 (x : Fin n → Cell × Fin 2) : 0 ≤ Nx x := taggedCount_nonneg _ x
  have hNm : Measurable Nx := measurable_taggedCount (measurableSet_radialCoreBall S c (R + a))
  -- the configuration form at each configuration
  have hpoint (x : Fin n → Cell × Fin 2) :
      |g x - A| ≤ K * ((4 * Real.pi)⁻¹ * Real.sqrt (V * Fx x) + a * (nY + Nx x)) := by
    have h := cutoffCharge_gauss_ball S hG η hη hfit hR (Y ++ electronCharges x) c hψ hsupp hK
    rw [cutoffCharge_append, cutoffCharge_electronCharges, chargeCount_append,
      chargeCount_electronCharges, List.map_append, List.sum_append, electronCharges_sum] at h
    have e : g x - A = -(cutoffCharge S c ψ Y + -∑ i, ψ (chartPoint S c (x i).1 - c) -
        ((Y.map Prod.fst).sum + -(n : ℝ)) / S.vol * ∫ v, ψ v) := by
      simp only [g, A]
      ring
    rw [e, abs_neg]
    exact h
  -- the observable is bounded and measurable
  have hgm : Measurable g := Finset.measurable_sum _ fun i _ =>
    hψ.continuous.measurable.comp
      (((measurable_chartPoint S c).comp (measurable_fst.comp (measurable_pi_apply i))).sub_const c)
  obtain ⟨Bψ, hBψ⟩ := (cutoffSupport_compact hsupp).exists_bound_of_continuous hψ.continuous
  have hgi : Integrable g μ := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (n * Bψ) (ae_of_all _ fun x => ?_)
    calc ‖g x‖ ≤ ∑ i : Fin n, ‖ψ (chartPoint S c (x i).1 - c)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, Bψ := Finset.sum_le_sum fun i _ => hBψ _
      _ = n * Bψ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hstep : |∫ x, g x ∂μ - m * A| ≤ ∫ x, |g x - A| ∂μ := by
    have e : ∫ x, g x ∂μ - m * A = ∫ x, (g x - A) ∂μ := by
      rw [integral_sub hgi (integrable_const A), integral_const, smul_eq_mul]
    rw [e]
    exact abs_integral_le_integral_abs
  have hmeas : AEStronglyMeasurable (fun x => |g x - A|) μ :=
    (hgm.sub_const A).abs.aestronglyMeasurable
  have amgm (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : 0 ≤ y) :
      Real.sqrt (V * y) ≤ (t * V + y / t) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : ((t * V + y / t) / 2) ^ 2 - V * y = ((t * V - y / t) / 2) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg ((t * V - y / t) / 2)]
  have key (t : ℝ) (ht : 0 < t) : ∫ x, |g x - A| ∂μ ≤
      K * (4 * Real.pi)⁻¹ * ((F / t + t * (V * m)) / 2) + K * a * (m * nY + N) := by
    have hle (x : Fin n → Cell × Fin 2) : |g x - A| ≤
        K * (4 * Real.pi)⁻¹ / (2 * t) * Fx x + K * a * Nx x +
          (K * (4 * Real.pi)⁻¹ * (t * V) / 2 + K * a * nY) := by
      have h3 : K * ((4 * Real.pi)⁻¹ * Real.sqrt (V * Fx x) + a * (nY + Nx x)) ≤
          K * ((4 * Real.pi)⁻¹ * ((t * V + Fx x / t) / 2) + a * (nY + Nx x)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (amgm t ht (Fx x) (hFx0 x)) hpi) le_rfl) hK0
      refine ((hpoint x).trans h3).trans_eq ?_
      field_simp
      ring
    have h := integral_le_of_two_budgets μ hmeas (fun x => abs_nonneg _) hFx0 hNx0 hNm
      (κ := K * (4 * Real.pi)⁻¹ / (2 * t)) (β := K * a)
      (γ := K * (4 * Real.pi)⁻¹ * (t * V) / 2 + K * a * nY)
      (by positivity) (by positivity) (by positivity) hF0 hN0 hle hF hN
    refine h.trans_eq ?_
    change K * (4 * Real.pi)⁻¹ / (2 * t) * F + K * a * N +
      (K * (4 * Real.pi)⁻¹ * (t * V) / 2 + K * a * nY) * m = _
    field_simp
    ring
  have hopt := le_sqrt_of_forall_pos (x := ∫ x, |g x - A| ∂μ) (κ := K * (4 * Real.pi)⁻¹)
    (d := K * a * (m * nY + N)) (P := V * m) (Q := F) (by positivity) (by positivity) hF0 key
  calc |∫ x, g x ∂μ - m * A| ≤ ∫ x, |g x - A| ∂μ := hstep
    _ ≤ K * (4 * Real.pi)⁻¹ * Real.sqrt (V * m * F) + K * a * (m * nY + N) := hopt
    _ = K * ((4 * Real.pi)⁻¹ * Real.sqrt (V * m * F) + a * (m * nY + N)) := by ring

/-- The chart field energy of a charge list on closed balls about a fixed centre is monotone in
the radius. -/
theorem smearChart_fieldEnergy_mono (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (p : Fin 3 → ℝ) (c : Phys) {r R : ℝ}
    (hrR : r ≤ R) :
    WardShell.fieldEnergy (closedBall c r) (smearChart S G η X p) ≤
      WardShell.fieldEnergy (closedBall c R) (smearChart S G η X p) := by
  have hg : Continuous (gradient (smearChart S G η X p)) :=
    CoulombSystems.LocalH1.continuous_gradient (smearChart_contDiff S hG η X p)
  exact setIntegral_mono_set
    ((hg.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c R))
    (ae_of_all _ fun v => sq_nonneg _)
    (ae_of_all _ fun _ hv => closedBall_subset_closedBall hrR hv)

/-- **Local neutrality (C4) from field and count budgets.** Fix the motif, the smear (of radius
`a`) and a `C¹` profile `ψ` that vanishes outside the closed ball of radius 2. There is a
constant `C` such that, for every supercell, every periodic Green function `G`, every finite
measure `μ` on the configurations of the neutral supercell, every centre `c` and every scale
`D ≥ 1` with `ChartFits (D + a/2)`: if the expected full field energy on the ball of radius `2D`
is at most `F` and the expected number of electrons in the projected ball of radius `2D + a`
is at most `N`, then the expected sum of the scaled profile over the electrons differs from
`μ(univ) ρ_ion D³ ∫ ψ` by at most `C ((μ(univ) F D)^{1/2} + N/D + μ(univ) D²)`. With budgets
`F, N ≤ const · D³` the error is `O(D²)`. -/
theorem local_neutrality_of_budgets (M : NeutralMotif Λ) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : ∀ v, 2 < ‖v‖ → ψ v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (μ : Measure (Fin (M.q * l ^ 3) → Cell × Fin 2)) [IsFiniteMeasure μ] (c : Phys)
        (D : ℝ) {F N : ℝ}, 1 ≤ D → ChartFits (Λ.supercell l hl) (D + a / 2) → 0 ≤ F → 0 ≤ N →
      (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 (2 * D))
          (smearChart (Λ.supercell l hl) G η (chargeList M hl x)
            (toCoord (Λ.supercell l hl) c))) ∂μ ≤ ENNReal.ofReal F) →
      (∫⁻ x, ENNReal.ofReal (taggedCount
          (radialCoreBall (Λ.supercell l hl) c (2 * D + a)) x) ∂μ ≤ ENNReal.ofReal N) →
      |∫ x, ∑ i, ψ (D⁻¹ • (chartPoint (Λ.supercell l hl) c (x i).1 - c)) ∂μ -
          μ.real univ * (M.q / Λ.vol * (D ^ 3 * ∫ v, ψ v))| ≤
        C * (Real.sqrt (μ.real univ * F * D) + N / D + μ.real univ * D ^ 2) := by
  obtain ⟨K₀, hK₀⟩ := profile_lipschitz hψ (cutoffSupport_compact hsupp)
  have hK₀0 := cutoffLipschitz_nonneg hK₀
  have ha := hη.radius_pos
  obtain ⟨C₄, hC₄0, hC₄⟩ := nuclear_cutoff_sum M ha
  obtain ⟨Cn, hCn0, hCn⟩ := nuclear_chargeCount_le M
  let V : ℝ := volume.real (ball (0 : Phys) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hpi : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
  let c₁ : ℝ := K₀ * (4 * Real.pi)⁻¹ * Real.sqrt (8 * V)
  let c₂ : ℝ := K₀ * a * Cn * (2 + a) ^ 3
  let c₃ : ℝ := K₀ * a
  let c₄ : ℝ := 8 * C₄ * K₀
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hc₃ : 0 ≤ c₃ := by positivity
  have hc₄ : 0 ≤ c₄ := by positivity
  refine ⟨c₁ + c₂ + c₃ + c₄, by positivity, fun l hl G hG μ _ c D F N hD hfit hF0 hN0 hF hN => ?_⟩
  let S := Λ.supercell l hl
  have hD0 : 0 < D := by linarith
  let m : ℝ := μ.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  have hRa : 2 * D + a ≤ 2 * (D + a / 2) := by linarith
  have hψD := scaled_contDiff hψ D
  have hsuppD := scaled_support hsupp hD0
  have hKD := scaled_lipschitz hK₀ hD0
  have h5 := cutoff_expectation S hG η hη hfit hRa c hψD hsuppD hKD (clampedCharges M l hl) μ
    hF0 hN0 hF hN
  rw [clampedCharges_sum, sub_self, zero_div, zero_mul, sub_zero,
    closedBall_volume (by linarith : (0 : ℝ) ≤ 2 * D)] at h5
  have h4 := hC₄ l hl c (ρ := D + a / 2) (R := 2 * D) (K := K₀ / D) (by linarith) hfit hRa
    hψD hsuppD hKD
  rw [scaled_integral ψ hD0] at h4
  have hcount : chargeCount S c (2 * D + a) (clampedCharges M l hl) ≤
      Cn * ((2 + a) ^ 3 * D ^ 3) := by
    have h1 := hCn l hl c (2 * D + a) (by linarith)
    have h2 : (2 * D + a) ^ 3 ≤ ((2 + a) * D) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) 3
    calc chargeCount S c (2 * D + a) (clampedCharges M l hl) ≤ Cn * (2 * D + a) ^ 3 := h1
      _ ≤ Cn * ((2 + a) * D) ^ 3 := mul_le_mul_of_nonneg_left h2 hCn0
      _ = Cn * ((2 + a) ^ 3 * D ^ 3) := by ring
  have hsqrt : Real.sqrt ((2 * D) ^ 3 * V * m * F) =
      Real.sqrt (8 * V) * Real.sqrt (m * F * D) * D := by
    rw [show (2 * D) ^ 3 * V * m * F = 8 * V * (m * F * D) * D ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hD0.le]
  set E : ℝ := ∫ x, ∑ i, ψ (D⁻¹ • (chartPoint S c (x i).1 - c)) ∂μ with hE
  set cut : ℝ := cutoffCharge S c (fun v => ψ (D⁻¹ • v)) (clampedCharges M l hl) with hcut
  set s : ℝ := Real.sqrt (m * F * D) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hND : 0 ≤ N / D := div_nonneg hN0 hD0.le
  have hmD : 0 ≤ m * D ^ 2 := by positivity
  rw [hsqrt] at h5
  have e : E - m * (M.q / Λ.vol * (D ^ 3 * ∫ v, ψ v)) =
      (E - m * cut) + m * (cut - M.q / Λ.vol * (D ^ 3 * ∫ v, ψ v)) := by ring
  have h5' : |E - m * cut| ≤ c₁ * s + c₂ * (m * D ^ 2) + c₃ * (N / D) := by
    refine h5.trans ?_
    have hb : K₀ / D * ((4 * Real.pi)⁻¹ * (Real.sqrt (8 * V) * s * D) +
        a * (m * chargeCount S c (2 * D + a) (clampedCharges M l hl) + N)) ≤
        K₀ / D * ((4 * Real.pi)⁻¹ * (Real.sqrt (8 * V) * s * D) +
          a * (m * (Cn * ((2 + a) ^ 3 * D ^ 3)) + N)) := by
      gcongr
    refine hb.trans_eq ?_
    simp only [c₁, c₂, c₃]
    field_simp
    ring
  have h4' : |m * (cut - M.q / Λ.vol * (D ^ 3 * ∫ v, ψ v))| ≤ c₄ * (m * D ^ 2) := by
    rw [abs_mul, abs_of_nonneg hm]
    refine (mul_le_mul_of_nonneg_left h4 hm).trans_eq ?_
    simp only [c₄]
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have p1 := mul_nonneg hc₁ hND
  have p2 := mul_nonneg hc₁ hmD
  have p3 := mul_nonneg hc₂ hs0
  have p4 := mul_nonneg hc₂ hND
  have p5 := mul_nonneg hc₃ hs0
  have p6 := mul_nonneg hc₃ hmD
  have p7 := mul_nonneg hc₄ hs0
  have p8 := mul_nonneg hc₄ hND
  nlinarith

/-- **Local neutrality (C4) from budgets on one ball.** The same as
`local_neutrality_of_budgets` with the field budget on the ball of radius `2D + a`, the radius
of the count budget. -/
theorem local_neutrality_of_margin_budgets (M : NeutralMotif Λ) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : ∀ v, 2 < ‖v‖ → ψ v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (μ : Measure (Fin (M.q * l ^ 3) → Cell × Fin 2)) [IsFiniteMeasure μ] (c : Phys)
        (D : ℝ) {F N : ℝ}, 1 ≤ D → ChartFits (Λ.supercell l hl) (D + a / 2) → 0 ≤ F → 0 ≤ N →
      (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 (2 * D + a))
          (smearChart (Λ.supercell l hl) G η (chargeList M hl x)
            (toCoord (Λ.supercell l hl) c))) ∂μ ≤ ENNReal.ofReal F) →
      (∫⁻ x, ENNReal.ofReal (taggedCount
          (radialCoreBall (Λ.supercell l hl) c (2 * D + a)) x) ∂μ ≤ ENNReal.ofReal N) →
      |∫ x, ∑ i, ψ (D⁻¹ • (chartPoint (Λ.supercell l hl) c (x i).1 - c)) ∂μ -
          μ.real univ * (M.q / Λ.vol * (D ^ 3 * ∫ v, ψ v))| ≤
        C * (Real.sqrt (μ.real univ * F * D) + N / D + μ.real univ * D ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := local_neutrality_of_budgets M η hη hψ hsupp
  have ha := hη.radius_pos
  refine ⟨C, hC0, fun l hl G hG μ _ c D F N hD hfit hF0 hN0 hF hN => ?_⟩
  exact hC l hl hG μ c D hD hfit hF0 hN0
    ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (smearChart_fieldEnergy_mono _ hG η _ _ 0 (by linarith))).trans hF) hN

end Transport

end ThermalCrystals.Ground
