import ThermalCrystals.Ground.DyadicAssembly
import ThermalCrystals.Ground.DyadicAssemblyLogNorm
import ThermalCrystals.Ground.LogShellCutoff

/-! # Shell rates: a Cartesian jet of a radial function is the jet of its Euler tower -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology ENNReal

namespace ThermalCrystals.Ground.ShellRates
open DyadicAssembly

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The open annulus `a < ‖x‖ < b`. -/
def annulus (n : ℕ) (a b : ℝ) : Set (Space n) := {x | a < ‖x‖ ∧ ‖x‖ < b}

theorem isOpen_annulus (a b : ℝ) : IsOpen (annulus n a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- A smooth log-radius plateau: equal to one near `[log a, log b]`, supported in a compact
subset of `(log a - 2δ, log R)` where `δ = (log R - log b)/2`. -/
private theorem exists_log_plateau {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hbR : b < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo (Real.log a - (Real.log R - Real.log b)) (Real.log R) ∧
      ∀ s, Real.log a ≤ s → s ≤ Real.log b → χ =ᶠ[𝓝 s] fun _ => (1:ℝ) := by
  have hb : 0 < b := ha.trans hab
  have l1 : Real.log a < Real.log b := Real.log_lt_log ha hab
  have l2 : Real.log b < Real.log R := Real.log_lt_log hb hbR
  set δ := (Real.log R - Real.log b) / 2 with hδ
  have hδp : 0 < δ := by rw [hδ]; linarith
  set c := (Real.log a + Real.log b) / 2
  set h := (Real.log b - Real.log a) / 2
  let β : ContDiffBump c := ⟨h + δ/2, h + δ, by positivity, by linarith⟩
  refine ⟨β, β.contDiff, β.hasCompactSupport, ?_, ?_⟩
  · rw [β.tsupport_eq, Real.closedBall_eq_Icc]
    intro s hs
    simp only [mem_Icc] at hs
    have hr : β.rOut = h + δ := rfl
    rw [hr] at hs
    simp only [c, h] at hs
    constructor <;> linarith [hs.1, hs.2]
  · intro s h1 h2
    have hs : s ∈ ball c (h + δ/2) := by
      rw [Real.ball_eq_Ioo]; constructor <;> simp only [c, h] <;> linarith
    filter_upwards [isOpen_ball.mem_nhds hs] with t ht
    exact β.one_of_mem_closedBall (ball_subset_closedBall ht)

omit [CompleteSpace H] in
theorem jet_congr_at {F G : ℕ → ℝ → H} {x : Space n} (h : ∀ m, F m (Real.log ‖x‖) = G m (Real.log ‖x‖))
    (w : List (Fin n)) : jet F n w x = jet G n w x := by
  unfold jet termSum
  induction terms n w with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, Term.val, h]

/-- The Cartesian jet of a locally square integrable weak Euler tower has the expected weak
partials on every annulus inside the ball, and is square integrable there. -/
theorem annulus_jet_partial {p : ℕ} {R : ℝ} (hn : 0 < n) (hR : 0 < R) {u : ℕ → ℝ → H}
    (hloc : ∀ j ≤ p, ∀ a, 0 < a → MemLp (u j) 2 (volume.restrict (Ioo (Real.log a) (Real.log R))))
    (hweak : ∀ j < p, HasLogShellDerivativeOn (Iio (Real.log R)) (u j) (u (j+1)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbR : b < R) :
    (∀ w : List (Fin n), w.length ≤ p →
      MemLp (jet u n w) 2 (volume.restrict (annulus n a b))) ∧
    ∀ w : List (Fin n), w.length < p → ∀ i : Fin n, ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ annulus n a b →
      (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • jet u n w x) =
        -∫ x, φ x • jet u n (i::w) x := by
  obtain ⟨χ, hχd, hχc, hχs, hχ1⟩ := exists_log_plateau ha hab hbR
  set L := Real.log a - (Real.log R - Real.log b) with hL
  set I := Ioo L (Real.log R) with hI
  have measI : MeasurableSet I := measurableSet_Ioo
  have hLexp : Real.log (Real.exp L) = L := Real.log_exp L
  let F : ℕ → ℝ → H := fun j => I.indicator (u j)
  have hF : ∀ j ≤ p, MemLp (F j) 2 volume := fun j hj =>
    (memLp_indicator_iff_restrict measI.nullMeasurableSet).mpr
      (by simpa only [hLexp] using hloc j hj (Real.exp L) (Real.exp_pos L))
  have hD : ∀ j < p, HasLogShellDerivativeOn I (F j) (F (j+1)) := fun j hj =>
    ((hweak j hj).mono (Ioo_subset_Iio_self)).indicator
  let v := logCutoffTower χ F
  have vzero : ∀ m s, s ∉ tsupport χ → v m s = 0 := by
    intro m s hs
    have h0 : χ =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hs] with t ht
      exact image_eq_zero_of_notMem_tsupport ht
    simp only [v, logCutoffTower_plateau m F h0, zero_smul]
  have vmem : ∀ j ≤ p, MemLp (v j) 2 volume := fun j hj =>
    logCutoffTower_memLp j hχd hχc (fun m hm => hF m (by omega))
  have tower : EulerTower n p R (p:ℝ) v := by
    constructor
    · intro j hj
      have hm := vmem j hj
      let M := ∫⁻ s, ‖v j s‖ₑ^2
      have hM : M ≠ ⊤ := by
        have := (memLp_two_iff_lintegral hm.aestronglyMeasurable).mp hm
        exact this.ne
      have hLe : 0 < Real.exp L := Real.exp_pos L
      apply shellBound_of_unweighted_log_rate hn hR (fun m => hm.aestronglyMeasurable.restrict)
        (C := M.toReal / (Real.exp L)^(2*(p:ℝ))) (by positivity)
      intro m
      set t := dyadicShellRadius R m
      have ht : 0 < t := dyadicShellRadius_pos hR m
      by_cases hsmall : Real.log t ≤ L
      · have hz : (∫⁻ s in dyadicLogInterval R m, ‖v j s‖ₑ^2) = 0 := by
          have hz0 : ∀ s ∈ dyadicLogInterval R m, ‖v j s‖ₑ^2 = 0 := by
            intro s hs
            have hsL : s ≤ L := hs.2.trans hsmall
            have hns : s ∉ tsupport χ := fun h => by
              have := (hχs h).1; linarith
            simp [vzero j s hns]
          calc (∫⁻ s in dyadicLogInterval R m, ‖v j s‖ₑ^2) = ∫⁻ s in dyadicLogInterval R m, 0 :=
                lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs => hz0 s hs)
            _ = 0 := lintegral_zero
        rw [hz]; exact zero_le
      · push Not at hsmall
        have htL : Real.exp L ≤ t := by
          rw [← Real.exp_log ht]; exact Real.exp_le_exp.mpr hsmall.le
        calc (∫⁻ s in dyadicLogInterval R m, ‖v j s‖ₑ^2) ≤ M := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM).symm
          _ ≤ ENNReal.ofReal (M.toReal / (Real.exp L)^(2*(p:ℝ)) * t^(2*(p:ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hLe.le htL (by positivity)) ENNReal.toReal_nonneg
    · intro j hj
      exact (logCutoffTower_weak j hχd hχc hχs (fun m hm => hF m (by omega))
        (fun m hm => hD m (by omega))).mono (subset_univ _)
  -- the localized profiles agree with the original ones on the annulus
  have agree : ∀ x ∈ annulus n a b, ∀ m, v m (Real.log ‖x‖) = u m (Real.log ‖x‖) := by
    intro x hx m
    have hpos : 0 < ‖x‖ := ha.trans hx.1
    have h1 : Real.log a ≤ Real.log ‖x‖ := (Real.log_lt_log ha hx.1).le
    have h2 : Real.log ‖x‖ ≤ Real.log b := (Real.log_lt_log hpos hx.2).le
    have hb : 0 < b := ha.trans hab
    have hmem : Real.log ‖x‖ ∈ I := by
      constructor
      · have : Real.log b < Real.log R := Real.log_lt_log hb hbR
        linarith
      · exact h2.trans_lt (Real.log_lt_log hb hbR)
    simp only [v, logCutoffTower_plateau m F (hχ1 _ h1 h2), one_smul, F, indicator_of_mem hmem]
  have jet_agree : ∀ x ∈ annulus n a b, ∀ w, jet v n w x = jet u n w x :=
    fun x hx w => jet_congr_at (agree x hx) w
  have annulus_ball : annulus n a b ⊆ ball (0 : Space n) R := fun x hx =>
    mem_ball_zero_iff.mpr (hx.2.trans hbR)
  have zero_not : (0 : Space n) ∉ annulus n a b := fun h => by
    have := h.1; simp at this; linarith
  constructor
  · intro w hw
    have he : 0 < (n:ℝ) - 2*w.length + 2*(p:ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hw; have := Nat.cast_pos (α := ℝ).mpr hn; linarith
    have hball := (jet_rate v tower hR w hw).memLp hn hR (by linarith)
    have hsub : annulus n a b ⊆ closedBall (0 : Space n) R :=
      annulus_ball.trans ball_subset_closedBall
    refine (hball.mono_measure (Measure.restrict_mono hsub le_rfl)).ae_eq ?_
    filter_upwards [ae_restrict_mem (isOpen_annulus a b).measurableSet] with x hx
    exact jet_agree x hx w
  · intro w hw i φ hφd hφc hφs
    have he : 0 < (n:ℝ) - 2*p + 2*(p:ℝ) := by
      have := Nat.cast_pos (α := ℝ).mpr hn; linarith
    have hp := jet_partial v tower hn hR he w hw i φ hφd hφc (hφs.trans annulus_ball)
      (fun h => zero_not (hφs h))
    have e1 : (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) • jet v n w x) =
        fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) • jet u n w x := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · rw [jet_agree x (hφs hx) w]
      · have : fderiv ℝ φ x = 0 := Function.notMem_support.mp fun h => hx (support_fderiv_subset ℝ h)
        simp [this]
    have e2 : (fun x => φ x • jet v n (i::w) x) = fun x => φ x • jet u n (i::w) x := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · rw [jet_agree x (hφs hx) (i::w)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [← e1, ← e2]
    exact hp

/-- A Cartesian jet on the ball whose base is a radial profile with a locally square integrable
weak Euler tower equals the Cartesian jet of that tower almost everywhere, at every order. -/
theorem jet_identify {p : ℕ} {R : ℝ} (hn : 0 < n) (hR : 0 < R) {u : ℕ → ℝ → H}
    (hloc : ∀ j ≤ p, ∀ a, 0 < a → MemLp (u j) 2 (volume.restrict (Ioo (Real.log a) (Real.log R))))
    (hweak : ∀ j < p, HasLogShellDerivativeOn (Iio (Real.log R)) (u j) (u (j+1)))
    {J : List (Fin n) → Space n → H} (hJ : IsHilbertSobolevJetOn (ball (0 : Space n) R) p J)
    (h0 : ∀ᵐ x ∂(volume.restrict (ball (0 : Space n) R)), J [] x = u 0 (Real.log ‖x‖)) :
    ∀ w : List (Fin n), w.length ≤ p →
      ∀ᵐ x ∂(volume.restrict (ball (0 : Space n) R)), J w x = jet u n w x := by
  intro w
  induction w with
  | nil =>
    intro _
    filter_upwards [h0] with x hx
    rw [hx, jet_nil]
  | cons i w ih =>
    intro hw
    have hw' : w.length < p := by simp at hw; omega
    have ih' := ih hw'.le
    -- the annuli exhausting the punctured ball
    let a : ℕ → ℝ := fun m => R / ((m:ℝ)+3)
    let b : ℕ → ℝ := fun m => R - R / ((m:ℝ)+3)
    have ha : ∀ m, 0 < a m := fun m => by positivity
    have hab : ∀ m, a m < b m := fun m => by
      have h3 : (0:ℝ) < (m:ℝ)+3 := by positivity
      have : R / ((m:ℝ)+3) < R/2 := div_lt_div_of_pos_left hR (by norm_num) (by linarith [m.cast_nonneg (α := ℝ)])
      show R / ((m:ℝ)+3) < R - R / ((m:ℝ)+3)
      linarith
    have hbR : ∀ m, b m < R := fun m => by
      show R - R / ((m:ℝ)+3) < R
      have : 0 < R / ((m:ℝ)+3) := by positivity
      linarith
    have annulus_ball : ∀ m, annulus n (a m) (b m) ⊆ ball (0 : Space n) R := fun m x hx =>
      mem_ball_zero_iff.mpr (hx.2.trans (hbR m))
    have each : ∀ m, ∀ᵐ x ∂(volume : Measure (Space n)), x ∈ annulus n (a m) (b m) →
        J (i::w) x - jet u n (i::w) x = 0 := by
      intro m
      obtain ⟨hmem, hpart⟩ := annulus_jet_partial hn hR hloc hweak (ha m) (hab m) (hbR m)
      set A := annulus n (a m) (b m)
      have measA : MeasurableSet A := (isOpen_annulus _ _).measurableSet
      have hJA : MemLp (J (i::w)) 2 (volume.restrict A) :=
        (hJ.memLp (i::w) hw).mono_measure (Measure.restrict_mono (annulus_ball m) le_rfl)
      have hjA : MemLp (jet u n (i::w)) 2 (volume.restrict A) := hmem (i::w) hw
      have : IsFiniteMeasure (volume.restrict A) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono (annulus_ball m)).trans_lt measure_ball_lt_top⟩
      apply (isOpen_annulus (a m) (b m)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      · exact (show IntegrableOn (fun x => J (i::w) x - jet u n (i::w) x) A volume from
          (hJA.sub hjA).integrable one_le_two).locallyIntegrableOn
      · intro g hg hc hs
        have iJ := integrable_test_smul measA hJA hg.continuous hc hs
        have ij := integrable_test_smul measA hjA hg.continuous hc hs
        have hsb : tsupport g ⊆ ball (0 : Space n) R := hs.trans (annulus_ball m)
        have weak := hJ.weak w hw' g hg hc hsb (EuclideanSpace.single i 1)
        have hsum : ∀ x, (∑ l, (EuclideanSpace.single i (1:ℝ) : Space n) l • J (l::w) x) = J (i::w) x := by
          intro x
          rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl])
            (by simp)]
          simp
        simp only [hsum] at weak
        have congr : (∫ x, fderiv ℝ g x (EuclideanSpace.single i 1) • J w x) =
            ∫ x, fderiv ℝ g x (EuclideanSpace.single i 1) • jet u n w x := by
          apply integral_congr_ae
          filter_upwards [(ae_restrict_iff' measurableSet_ball).mp ih'] with x hx
          by_cases hb : x ∈ ball (0 : Space n) R
          · rw [hx hb]
          · have hnt : x ∉ tsupport g := fun h => hb (hsb h)
            have : fderiv ℝ g x = 0 :=
              Function.notMem_support.mp fun h => hnt (support_fderiv_subset ℝ h)
            simp [this]
        have part := hpart w hw' i g hg hc hs
        simp only [smul_sub]
        rw [integral_sub iJ ij]
        rw [sub_eq_zero]
        exact neg_inj.mp (weak.symm.trans (congr.trans part))
    -- every point of the punctured ball lies in one of the annuli
    have all := ae_all_iff.mpr each
    rw [ae_restrict_iff' measurableSet_ball]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hnul : ∀ᵐ x : Space n, x ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) 0)
    filter_upwards [all, hnul] with x hx hx0 hxb
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hxb
    set δ := min ‖x‖ (R - ‖x‖)
    have hδ : 0 < δ := lt_min hr (by linarith)
    obtain ⟨m, hm⟩ := exists_nat_gt (R / δ)
    have h3 : (0:ℝ) < (m:ℝ)+3 := by positivity
    have hsmall : R / ((m:ℝ)+3) < δ := by
      rw [div_lt_iff₀ h3]
      rw [div_lt_iff₀ hδ] at hm
      nlinarith
    have hin : x ∈ annulus n (a m) (b m) := by
      constructor
      · exact hsmall.trans_le (min_le_left _ _)
      · show ‖x‖ < R - R / ((m:ℝ)+3)
        have := hsmall.trans_le (min_le_right ‖x‖ (R - ‖x‖))
        linarith
    exact sub_eq_zero.mp (hx m hin)

end ThermalCrystals.Ground.ShellRates
