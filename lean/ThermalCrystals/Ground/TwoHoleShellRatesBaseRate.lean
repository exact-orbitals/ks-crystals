import ThermalCrystals.Ground.TwoHoleShellRatesRadialCutoff
import ThermalCrystals.Ground.TwoHoleShellRatesEulerShellIntegral
import ThermalCrystals.Ground.TwoHoleShellRatesEulerTowerJet
import ThermalCrystals.Ground.TwoHoleShellRatesShell
import ThermalCrystals.Ground.SobolevTraceRadial

/-! # Shell rates: base shell rates `3/2` of the Euler profiles of a radial `H^{d+3}` jet -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground.ShellRates
open DyadicAssembly

theorem measurableSet_shellS (n : ℕ) (t : ℝ) : MeasurableSet (shellS n t) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

section Words
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H]

theorem hardyJetIntegral_cons_le (K : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) (q : ℕ)
    (i : Fin n) (z : List (Fin n)) : hardyJetIntegral K q (i :: z) ≤ hardyJetIntegral K (q + 1) z :=
  Finset.single_le_sum (f := fun j => hardyJetIntegral K q (j :: z))
    (fun _ _ => hardyJetIntegral_nonneg _ _ _) (Finset.mem_univ i)

theorem hardyJetIntegral_word_le (K : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) :
    ∀ (v w : List (Fin n)) (q : ℕ),
      hardyJetIntegral K q (v ++ w) ≤ hardyJetIntegral K (q + v.length) w
  | [], w, q => by simp
  | i :: v, w, q => by
      refine (hardyJetIntegral_cons_le K q i (v ++ w)).trans ?_
      rw [List.length_cons, show q + (v.length + 1) = q + 1 + v.length by omega]
      exact hardyJetIntegral_word_le K v w (q + 1)

end Words

/-- Energy of the radial chart cutoff of a local jet on `ball 0 r₀`, every word, uniformly. -/
theorem cutoff_energy (d : ℕ) {r₀ : ℝ} (ha : 0 < 3 * r₀ / 4) (hab : 3 * r₀ / 4 < 7 * r₀ / 8) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (J : List (Fin (2 * d + 3)) → EuclideanSpace ℝ (Fin (2 * d + 3)) → H),
      IsHilbertSobolevJetOn (ball 0 r₀) (d + 3) J →
      ∀ (q : ℕ) (w : List (Fin (2 * d + 3))), q + w.length ≤ d + 3 →
        hardyJetIntegral (chartCutoffJet (radialCutoff ha hab)
          (fun v => (ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀).indicator (J v))) q w ≤
          C * localJetNormSq (ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀) J (d + 3) := by
  choose C hC hb using fun m : ℕ =>
    shellRates_global_cutoff_energy_level_uniform.{u} (n := 2 * d + 3) (p := d + 3)
      (radialCutoff_contDiff ha hab)
      (radialCutoff_hasCompactSupport ha hab) m []
  refine ⟨∑ m ∈ Finset.range (d + 4), C m, Finset.sum_nonneg fun m _ => hC m, ?_⟩
  intro H _ _ J hJ q w hqw
  have hN := shellRates_localJetNormSq_nonneg (p := d + 3)
    (ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀) J
  have h1 := hardyJetIntegral_word_le (chartCutoffJet (radialCutoff ha hab)
    (fun v => (ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀).indicator (J v))) w [] q
  rw [List.append_nil] at h1
  refine h1.trans ((hb (q + w.length) H _ measurableSet_ball J hJ (by simpa using hqw)).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun m _ => hC m) (Finset.mem_range.mpr (by omega))) hN


/-- **Base rates.** For a radial local `H^{d+3}` jet in dimension `2d+3`, each Euler profile of
order `j ≤ d+3`, minus the value at the origin at order `0`, has shell integral
`≤ C B² t^{2(d+3)}` on shells `t ≤ r₀/4`: shell rate `3/2`. The constant is chosen before the
space. -/
theorem core_rates (d : ℕ) {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (J : List (Fin (2 * d + 3)) → EuclideanSpace ℝ (Fin (2 * d + 3)) → H)
      (u : ℕ → ℝ → H) (B : ℝ),
      IsHilbertSobolevJetOn (ball 0 r₀) (d + 3) J →
      localJetNormSq (ball 0 r₀) J (d + 3) ≤ B ^ 2 →
      (∀ᵐ X ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀)),
        J [] X = u 0 (Real.log ‖X‖)) →
      (∀ j < d + 3, HasLogShellDerivativeOn (Iio (Real.log r₀)) (u j) (u (j + 1))) →
      (∀ j ≤ d + 3, ∀ a : ℝ, 0 < a →
        MemLp (u j) 2 (volume.restrict (Ioo (Real.log a) (Real.log r₀)))) →
      (∀ j ≤ d + 3, ∀ t : ℝ, 0 < t → t ≤ r₀ / 4 →
        MemLp (fun X : EuclideanSpace ℝ (Fin (2 * d + 3)) => u j (Real.log ‖X‖)) 2
          (volume.restrict (shellS (2 * d + 3) t))) →
      ∀ j ≤ d + 3, ∀ t : ℝ, 0 < t → t ≤ r₀ / 4 →
        ∫ X in shellS (2 * d + 3) t,
            ‖u j (Real.log ‖X‖) - (if j = 0 then hilbertRep (J []) 0 else 0)‖ ^ 2 ≤
          C * B ^ 2 * t ^ (2 * (d + 3)) := by
  classical
  have ha : 0 < 3 * r₀ / 4 := by positivity
  have hab : 3 * r₀ / 4 < 7 * r₀ / 8 := by linarith
  obtain ⟨CE, hCE, hEn⟩ := cutoff_energy.{u} d ha hab
  obtain ⟨Ceu, hCeu, heu⟩ := euler_shell_integral.{u} d
  obtain ⟨C0, hC0, hev⟩ := jet_even.{u} (2 * d + 3) (d + 3) (by omega)
  obtain ⟨Cm, _, hemb⟩ := jet_embedding.{u} (2 * d + 3) (d + 3) (by omega)
  set vol1 := (volume (closedBall (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) 1)).toReal
  have hvol1 : 0 ≤ vol1 := ENNReal.toReal_nonneg
  refine ⟨Ceu * CE + C0 * ((d + 4) * CE) * 2 ^ (2 * (d + 3)) * vol1, by positivity, ?_⟩
  intro H _ _ _ _ _ J u B hJ hB h0 hweak hloc hmem j hj t ht htr
  let χ : EuclideanSpace ℝ (Fin (2 * d + 3)) → ℝ := radialCutoff ha hab
  let K := chartCutoffJet χ (fun v => (ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀).indicator (J v))
  have hχs : tsupport χ ⊆ ball 0 r₀ :=
    (radialCutoff_tsupport ha hab).trans (closedBall_subset_ball (by linarith))
  have hK : IsHilbertSobolevJet (d + 3) K :=
    shellRates_global_cutoff_jet measurableSet_ball hJ (radialCutoff_contDiff ha hab)
      (radialCutoff_hasCompactSupport ha hab) hχs
  set E := CE * B ^ 2 with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hE : ∀ q w, q + w.length ≤ d + 3 → hardyJetIntegral K q w ≤ E := fun q w h =>
    (hEn H J hJ q w h).trans (mul_le_mul_of_nonneg_left hB hCE)
  have hplat : ∀ x : EuclideanSpace ℝ (Fin (2 * d + 3)), ‖x‖ < 3 * r₀ / 4 → ∀ v, K v x = J v x := by
    intro x hx v
    have hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀ := mem_ball_zero_iff.mpr (by linarith)
    exact (chartCutoffJet_plateau (radialCutoff_eventually_one ha hab hx) v
      (fun v => (ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀).indicator (J v))).trans
      (indicator_of_mem hxr _)
  let V : ℝ → H := fun r =>
    radialBump ha hab (r ^ 2) • (if r < r₀ then u 0 (Real.log r) else 0)
  have h0' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * d + 3)))),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀ → J [] x = u 0 (Real.log ‖x‖) :=
    (ae_restrict_iff' measurableSet_ball).mp h0
  have hV : K [] =ᵐ[volume] fun x => V ‖x‖ := by
    filter_upwards [h0'] with x hx
    simp only [K, chartCutoffJet_nil, V, χ, radialCutoff]
    by_cases hxr : ‖x‖ < r₀
    · rw [indicator_of_mem (mem_ball_zero_iff.mpr hxr), hx (mem_ball_zero_iff.mpr hxr), ite_eq_left_of_eq_true _ _ (eq_true hxr)]
    · rw [indicator_of_notMem (by simpa using hxr), ite_eq_right_of_eq_false _ _ (eq_false hxr)]
  set S := shellS (2 * d + 3) t with hSdef
  have hSm : MeasurableSet S := measurableSet_shellS (2 * d + 3) t
  have hSsub : ∀ x ∈ S, x ≠ 0 ∧ ‖x‖ ≤ 2 * t := by
    intro x hx
    refine ⟨fun h => ?_, hx.2⟩
    have := hx.1
    rw [h, norm_zero] at this
    linarith
  have hSplat : ∀ x ∈ S, ‖x‖ < 3 * r₀ / 4 := fun x hx => by
    have := hx.2
    linarith
  have hSball : S ⊆ ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀ := fun x hx =>
    mem_ball_zero_iff.mpr (by linarith [hSplat x hx])
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · -- order zero: the even Hölder bound at the origin
    simp only [ite_true]
    have heven : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * d + 3)))), K [] (-x) = K [] x := by
      have hneg := (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin (2 * d + 3))))
        ).quasiMeasurePreserving.ae_eq_comp hV
      filter_upwards [hV, hneg] with x h1 h2
      simp only [Function.comp_apply, norm_neg] at h2
      rw [h2, h1]
    obtain ⟨_, _, hbound⟩ := hev H K hK heven
    obtain ⟨hcont, hae, _⟩ := hemb H K hK
    have hrep : hilbertRep (J []) 0 = hilbertRep (K []) 0 := by
      refine hilbertRep_eqOn_of_continuousOn (U := ball 0 (3 * r₀ / 4)) isOpen_ball
        hcont.continuousOn ?_ (mem_ball_self ha)
      filter_upwards [hae] with y hy hyb
      rw [hy, hplat y (mem_ball_zero_iff.mp hyb)]
    have hJNS : hilbertJetNormSq K (d + 3) ≤ (d + 4) * E := by
      unfold hilbertJetNormSq
      calc ∑ k ∈ Finset.range (d + 3 + 1), hardyJetIntegral K k []
          ≤ ∑ k ∈ Finset.range (d + 3 + 1), E :=
            Finset.sum_le_sum fun k hk => hE k [] (by simpa using Finset.mem_range.mp hk)
        _ = (d + 4) * E := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have hJNS0 : 0 ≤ hilbertJetNormSq K (d + 3) :=
      Finset.sum_nonneg fun k _ => hardyJetIntegral_nonneg _ _ _
    let c : ℝ := C0 * (2 * t) ^ 3 * ((d + 4) * E)
    have hpw : ∀ᵐ x ∂(volume.restrict S),
        ‖u 0 (Real.log ‖x‖) - hilbertRep (J []) 0‖ ^ 2 ≤ c := by
      have hS0 := ae_restrict_of_ae_restrict_of_subset hSball h0
      filter_upwards [hS0, ae_restrict_of_ae hae, ae_restrict_mem hSm] with x hx hxa hxS
      rw [← hx, ← hplat x (hSplat x hxS) [], ← hxa, hrep]
      refine (hbound x).trans ?_
      have hx2 : ‖x‖ ^ 3 ≤ (2 * t) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hSsub x hxS).2 3
      show C0 * ‖x‖ ^ 3 * hilbertJetNormSq K (d + 3) ≤ C0 * (2 * t) ^ 3 * ((d + 4) * E)
      gcongr
    have hSfin : volume S ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) (2 * t)) :=
      measure_mono fun x hx => mem_closedBall_zero_iff.mpr (hSsub x hx).2
    have hball : volume (closedBall (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) (2 * t)) =
        ENNReal.ofReal ((2 * t) ^ (2 * d + 3)) * volume (closedBall (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) 1) := by
      rw [Measure.addHaar_closedBall' _ _ (by positivity), finrank_euclideanSpace_fin]
    have hSlt : volume S < ⊤ := hSfin.trans_lt (by
      rw [hball]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)
    have hne : volume (closedBall (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) (2 * t)) ≠ ⊤ := by
      rw [hball]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
    have hSreal : (volume S).toReal ≤ (2 * t) ^ (2 * d + 3) * vol1 := by
      have := ENNReal.toReal_mono hne hSfin
      rwa [hball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    have hci : Integrable (fun _ : EuclideanSpace ℝ (Fin (2 * d + 3)) => c) (volume.restrict S) :=
      haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSlt.ne
      integrable_const c
    have step1 : (∫ x in S, ‖u 0 (Real.log ‖x‖) - hilbertRep (J []) 0‖ ^ 2) ≤ ∫ x in S, c :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hci hpw
    have step2 : (∫ x in S, c) = (volume S).toReal * c := by
      rw [setIntegral_const, smul_eq_mul]
      rfl
    have step3 : (volume S).toReal * c ≤ (2 * t) ^ (2 * d + 3) * vol1 * c :=
      mul_le_mul_of_nonneg_right hSreal (by positivity)
    have step4 : (2 * t) ^ (2 * d + 3) * vol1 * c =
        (C0 * ((d + 4) * CE) * 2 ^ (2 * (d + 3)) * vol1) * B ^ 2 * t ^ (2 * (d + 3)) := by
      simp only [c, hEdef]
      rw [show 2 * (d + 3) = (2 * d + 3) + 3 by ring]
      ring
    have step5 : (C0 * ((d + 4) * CE) * 2 ^ (2 * (d + 3)) * vol1) * B ^ 2 * t ^ (2 * (d + 3)) ≤
        (Ceu * CE + C0 * ((d + 4) * CE) * 2 ^ (2 * (d + 3)) * vol1) * B ^ 2 *
          t ^ (2 * (d + 3)) := by
      have h1 : 0 ≤ Ceu * CE := mul_nonneg hCeu hCE
      have h2 : 0 ≤ B ^ 2 * t ^ (2 * (d + 3)) := by positivity
      nlinarith
    exact step1.trans (step2.le.trans (step3.trans (step4.le.trans step5)))
  · -- positive orders: the Euler contraction and weighted Hardy
    have hj0 : j ≠ 0 := by omega
    simp only [hj0, ite_false, sub_zero]
    have hid := jet_identify (n := 2 * d + 3) (p := d + 3) (by omega) hr₀ hloc hweak hJ h0
    have hall : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀)),
        ∀ v : List (Fin (2 * d + 3)), v.length ≤ d + 3 → J v x = jet u (2 * d + 3) v x := by
      rw [ae_all_iff]
      intro v
      by_cases hv : v.length ≤ d + 3
      · filter_upwards [hid v hv] with x hx _ using hx
      · exact ae_of_all _ fun x h => absurd h hv
    have hallS : ∀ᵐ x ∂(volume.restrict S),
        ∀ v : List (Fin (2 * d + 3)), v.length ≤ d + 3 → K v x = jet u (2 * d + 3) v x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSball hall, ae_restrict_mem hSm]
        with x hx hxS v hv
      rw [hplat x (hSplat x hxS) v]
      exact hx v hv
    have h := heu H K V E u S t hK hV hE ht hSm hSsub hallS j hj1 hj (hmem j hj t ht htr)
    calc ∫ x in S, ‖u j (Real.log ‖x‖)‖ ^ 2 ≤ Ceu * E * t ^ (2 * (d + 3)) := h
      _ = (Ceu * CE) * B ^ 2 * t ^ (2 * (d + 3)) := by rw [hEdef]; ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ C0 * ((d + 4) * CE) * 2 ^ (2 * (d + 3)) * vol1 := by positivity
          linarith

/-- The value at the origin of a local `H^{d+3}` jet in dimension `2d+3` is bounded by its local
norm, with a constant chosen before the space. -/
theorem rep_zero_bound (d : ℕ) {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (J : List (Fin (2 * d + 3)) → EuclideanSpace ℝ (Fin (2 * d + 3)) → H),
      IsHilbertSobolevJetOn (ball 0 r₀) (d + 3) J →
      ‖hilbertRep (J []) 0‖ ^ 2 ≤ C * localJetNormSq (ball 0 r₀) J (d + 3) :=
  shellRates_local_rep_bound.{u} (2 * d + 3) (d + 3) (by omega) hr₀

end ThermalCrystals.Ground.ShellRates
