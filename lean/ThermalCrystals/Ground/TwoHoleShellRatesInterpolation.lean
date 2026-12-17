import ThermalCrystals.Ground.TwoHoleShellRatesWindowRate
import ThermalCrystals.Ground.LogShellInterval
import ThermalCrystals.Ground.LogShellRadialNorm

/-! # Shell rates: GN′ upgrade of log-window rates above the base order -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground.ShellRates


/-- The squared `L²` norm is the integral of the squared pointwise norm. -/
private theorem lpNorm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ (2:ℝ) ∂μ := integral_nonneg fun _ => by positivity
  rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul hI]
  norm_num

/-- A rate on the two neighbouring windows `win (t/2)` and `win (2t)` controls the `L²` norm
on the doubled log interval around `log t`. -/
private theorem big_bound {H : Type*} [NormedAddCommGroup H] {G : ℝ → H} {T A α t : ℝ}
    (hA : 0 ≤ A) (ht : 0 < t) (h2t : 2 * t ≤ T) (hG : WinRate G T A α) :
    MemLp G 2 (volume.restrict (ball (Real.log t) (2 * Real.log 2))) ∧
      lpNorm G 2 (volume.restrict (ball (Real.log t) (2 * Real.log 2))) ≤
        A * ((2:ℝ) ^ (-α) + 2 ^ α) * t ^ α := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := hG (t/2) (by positivity) (by linarith)
  have h2 := hG (2*t) (by positivity) h2t
  have hsub : ball (Real.log t) (2 * Real.log 2) ⊆ win (t/2) ∪ win (2*t) := by
    intro x hx
    rw [mem_ball, Real.dist_eq, abs_lt] at hx
    simp only [win, Real.log_div ht.ne' two_ne_zero, Real.log_mul two_ne_zero ht.ne', mem_union,
      mem_Icc]
    by_cases hxt : x ≤ Real.log t
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hle : volume.restrict (ball (Real.log t) (2 * Real.log 2)) ≤
      volume.restrict (win (t/2)) + volume.restrict (win (2*t)) :=
    (Measure.restrict_mono hsub le_rfl).trans (Measure.restrict_union_le _ _)
  have hmem := h1.1.add_measure h2.1
  have hm : MemLp G 2 (volume.restrict (ball (Real.log t) (2 * Real.log 2))) :=
    hmem.mono_measure hle
  refine ⟨hm, ?_⟩
  have hint : ∫ s in ball (Real.log t) (2 * Real.log 2), ‖G s‖ ^ 2 ≤
      (A * (t/2) ^ α) ^ 2 + (A * (2*t) ^ α) ^ 2 := by
    calc ∫ s in ball (Real.log t) (2 * Real.log 2), ‖G s‖ ^ 2
        ≤ ∫ s, ‖G s‖ ^ 2 ∂(volume.restrict (win (t/2)) + volume.restrict (win (2*t))) :=
          integral_mono_measure hle (ae_of_all _ fun _ => by positivity)
            (hmem.integrable_norm_pow two_ne_zero)
      _ = (∫ s in win (t/2), ‖G s‖ ^ 2) + ∫ s in win (2*t), ‖G s‖ ^ 2 :=
          integral_add_measure (h1.1.integrable_norm_pow two_ne_zero)
            (h2.1.integrable_norm_pow two_ne_zero)
      _ ≤ _ := add_le_add h1.2 h2.2
  have hX : 0 ≤ A * (t/2) ^ α := mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  have hY : 0 ≤ A * (2*t) ^ α := mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  have hsq : lpNorm G 2 (volume.restrict (ball (Real.log t) (2 * Real.log 2))) ≤
      A * (t/2) ^ α + A * (2*t) ^ α := by
    rw [← pow_le_pow_iff_left₀ lpNorm_nonneg (add_nonneg hX hY) two_ne_zero, lpNorm_two_sq hm]
    nlinarith [hint, mul_nonneg hX hY]
  refine hsq.trans_eq ?_
  rw [Real.div_rpow ht.le zero_le_two, Real.mul_rpow zero_le_two ht.le, Real.rpow_neg zero_le_two]
  have : (0:ℝ) < 2 ^ α := Real.rpow_pos_of_pos two_pos _
  field_simp

/-every Hilbert space: the constant depends only on the radii and the top order. -/
private theorem unif_interp {r R : ℝ} (hr : 0 < r) (hR : r < R) {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ≤ N, ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (c : ℝ) (j₁ : ℕ) (F : ℕ → ℝ → H),
      (∀ j ≤ N, MemLp (F (j₁+j)) 2 (volume.restrict (ball c R))) →
      (∀ j < N, HasLogShellDerivativeOn (ball c R) (F (j₁+j)) (F (j₁+j+1))) →
      lpNorm (F (j₁+i)) 2 (volume.restrict (ball c r)) ≤
        C * lpNorm (F j₁) 2 (volume.restrict (ball c R))^(1-(i:ℝ)/N) *
          (∑ j ∈ Finset.range (N+1), lpNorm (F (j₁+j)) 2 (volume.restrict (ball c R)))^((i:ℝ)/N) := by
  classical
  let b : ContDiffBump (0 : ℝ) := ⟨r, (r+R)/2, hr, by linarith⟩
  obtain ⟨K,hK,hb⟩ := exists_logCutoff_bound N b.contDiff b.hasCompactSupport
  have Kpos : 0 < K := by linarith
  have one_le : (1:ℝ) ≤ 2^N * K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hK
  refine ⟨(2:ℝ)^N * K, by positivity, ?_⟩
  intro i hi H _ _ _ c j₁ F hF hD
  let θ := (i:ℝ)/N
  have ht : 0 ≤ θ := by dsimp [θ]; positivity
  have ht1 : θ ≤ 1 := (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hi)
  have ht' : 0 ≤ 1-θ := sub_nonneg.mpr ht1
  let I := ball c R
  let G (j : ℕ) := I.indicator (F (j₁+j))
  let χ (x : ℝ) : ℝ := b (x-c)
  let V := logCutoffTower χ G
  have measI : MeasurableSet I := measurableSet_ball
  have gm j (hj : j ≤ N) : MemLp (G j) 2 volume :=
    (memLp_indicator_iff_restrict measI.nullMeasurableSet).mpr (hF j hj)
  have gnorm j : lpNorm (G j) 2 volume = lpNorm (F (j₁+j)) 2 (volume.restrict I) := by
    simp only [G, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict measI.nullMeasurableSet]
  have grad j (hj : j < N) : HasLogShellDerivativeOn I (G j) (G (j+1)) := by
    simpa only [I,G,Nat.add_assoc] using (hD j hj).indicator
  have smooth : ContDiff ℝ ∞ χ := b.contDiff.comp (contDiff_id.sub contDiff_const)
  have supp : tsupport χ ⊆ closedBall c ((r+R)/2) := by
    apply closure_minimal _ isClosed_closedBall
    intro s hs
    by_contra hn
    have hdist : b.rOut ≤ dist (s-c) 0 := by
      simpa only [b, Real.dist_eq, sub_zero] using (not_le.mp (show ¬ dist s c ≤ (r+R)/2 from hn)).le
    exact hs (b.zero_of_le_dist hdist)
  have compact : HasCompactSupport χ :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure supp
  have inside : tsupport χ ⊆ I := supp.trans (closedBall_subset_ball (by linarith))
  have cs j (hj : j ≤ N) (s : ℝ) : ‖iteratedDeriv j χ s‖ ≤ K := by
    change ‖iteratedDeriv j (fun t => b (t-c)) s‖ ≤ K
    rw [iteratedDeriv_comp_sub_const]
    exact hb j hj (s-c)
  have vm j (hj : j ≤ N) : MemLp (V j) 2 volume :=
    logCutoffTower_memLp j smooth compact (fun m hm => gm m (hm.trans hj))
  have vd j (hj : j < N) : HasLogShellDerivativeOn univ (V j) (V (j+1)) :=
    logCutoffTower_weak j smooth compact inside (fun m hm => gm m (by omega))
      (fun m hm => grad m (by omega))
  let A := lpNorm (F j₁) 2 (volume.restrict I)
  let B := ∑ j ∈ Finset.range (N+1), lpNorm (F (j₁+j)) 2 (volume.restrict I)
  have bndG j (hj : j ≤ N) : lpNorm (G j) 2 volume ≤ B := by
    rw [gnorm]
    exact Finset.single_le_sum (f := fun j => lpNorm (F (j₁+j)) 2 (volume.restrict I))
      (fun _ _ => lpNorm_nonneg) (Finset.mem_range.mpr (by omega))
  have v0 : lpNorm (V 0) 2 volume ≤ A := by
    have h : ∀ s, ‖χ s‖ ≤ 1 := fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (b.nonneg)]
      exact b.le_one
    have bnd : ∀ᵐ s ∂volume, ‖V 0 s‖ ≤ ‖G 0 s‖ := ae_of_all _ fun s => by
      change ‖χ s • G 0 s‖ ≤ _
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h s)
    have he := eLpNorm_mono_ae (vm 0 (Nat.zero_le N)).aestronglyMeasurable bnd (p := 2)
    simpa only [toReal_eLpNorm, gnorm, Nat.add_zero, A] using
      ENNReal.toReal_mono (gm 0 (Nat.zero_le N)).eLpNorm_ne_top he
  have vN := (logCutoffTower_bound N smooth Kpos.le cs (fun j hj => ⟨gm j hj,bndG j hj⟩)).2
  have vi : lpNorm (F (j₁+i)) 2 (volume.restrict (ball c r)) ≤ lpNorm (V i) 2 volume := by
    have eqs : F (j₁+i) =ᵐ[volume.restrict (ball c r)] V i := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_ball] with s hs
      have hsrc : s-c ∈ ball (0:ℝ) b.rIn := by
        simpa only [b, mem_ball, Real.dist_eq, sub_zero] using hs
      have htend : Tendsto (fun t : ℝ => t-c) (𝓝 s) (𝓝 (s-c)) :=
        (continuous_id.sub continuous_const).tendsto s
      have hplat : χ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := htend.eventually (b.eventuallyEq_one_of_mem_ball hsrc)
      have hsI : s ∈ I := (ball_subset_ball hR.le) hs
      simp only [V, logCutoffTower_plateau i G hplat, one_smul, G, indicator_of_mem hsI]
    simp only [← toReal_eLpNorm]
    rw [eLpNorm_congr_ae eqs]
    exact ENNReal.toReal_mono (vm i hi).eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hGN := logShell_weak_interpolation V hN hi vm vd
  have Bpos : 0 ≤ B := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have final := vi.trans (hGN.trans (mul_le_mul (Real.rpow_le_rpow lpNorm_nonneg v0 ht')
    (Real.rpow_le_rpow lpNorm_nonneg vN ht) (Real.rpow_nonneg lpNorm_nonneg _)
    (Real.rpow_nonneg lpNorm_nonneg _)))
  change _ ≤ (2^N*K) * A^(1-θ) * B^θ
  have hCθ : ((2:ℝ)^N*K)^θ ≤ 2^N*K := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le ht1
  refine final.trans (le_of_eq_of_le (b := ((2:ℝ)^N*K)^θ * A^(1-θ) * B^θ) ?_ ?_)
  · rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^N*K) Bpos]; ring
  · gcongr
    exact Real.rpow_nonneg lpNorm_nonneg _

/-- **GN′ rate upgrade.** A log tower whose orders `0..2k+1` have rate `-ε` and whose order `d+3`
has rate `3/2` has rate `3/4 - ε/2` at every order `d+3 ≤ j ≤ k+2`, on windows up to `T`.
The constant is fixed before the Hilbert space and the tower. -/
theorem gn_upgrade (k d : ℕ) (hd : d + 2 ≤ k) {ε T : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1 / 2)
    (hT : 0 < T) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (F : ℕ → ℝ → H) (A : ℝ), 0 ≤ A →
      (∀ j < 2 * k + 1,
        HasLogShellDerivativeOn (Iio (Real.log (4 * T))) (F j) (F (j + 1))) →
      (∀ j ≤ 2 * k + 1, WinRate (F j) (2 * T) A (-ε)) →
      WinRate (F (d + 3)) (2 * T) A (3 / 2) →
      ∀ j, d + 3 ≤ j → j ≤ k + 2 → WinRate (F j) T (C * A) (3 / 4 - ε / 2) := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C0, hC0, hint⟩ := unif_interp (r := Real.log 2) (R := 2 * Real.log 2) l2 (by linarith)
    (N := 2 * k + 1 - (d + 3)) (by omega)
  set K1 : ℝ := (2:ℝ) ^ (-(3/2:ℝ)) + 2 ^ (3/2:ℝ) with hK1
  set K2 : ℝ := (2:ℝ) ^ (-(-ε)) + 2 ^ (-ε) with hK2
  have hK1p : 0 ≤ K1 := by positivity
  have hK2p : 0 ≤ K2 := by positivity
  set K : ℝ := K1 + ((2 * k + 1 - (d + 3) : ℕ) + 1 : ℝ) * K2 with hK
  have hKp : 0 ≤ K := by positivity
  refine ⟨C0 * K + 1, by positivity, ?_⟩
  intro H _ _ _ F A hA hD hrate hbase j hj1 hj2 t ht htT
  have hj : j ≤ 2 * k + 1 := by omega
  obtain ⟨hθ0, hθ1, hE, he0⟩ := logShell_G2_rate hd hj1 hj2 hε hε'
  refine ⟨(hrate j hj t ht (by linarith)).1, ?_⟩
  have hC1 : 1 ≤ C0 * K + 1 := by have := mul_nonneg hC0.le hKp; linarith
  by_cases ht1 : 1 < t
  · refine (hrate j hj t ht (by linarith)).2.trans ?_
    apply pow_le_pow_left₀ (mul_nonneg hA (Real.rpow_nonneg ht.le _))
    have h1 : t ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
    have h2 : 1 ≤ t ^ (3/4 - ε/2) := Real.one_le_rpow ht1.le (by linarith)
    have h3 : 1 ≤ (C0 * K + 1) * t ^ (3/4 - ε/2) := by nlinarith
    calc A * t ^ (-ε) ≤ A * 1 := mul_le_mul_of_nonneg_left h1 hA
      _ ≤ A * ((C0 * K + 1) * t ^ (3/4 - ε/2)) := mul_le_mul_of_nonneg_left h3 hA
      _ = _ := by ring
  replace ht1 : t ≤ 1 := not_lt.mp ht1
  have hjeq : d + 3 + (j - (d + 3)) = j := by omega
  have hsub : ball (Real.log t) (2 * Real.log 2) ⊆ Iio (Real.log (4 * T)) := by
    intro x hx
    rw [mem_ball, Real.dist_eq, abs_lt] at hx
    have h4 : Real.log (4 * T) = 2 * Real.log 2 + Real.log T := by
      rw [Real.log_mul (by norm_num) hT.ne', show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have := Real.log_le_log ht htT
    rw [mem_Iio]; linarith
  have bb (m : ℕ) (hm : m ≤ 2 * k + 1) := big_bound hA ht (by linarith) (hrate m hm)
  have hI := hint (j - (d + 3)) (by omega) H (Real.log t) (d + 3) F
    (fun m hm => (bb (d + 3 + m) (by omega)).1)
    (fun m hm => (hD (d + 3 + m) (by omega)).mono hsub)
  rw [hjeq] at hI
  have ha : lpNorm (F (d + 3)) 2 (volume.restrict (ball (Real.log t) (2 * Real.log 2))) ≤
      (A * K) * t ^ (3/2:ℝ) := by
    refine (big_bound hA ht (by linarith) hbase).2.trans ?_
    have : K1 ≤ K := by have := mul_nonneg (by positivity : (0:ℝ) ≤ ((2 * k + 1 - (d + 3) : ℕ) + 1 : ℝ)) hK2p; linarith
    gcongr
  have hb : ∑ m ∈ Finset.range (2 * k + 1 - (d + 3) + 1),
      lpNorm (F (d + 3 + m)) 2 (volume.restrict (ball (Real.log t) (2 * Real.log 2))) ≤
      (A * K) * t ^ (-ε) := by
    calc _ ≤ ∑ m ∈ Finset.range (2 * k + 1 - (d + 3) + 1), A * K2 * t ^ (-ε) :=
          Finset.sum_le_sum fun m hm => (bb (d + 3 + m) (by
            have := Finset.mem_range.mp hm; omega)).2
      _ = ((2 * k + 1 - (d + 3) : ℕ) + 1 : ℝ) * (A * K2 * t ^ (-ε)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (A * K) * t ^ (-ε) := by
          have hx : ((2 * k + 1 - (d + 3) : ℕ) + 1 : ℝ) * K2 ≤ K := by linarith
          have := Real.rpow_nonneg ht.le (-ε)
          calc _ = (((2 * k + 1 - (d + 3) : ℕ) + 1 : ℝ) * K2) * (A * t ^ (-ε)) := by ring
            _ ≤ K * (A * t ^ (-ε)) := mul_le_mul_of_nonneg_right hx (by positivity)
            _ = _ := by ring
  have hAK : 0 ≤ A * K := mul_nonneg hA hKp
  have rate := logShell_interpolated_rate lpNorm_nonneg (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
    hC0.le hAK hAK ht hθ0 (by linarith) hI ha hb
  rw [mul_assoc C0, ← Real.rpow_add' hAK (by norm_num), sub_add_cancel, Real.rpow_one] at rate
  have hexp : t ^ ((3/2:ℝ) * (1 - ((j - (d + 3) : ℕ) : ℝ) / ((2 * k + 1 - (d + 3) : ℕ) : ℝ)) +
      -ε * (((j - (d + 3) : ℕ) : ℝ) / ((2 * k + 1 - (d + 3) : ℕ) : ℝ))) ≤ t ^ (3/4 - ε/2) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hz : lpNorm (F j) 2 (volume.restrict (ball (Real.log t) (Real.log 2))) ≤
      (C0 * K + 1) * A * t ^ (3/4 - ε/2) := by
    refine rate.trans ?_
    have := Real.rpow_nonneg ht.le (3/4 - ε/2)
    calc C0 * (A * K) * _ ≤ C0 * (A * K) * t ^ (3/4 - ε/2) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hC0.le hAK)
      _ ≤ (C0 * K + 1) * A * t ^ (3/4 - ε/2) := by nlinarith [mul_nonneg hA this]
  have hmem : MemLp (F j) 2 (volume.restrict (ball (Real.log t) (Real.log 2))) :=
    (bb j hj).1.mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)
  have hwin : win t = Icc (Real.log t - Real.log 2) (Real.log t + Real.log 2) := rfl
  rw [hwin, ← setIntegral_congr_set Ioo_ae_eq_Icc, ← Real.ball_eq_Ioo, ← lpNorm_two_sq hmem]
  exact pow_le_pow_left₀ lpNorm_nonneg hz 2

end ThermalCrystals.Ground.ShellRates
