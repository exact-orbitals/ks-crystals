import ThermalCrystals.Ground.CrossRadiusFixedJ
import ThermalCrystals.Ground.CrossRadiusEnergyFacts
import ThermalCrystals.Ground.CrossRadiusDerivExists
import ThermalCrystals.Ground.CrossRadiusLimitFacts
import ThermalCrystals.Ground.CrossRadiusUpper
import ThermalCrystals.Ground.CrossRadiusDerivativeBound

/-!
# Cross-radius item (b): the integrated bounded-limsup form from (a)

The derivative bound (a) is integrated over `[r, s]` for each member (`crossRadius_fixedj`), the
energy integral and the window energy are bounded by frequency differences
(`crossRadius_energy_facts`), and the frequency differences converge to those of the limit
frequency, which are controlled by a modulus of convergence of `N → m`.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace ThermalCrystals.Ground

variable {Λ : Lattice}

theorem limsup_le_of_eventually_le_tendsto {u v : ℕ → ℝ} {L X : ℝ}
    (hu0 : ∀ᶠ j in atTop, 0 ≤ u j) (huv : ∀ᶠ j in atTop, u j ≤ v j)
    (hv : Tendsto v atTop (𝓝 L)) (hLX : L ≤ X) :
    IsBoundedUnder (· ≤ ·) atTop u ∧ limsup u atTop ≤ X := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop u := isCoboundedUnder_le_of_eventually_le atTop hu0
  refine ⟨?_, ?_⟩
  · refine isBoundedUnder_of_eventually_le (a := L + 1) ?_
    filter_upwards [huv, hv.eventually (gt_mem_nhds (lt_add_one L))] with j h1 h2 using
      h1.trans h2.le
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    apply limsup_le_of_le hcob
    filter_upwards [huv, hv.eventually (gt_mem_nhds (show L < L + δ by linarith))] with j h1 h2
    linarith

theorem tendsto_two_mul_nhdsGT : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun s : ℝ => 2 * s) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.const_mul (2 : ℝ)).tendsto (0 : ℝ)
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos two_pos (show 0 < s from hs)

theorem tendsto_abs_nhdsGT : Tendsto (fun s : ℝ => |s|) (𝓝[>] 0) (𝓝 0) := by
  have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using this

set_option maxHeartbeats 1600000 in
theorem crossRadiusIntegrated_of_derivative {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ}
    (hder : crossRadiusDerivative_statement G n c ρ K m η) :
    crossRadiusIntegrated_statement G n c ρ K m η := by
  intro hP hdeg
  obtain ⟨Ca, hCa, r₀a, hr₀a, hevA⟩ := hder hP
  obtain ⟨r₁, r₂, hprof⟩ := hP.profile
  obtain ⟨ρc, hρc, hderiv⟩ := crossRadiusU_exists_deriv G c hprof
  obtain ⟨κ, hκ, C₀, hC₀, Q, hQ, r₂', hr₂', hevE⟩ :=
    crossRadius_energy_facts hP.countMoment hP.uniformH2 hP.uniformTagKinetic c ρ
      hP.separation_pos hP.separated G hP.anchored K hP.count_threshold
  obtain ⟨C₀', hC₀', r₀', hr₀', hAab⟩ := crossRadiusABove G hP hdeg
  obtain ⟨r₃, hr₃, θ, hθ0, hθ, hθb⟩ := exists_modulus hdeg
  have hApos : ∀ r, 0 < r → 0 < crossRadiusLimitA Λ n c m r :=
    crossRadiusLimitA_pos hP.countMoment hP.uniformH2 hP.uniformTagKinetic c ρ
      hP.separation_pos hP.separated G hP.anchored hP.density_limit m
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀ : ℝ, r₀ = min (min (min 1 r₀a) (min (ρc / (|r₂| + 1)) (r₂' / 2)))
      (min r₀' (r₃ / 2)) := ⟨_, rfl⟩
  have hr₂0 : 0 < |r₂| + 1 := by positivity
  have hr₀pos : 0 < r₀ := by
    rw [hr₀def]
    exact lt_min (lt_min (lt_min one_pos hr₀a) (lt_min (div_pos hρc hr₂0) (by positivity)))
      (lt_min hr₀' (by positivity))
  obtain ⟨⟨⟨hr₀1, hr₀a'⟩, ⟨hr₀ρ, hr₀2⟩⟩, hr₀', hr₀3⟩ :
      ((r₀ ≤ 1 ∧ r₀ ≤ r₀a) ∧ (r₀ ≤ ρc / (|r₂| + 1) ∧ r₀ ≤ r₂' / 2)) ∧ r₀ ≤ r₀' ∧ r₀ ≤ r₃ / 2 := by
    have h0 : r₀ ≤ min (min (min 1 r₀a) (min (ρc / (|r₂| + 1)) (r₂' / 2)))
      (min r₀' (r₃ / 2)) := le_of_eq hr₀def
    obtain ⟨h1, h2⟩ := le_min_iff.1 h0
    obtain ⟨h11, h12⟩ := le_min_iff.1 h1
    obtain ⟨h21, h22⟩ := le_min_iff.1 h2
    exact ⟨⟨le_min_iff.1 h11, le_min_iff.1 h12⟩, h21, h22⟩
  set N := frequency (densityGaussMass Λ n c) with hN
  set ε : ℝ → ℝ := fun s => (2 * θ s + C₀ * |s|) / κ + Q / κ * (2 * θ (2 * s) + C₀ * |s|) + |s|
    with hε
  set Pc : ℝ := 4 * Ca * (C₀' + 1) with hPc
  have hPc0 : 0 ≤ Pc := by positivity
  set B : ℝ := max (C₀' * crossRadiusLimitA Λ n c m r₀) ((2 * m + 1) * Pc) with hB
  have hm1 : (1 : ℝ) ≤ 2 * m + 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hPB : Pc ≤ B := (le_mul_of_one_le_left hPc0 hm1).trans (le_max_right _ _)
  have hPB2 : (2 * m + 1) * Pc ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := hPc0.trans hPB
  have hθ2 : Tendsto (fun s => θ (2 * s)) (𝓝[>] 0) (𝓝 0) := hθ.comp tendsto_two_mul_nhdsGT
  have hεlim : Tendsto ε (𝓝[>] 0) (𝓝 0) := by
    have := ((((hθ.const_mul 2).add (tendsto_abs_nhdsGT.const_mul C₀)).div_const κ).add
      (((hθ2.const_mul 2).add (tendsto_abs_nhdsGT.const_mul C₀)).const_mul (Q / κ))).add
      tendsto_abs_nhdsGT
    have h0 : (2 * 0 + C₀ * 0) / κ + Q / κ * (2 * 0 + C₀ * 0) + 0 = (0 : ℝ) := by simp
    rw [h0] at this
    exact this
  have hε0 : ∀ s, 0 ≤ ε s := by
    intro s
    have h1 : 0 ≤ 2 * θ s + C₀ * |s| :=
      add_nonneg (mul_nonneg two_pos.le (hθ0 s)) (mul_nonneg hC₀ (abs_nonneg s))
    have h2 : 0 ≤ 2 * θ (2 * s) + C₀ * |s| :=
      add_nonneg (mul_nonneg two_pos.le (hθ0 _)) (mul_nonneg hC₀ (abs_nonneg s))
    exact add_nonneg (add_nonneg (div_nonneg h1 hκ.le)
      (mul_nonneg (div_nonneg hQ.le hκ.le) h2)) (abs_nonneg s)
  -- the limit-frequency bounds
  have hbI : ∀ r s : ℝ, 0 < r → r < s → s ≤ r₀ →
      (N s - N r + C₀ * (s - r)) / κ ≤ (2 * θ s + C₀ * |s|) / κ := by
    intro r s hr hrs hsr
    have hs : 0 < s := hr.trans hrs
    have h1 := (abs_le.1 (hθb s hs (by linarith) s hs le_rfl)).2
    have h2 := (abs_le.1 (hθb s hs (by linarith) r hr hrs.le)).1
    refine div_le_div_of_nonneg_right ?_ hκ.le
    have : C₀ * (s - r) ≤ C₀ * |s| :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self s]) hC₀
    linarith
  have hbE : ∀ s : ℝ, 0 < s → s ≤ r₀ →
      Q / κ * (N (2 * s) - N s + C₀ * s) ≤ Q / κ * (2 * θ (2 * s) + C₀ * |s|) := by
    intro s hs hsr
    have h1 := (abs_le.1 (hθb (2 * s) (by linarith) (by linarith) (2 * s) (by linarith) le_rfl)).2
    have h2 := (abs_le.1 (hθb (2 * s) (by linarith) (by linarith) s hs (by linarith))).1
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hQ.le hκ.le)
    have : C₀ * s ≤ C₀ * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) hC₀
    linarith
  -- the combined limit is below `B A ε`
  have hLim : ∀ r s : ℝ, 0 < r → r < s → s ≤ r₀ →
      (4 * Ca * ((C₀' + 1) * crossRadiusLimitA Λ n c m s) *
        (((N s - N r + C₀ * (s - r)) / κ + Q / κ * (N (2 * s) - N s + C₀ * s)) + s) ≤
          B * crossRadiusLimitA Λ n c m s * ε s) ∧
      ((2 * m + 1) * (4 * Ca * ((C₀' + 1) * crossRadiusLimitA Λ n c m s) *
        (((N s - N r + C₀ * (s - r)) / κ + Q / κ * (N (2 * s) - N s + C₀ * s)) + s)) ≤
          B * crossRadiusLimitA Λ n c m s * ε s) := by
    intro r s hr hrs hsr
    have hs : 0 < s := hr.trans hrs
    have hA := hApos s hs
    have hX : ((N s - N r + C₀ * (s - r)) / κ + Q / κ * (N (2 * s) - N s + C₀ * s)) + s ≤ ε s := by
      have := hbI r s hr hrs hsr
      have := hbE s hs hsr
      have := le_abs_self s
      simp only [hε]
      linarith
    set X := ((N s - N r + C₀ * (s - r)) / κ + Q / κ * (N (2 * s) - N s + C₀ * s)) + s
    have hmain : Pc * crossRadiusLimitA Λ n c m s * X ≤ B * crossRadiusLimitA Λ n c m s * ε s :=
      calc Pc * crossRadiusLimitA Λ n c m s * X ≤ Pc * crossRadiusLimitA Λ n c m s * ε s :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg hPc0 hA.le)
        _ ≤ B * crossRadiusLimitA Λ n c m s * ε s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPB hA.le) (hε0 s)
    have heq : 4 * Ca * ((C₀' + 1) * crossRadiusLimitA Λ n c m s) * X =
        Pc * crossRadiusLimitA Λ n c m s * X := by simp only [hPc]; ring
    refine ⟨heq ▸ hmain, ?_⟩
    rw [heq]
    calc (2 * m + 1) * (Pc * crossRadiusLimitA Λ n c m s * X)
        = ((2 * m + 1) * Pc) * crossRadiusLimitA Λ n c m s * X := by ring
      _ ≤ ((2 * m + 1) * Pc) * crossRadiusLimitA Λ n c m s * ε s :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by linarith) hPc0) hA.le)
      _ ≤ B * crossRadiusLimitA Λ n c m s * ε s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPB2 hA.le) (hε0 s)
  -- the eventual finite-volume bounds
  have key : ∀ r s : ℝ, 0 < r → r < s → s ≤ r₀ → ∀ᶠ j in atTop,
      (0 ≤ ∫ t in r..s, G.crossRadiusEnergy c ρ K j t / t) ∧
      IntervalIntegrable (fun t => G.crossRadiusEnergy c ρ K j t / t) volume r s ∧
      (∫ t in r..s, G.crossRadiusEnergy c ρ K j t / t) ≤
        (G.freq c j s - G.freq c j r + C₀ * (s - r)) / κ ∧
      (∀ a : Fin (2 * m + 1),
        ‖G.crossRadiusU c m η j a r - G.crossRadiusU c m η j a s‖ ^ 2 ≤
          4 * Ca * ((C₀' + 1) * crossRadiusLimitA Λ n c m s) *
            (((G.freq c j s - G.freq c j r + C₀ * (s - r)) / κ +
              Q / κ * (G.freq c j (2 * s) - G.freq c j s + C₀ * s)) + s)) ∧
      |G.crossRadiusH c m η j s - G.crossRadiusH c m η j r| ≤ (2 * m + 1) *
          (4 * Ca * ((C₀' + 1) * crossRadiusLimitA Λ n c m s) *
            (((G.freq c j s - G.freq c j r + C₀ * (s - r)) / κ +
              Q / κ * (G.freq c j (2 * s) - G.freq c j s + C₀ * s)) + s)) := by
    intro r s hr hrs hsr
    have hs : 0 < s := hr.trans hrs
    have hA := hApos s hs
    filter_upwards [hevA, hevE, crossRadiusA_uniform hP hr hrs.le hA] with j hjA hjE hjU
    obtain ⟨hE0, hE2, hE3⟩ := hjE
    have hsr₂ : s ≤ r₂' := by linarith
    have hE0' : ∀ t ∈ Icc r s, 0 ≤ G.crossRadiusEnergy c ρ K j t := fun t ht =>
      hE0 t (hr.trans_le ht.1) (ht.2.trans hsr₂)
    obtain ⟨hint, hI⟩ := hE3 r s hr hrs.le hsr₂
    have hI0 : 0 ≤ ∫ t in r..s, G.crossRadiusEnergy c ρ K j t / t :=
      intervalIntegral.integral_nonneg hrs.le fun t ht =>
        div_nonneg (hE0' t ⟨ht.1, ht.2⟩) (hr.trans_le ht.1).le
    have hAj : ∀ t ∈ Icc r s, 0 ≤ G.crossRadiusA c m j t ∧
        G.crossRadiusA c m j t ≤ (C₀' + 1) * crossRadiusLimitA Λ n c m s := by
      intro t ht
      have ht0 := hr.trans_le ht.1
      refine ⟨div_nonneg (G.mass_pos c j ht0).le (pow_nonneg ht0.le _), ?_⟩
      have h1 := (abs_lt.1 (hjU t ht)).2
      have h2 := hAab t s ht0 ht.2 (hsr.trans hr₀')
      have : (C₀' + 1) * crossRadiusLimitA Λ n c m s =
          C₀' * crossRadiusLimitA Λ n c m s + crossRadiusLimitA Λ n c m s := by ring
      linarith
    have hderivj : ∀ (a : Fin (2 * m + 1)) (t : ℝ), t ∈ Icc r s →
        ∃ D, HasDerivAt (fun t => G.crossRadiusU c m η j a t) D t := by
      intro a t ht
      have ht0 := hr.trans_le ht.1
      refine hderiv j a t ht0 ?_
      have h1 : t ≤ ρc / (|r₂| + 1) := ht.2.trans (hsr.trans hr₀ρ)
      rw [le_div_iff₀ hr₂0] at h1
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self r₂) ht0.le]
    obtain ⟨hU, hH⟩ := crossRadius_fixedj G c ρ K m η j hCa hr hrs (hsr.trans hr₀a') hjA hderivj
      hAj hE0' hint
    have hes := hE2 s hs (by linarith)
    have hĀ : 0 ≤ 4 * Ca * ((C₀' + 1) * crossRadiusLimitA Λ n c m s) := by positivity
    have hcomb : 4 * Ca * ((C₀' + 1) * crossRadiusLimitA Λ n c m s) *
        ((∫ t in r..s, G.crossRadiusEnergy c ρ K j t / t) + G.crossRadiusEnergy c ρ K j s + s) ≤
        4 * Ca * ((C₀' + 1) * crossRadiusLimitA Λ n c m s) *
          (((G.freq c j s - G.freq c j r + C₀ * (s - r)) / κ +
            Q / κ * (G.freq c j (2 * s) - G.freq c j s + C₀ * s)) + s) :=
      mul_le_mul_of_nonneg_left (by linarith) hĀ
    refine ⟨hI0, hint, hI, fun a => (hU a).trans hcomb, hH.trans ?_⟩
    exact mul_le_mul_of_nonneg_left hcomb (by linarith)
  -- the limits of the upper bounds
  have hlimI : ∀ r s : ℝ, 0 < r → r < s →
      Tendsto (fun j => (G.freq c j s - G.freq c j r + C₀ * (s - r)) / κ) atTop
        (𝓝 ((N s - N r + C₀ * (s - r)) / κ)) := fun r s hr hrs =>
    (((crossRadius_freq_tendsto hP (hr.trans hrs)).sub (crossRadius_freq_tendsto hP hr)).add_const
      _).div_const κ
  have hlimE : ∀ s : ℝ, 0 < s →
      Tendsto (fun j => Q / κ * (G.freq c j (2 * s) - G.freq c j s + C₀ * s)) atTop
        (𝓝 (Q / κ * (N (2 * s) - N s + C₀ * s))) := fun s hs =>
    (((crossRadius_freq_tendsto hP (by linarith : 0 < 2 * s)).sub
      (crossRadius_freq_tendsto hP hs)).add_const _).const_mul _
  have hlimV : ∀ r s : ℝ, 0 < r → r < s → Tendsto (fun j =>
      4 * Ca * ((C₀' + 1) * crossRadiusLimitA Λ n c m s) *
        (((G.freq c j s - G.freq c j r + C₀ * (s - r)) / κ +
          Q / κ * (G.freq c j (2 * s) - G.freq c j s + C₀ * s)) + s)) atTop
      (𝓝 (4 * Ca * ((C₀' + 1) * crossRadiusLimitA Λ n c m s) *
        (((N s - N r + C₀ * (s - r)) / κ + Q / κ * (N (2 * s) - N s + C₀ * s)) + s))) :=
    fun r s hr hrs => (((hlimI r s hr hrs).add (hlimE s (hr.trans hrs))).add_const s).const_mul _
  refine ⟨(1 + C₀) / κ, by positivity, B, hB0, ε, r₀, hr₀pos, hεlim, hε0, ?_, ?_, ?_, ?_⟩
  · intro t ht htr
    exact ((hAab t r₀ ht htr hr₀').trans_eq rfl).trans (le_max_left _ _)
  · intro r s hr hrs hsr
    have hs : 0 < s := hr.trans hrs
    have hcv : (fun j => ∫ t in Icc r s, G.crossRadiusEnergy c ρ K j t / t) =
        fun j => ∫ t in r..s, G.crossRadiusEnergy c ρ K j t / t := by
      funext j
      rw [intervalIntegral.integral_of_le hrs.le, integral_Icc_eq_integral_Ioc]
    refine ⟨?_, ?_⟩
    · filter_upwards [key r s hr hrs hsr] with j hj
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hrs.le).1 hj.2.1
    · rw [hcv]
      refine limsup_le_of_eventually_le_tendsto (v := fun j =>
        (G.freq c j s - G.freq c j r + C₀ * (s - r)) / κ)
        ((key r s hr hrs hsr).mono fun j hj => hj.1)
        ((key r s hr hrs hsr).mono fun j hj => hj.2.2.1) (hlimI r s hr hrs) ?_
      have hmax : N s - N r ≤ max (N s - N r) 0 := le_max_left _ _
      have hmax0 : 0 ≤ max (N s - N r) 0 := le_max_right _ _
      have hs1 : s ≤ 1 := hsr.trans hr₀1
      have hss : s ≤ Real.sqrt s := (Real.le_sqrt' hs).2 (by nlinarith)
      have hsq0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
      rw [← mul_add, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hκ.le
      have h1 : C₀ * (s - r) ≤ C₀ * Real.sqrt s :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀
      have h2 : (1 + C₀) * (max (N s - N r) 0 + Real.sqrt s) =
          max (N s - N r) 0 + Real.sqrt s + C₀ * max (N s - N r) 0 + C₀ * Real.sqrt s := by ring
      rw [h2]
      linarith [mul_nonneg hC₀ hmax0]
  · intro r s hr hrs hsr a
    exact limsup_le_of_eventually_le_tendsto
      (Eventually.of_forall fun j => by positivity)
      ((key r s hr hrs hsr).mono fun j hj => hj.2.2.2.1 a) (hlimV r s hr hrs)
      (hLim r s hr hrs hsr).1
  · intro r s hr hrs hsr
    refine limsup_le_of_eventually_le_tendsto
      (Eventually.of_forall fun j => abs_nonneg _)
      ((key r s hr hrs hsr).mono fun j hj => hj.2.2.2.2) ((hlimV r s hr hrs).const_mul _)
      (hLim r s hr hrs hsr).2

/-- **Cross-radius item (b)** from the proved derivative bound (a). -/
theorem crossRadiusIntegrated_holds {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ)
    (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ) :
    crossRadiusIntegrated_statement G n c ρ K m η :=
  crossRadiusIntegrated_of_derivative (crossRadiusDerivative_holds G n c ρ K m η)

end ThermalCrystals.Ground
