import ThermalCrystals.Ground.TwoHoleShellRatesWindowPackaging

/-! # Shell rates, final assembly, part B: shell rates of one lower radial mode `J_d`, `u_d`. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground.ShellRates

/-- **Rates of one lower mode.** The input rate `-ε` through order `2k+1`, and rate
`3/4 - ε/2` through order `k+2` after removing the value at the origin from order `0`
(base rate `3/2` up to order `d+3`, `(GN')` above it), on windows up to `r₀/2`. -/
theorem mode_rates (k d : ℕ) (hdk : d < k) {ε r₀ : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hr₀ : 0 < r₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (J : List (Fin (2 * d + 3)) → EuclideanSpace ℝ (Fin (2 * d + 3)) → H)
      (u : ℕ → ℝ → H) (B : ℝ), 0 ≤ B →
      IsHilbertSobolevJetOn (ball 0 r₀) (d + 3) J →
      localJetNormSq (ball 0 r₀) J (d + 3) ≤ B ^ 2 →
      (∀ᵐ X ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (2 * d + 3))) r₀)),
        J [] X = u 0 (Real.log ‖X‖)) →
      (∀ j < 2 * k + 1, HasLogShellDerivativeOn (Iio (Real.log r₀)) (u j) (u (j + 1))) →
      (∀ j ≤ 2 * k + 1, ∀ t : ℝ, 0 < t → t ≤ r₀ / 2 →
        MemLp (fun X : EuclideanSpace ℝ (Fin (2 * d + 3)) => u j (Real.log ‖X‖)) 2
          (volume.restrict {X | t / 2 ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * t}) ∧
        t ^ (-(2 * (d : ℝ) + 3)) *
            (∫ X in {X : EuclideanSpace ℝ (Fin (2 * d + 3)) | t / 2 ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * t},
              ‖u j (Real.log ‖X‖)‖ ^ 2) ≤ (B * t ^ (-ε)) ^ 2) →
      (∀ j ≤ 2 * k + 1, WinRate (u j) (r₀ / 2) (C * B) (-ε)) ∧
      (∀ j ≤ k + 2, WinRate (fun s => u j s - (if j = 0 then hilbertRep (J []) 0 else 0))
        (r₀ / 2) (C * B) (3 / 4 - ε / 2)) := by
  have hr4 : 0 < r₀ / 4 := by positivity
  have hr2 : 0 < r₀ / 2 := by positivity
  have e22 : 2 * (r₀ / 2) = r₀ := by ring
  obtain ⟨Cs, hCs, hs⟩ := shell_rate.{u} (2 * d + 3) (by omega)
  obtain ⟨Cc, hCc, hcore⟩ := core_rates.{u} d hr₀
  obtain ⟨Cr, hCr, hrep⟩ := rep_zero_bound.{u} d hr₀
  obtain ⟨Ce, hCe, hext⟩ := WinRate.extend (α := 3 / 2) (β := -ε) (T := r₀ / 2) hr4
  obtain ⟨Ce2, hCe2, hext2⟩ := WinRate.extend (α := 3 / 4 - ε / 2) (β := -ε) (T := r₀ / 2) hr4
  obtain ⟨Cw, hCw, hweak⟩ := WinRate.weaken (α := 3 / 2) (α' := 3 / 4 - ε / 2) (T := r₀ / 2)
    (by linarith)
  obtain ⟨Cg, hCg, hgn⟩ : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] (F : ℕ → ℝ → H) (A : ℝ), 0 ≤ A →
      (∀ j < 2 * k + 1, HasLogShellDerivativeOn (Iio (Real.log r₀)) (F j) (F (j + 1))) →
      (∀ j ≤ 2 * k + 1, WinRate (F j) (r₀ / 2) A (-ε)) →
      WinRate (F (d + 3)) (r₀ / 2) A (3 / 2) →
      ∀ j, d + 3 < j → j ≤ k + 2 → WinRate (F j) (r₀ / 4) (Cg * A) (3 / 4 - ε / 2) := by
    by_cases hd : d + 2 ≤ k
    · obtain ⟨Cg, hCg, h⟩ := gn_upgrade.{u} k d hd hε.le hε' hr4
      have e4 : 4 * (r₀ / 4) = r₀ := by ring
      have e2 : 2 * (r₀ / 4) = r₀ / 2 := by ring
      refine ⟨Cg, hCg, fun H _ _ _ F A hA h1 h2 h3 j hj1 hj2 => ?_⟩
      exact h H F A hA (by rw [e4]; exact h1) (by rw [e2]; exact h2) (by rw [e2]; exact h3)
        j hj1.le hj2
    · exact ⟨0, le_rfl, fun H _ _ _ F A _ _ _ _ j hj1 hj2 => absurd (by omega) hd⟩
  -- coefficients
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ, K = 2 * (Real.sqrt Cs +
      Real.sqrt (2 * Real.log 2) * (r₀ / 2) ^ ε * Real.sqrt Cr) := ⟨_, rfl⟩
  have hX0 : 0 ≤ Real.sqrt (2 * Real.log 2) * (r₀ / 2) ^ ε := by positivity
  have hsCs : 0 ≤ Real.sqrt Cs := Real.sqrt_nonneg _
  have hsCc : 0 ≤ Real.sqrt Cc := Real.sqrt_nonneg _
  have hsCr : 0 ≤ Real.sqrt Cr := Real.sqrt_nonneg _
  have hK₁s : Real.sqrt Cs ≤ K₁ := by
    rw [hK₁]; nlinarith [mul_nonneg hX0 hsCr]
  have hK₁0 : 0 ≤ K₁ := hsCs.trans hK₁s
  obtain ⟨Kb, hKb⟩ : ∃ K : ℝ, K = K₁ + Real.sqrt Cs * Real.sqrt Cc := ⟨_, rfl⟩
  have hKb1 : K₁ ≤ Kb := by rw [hKb]; nlinarith [mul_nonneg hsCs hsCc]
  have hKb2 : Real.sqrt Cs * Real.sqrt Cc ≤ Kb := by rw [hKb]; linarith
  have hKb0 : 0 ≤ Kb := hK₁0.trans hKb1
  have hA2 : Kb ≤ Ce * Kb := le_mul_of_one_le_left hKb0 hCe
  have hA20 : 0 ≤ Ce * Kb := hKb0.trans hA2
  have hA3 : Ce * Kb ≤ (Cg + 1) * (Ce * Kb) := le_mul_of_one_le_left hA20 (by linarith)
  have hA4 : (Cg + 1) * (Ce * Kb) ≤ Ce2 * ((Cg + 1) * (Ce * Kb)) :=
    le_mul_of_one_le_left (hA20.trans hA3) hCe2
  have hA5 : Ce * Kb ≤ Cw * (Ce * Kb) := le_mul_of_one_le_left hA20 hCw
  refine ⟨Cw * (Ce * Kb) + Ce2 * ((Cg + 1) * (Ce * Kb)), by positivity, ?_⟩
  intro H _ _ _ _ _ J u B hB hJ hJn hJu hw hsh
  have mB : ∀ a b : ℝ, a ≤ b → a * B ≤ b * B := fun a b h => mul_le_mul_of_nonneg_right h hB
  set c := hilbertRep (J []) 0 with hc_def
  -- input rates
  have hin : ∀ j ≤ 2 * k + 1, WinRate (u j) (r₀ / 2) (Real.sqrt Cs * B) (-ε) := by
    intro j hj
    refine hs H (u j) (r₀ / 2) B (-ε) hB (fun t ht htT => ?_)
    obtain ⟨m, b⟩ := hsh j hj t ht htT
    refine ⟨m, ?_⟩
    have e : ((2 * d + 3 : ℕ) : ℝ) = 2 * (d : ℝ) + 3 := by push_cast; ring
    rw [e]; exact b
  -- norm of the origin value
  have hcn : ‖c‖ ≤ Real.sqrt Cr * B := by
    have h1 := hrep H J hJ
    have h2 : ‖c‖ ^ 2 ≤ (Real.sqrt Cr * B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hCr]; exact h1.trans (mul_le_mul_of_nonneg_left hJn hCr)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
  -- rate `-ε` after removing the constant
  have hinc : ∀ j ≤ 2 * k + 1, WinRate (fun s => u j s - (if j = 0 then c else 0)) (r₀ / 2)
      (K₁ * B) (-ε) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have hcr := const_rate (-c) hr2 hε.le
      have hsum := (hin 0 hj).add (by positivity) (by positivity) hcr
      have e : (fun s => u 0 s - (if (0 : ℕ) = 0 then c else 0)) = u 0 + fun _ => -c := by
        funext s; simp [sub_eq_add_neg]
      rw [e]
      refine hsum.mono le_rfl ?_ (by positivity)
      rw [norm_neg]
      have h1 := mul_le_mul_of_nonneg_left hcn hX0
      have h2 : K₁ * B = 2 * (Real.sqrt Cs * B +
          Real.sqrt (2 * Real.log 2) * (r₀ / 2) ^ ε * (Real.sqrt Cr * B)) := by
        rw [hK₁]; ring
      rw [h2]; linarith
    · have e : (fun s => u j s - (if j = 0 then c else 0)) = u j := by funext s; simp [hj0]
      rw [e]
      exact (hin j hj).mono le_rfl (mB _ _ hK₁s) (by positivity)
  -- base rate `3/2` on windows up to `r₀/4`
  have hbase4 : ∀ j ≤ d + 3, WinRate (fun s => u j s - (if j = 0 then c else 0)) (r₀ / 4)
      (Real.sqrt Cs * (Real.sqrt Cc * B)) (3 / 2) := by
    intro j hj
    have hc := hcore H J u B hJ hJn hJu (fun j hj' => hw j (by omega))
      (fun j hj' a ha => by
        have := (hin j (by omega)).memLp_Ioo hr2 a
        rwa [e22] at this)
      (fun j hj' t ht htT => (hsh j (by omega) t ht (by linarith)).1)
    refine hs H _ (r₀ / 4) (Real.sqrt Cc * B) (3 / 2) (by positivity)
      (fun t ht htT => ⟨?_, ?_⟩)
    · have hm := (hsh j (by omega) t ht (by linarith)).1
      have : IsFiniteMeasure (volume.restrict
          {X : EuclideanSpace ℝ (Fin (2 * d + 3)) | t / 2 ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * t}) :=
        isFiniteMeasure_restrict.2 (ne_of_lt (lt_of_le_of_lt
          (measure_mono (fun X hX => mem_closedBall_zero_iff.2 hX.2)) measure_closedBall_lt_top))
      exact hm.sub (memLp_const _)
    · have hb := hc j hj t ht htT
      refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) (le_of_eq ?_)
      have e1 : t ^ (2 * (d + 3)) = t ^ ((2 * (d : ℝ) + 3) + 3) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      have e2 : t ^ (-((2 * d + 3 : ℕ) : ℝ)) * t ^ ((2 * (d : ℝ) + 3) + 3) = t ^ (3 : ℝ) := by
        rw [← Real.rpow_add ht]; congr 1; push_cast; ring
      have e3 : (t ^ (3 / 2 : ℝ)) ^ 2 = t ^ (3 : ℝ) := by rw [rpow_sq ht]; norm_num
      rw [mul_pow, mul_pow, Real.sq_sqrt hCc, e3, e1, ← e2]
      ring
  -- base rate `3/2` on windows up to `r₀/2`
  have hbase : ∀ j ≤ d + 3, WinRate (fun s => u j s - (if j = 0 then c else 0)) (r₀ / 2)
      (Ce * (Kb * B)) (3 / 2) := by
    intro j hj
    exact hext H _ (Kb * B) (by positivity)
      ((hbase4 j hj).mono le_rfl ((le_of_eq (by ring)).trans (mB _ _ hKb2)) (by positivity))
      ((hinc j (by omega)).mono le_rfl (mB _ _ hKb1) (by positivity))
  -- `(GN')` rate above `d+3`
  have hgnj : ∀ j, d + 3 < j → j ≤ k + 2 →
      WinRate (u j) (r₀ / 2) (Ce2 * ((Cg + 1) * (Ce * Kb) * B)) (3 / 4 - ε / 2) := by
    intro j hj1 hj2
    have hinA : ∀ j ≤ 2 * k + 1, WinRate (u j) (r₀ / 2) (Ce * (Kb * B)) (-ε) := fun j hj =>
      (hin j hj).mono le_rfl ((mB _ _ ((hK₁s.trans hKb1).trans hA2)).trans
        (le_of_eq (by ring))) (by positivity)
    have hd3 : WinRate (u (d + 3)) (r₀ / 2) (Ce * (Kb * B)) (3 / 2) := by
      have := hbase (d + 3) le_rfl
      have e : (fun s => u (d + 3) s - (if d + 3 = 0 then c else 0)) = u (d + 3) := by
        funext s; simp
      rwa [e] at this
    have h4 := hgn H u (Ce * (Kb * B)) (by positivity) hw hinA hd3 j hj1 hj2
    refine hext2 H (u j) ((Cg + 1) * (Ce * Kb) * B) (by positivity)
      (h4.mono le_rfl ?_ (by positivity)) ((hin j (by omega)).mono le_rfl ?_ (by positivity))
    · calc Cg * (Ce * (Kb * B)) = Cg * (Ce * Kb) * B := by ring
        _ ≤ (Cg + 1) * (Ce * Kb) * B := mB _ _ (by nlinarith)
    · exact mB _ _ ((((hK₁s.trans hKb1).trans hA2)).trans hA3)
  refine ⟨fun j hj => (hin j hj).mono le_rfl (mB _ _ ?_) (by positivity), fun j hj => ?_⟩
  · have := ((hK₁s.trans hKb1).trans hA2).trans hA5
    have : 0 ≤ Ce2 * ((Cg + 1) * (Ce * Kb)) := by positivity
    linarith
  by_cases hjd : j ≤ d + 3
  · refine (hweak H _ (Ce * Kb * B) (by positivity)
      ((hbase j hjd).mono le_rfl (le_of_eq (by ring)) (by positivity))).mono le_rfl ?_
      (by positivity)
    calc Cw * (Ce * Kb * B) = Cw * (Ce * Kb) * B := by ring
      _ ≤ _ := mB _ _ (by have : 0 ≤ Ce2 * ((Cg + 1) * (Ce * Kb)) := by positivity
                          linarith)
  · have hj0 : j ≠ 0 := by omega
    have e : (fun s => u j s - (if j = 0 then c else 0)) = u j := by funext s; simp [hj0]
    rw [e]
    refine (hgnj j (by omega) hj).mono le_rfl ?_ (by positivity)
    calc Ce2 * ((Cg + 1) * (Ce * Kb) * B) = Ce2 * ((Cg + 1) * (Ce * Kb)) * B := by ring
      _ ≤ _ := mB _ _ (by have : 0 ≤ Cw * (Ce * Kb) := by positivity
                          linarith)

end ThermalCrystals.Ground.ShellRates
