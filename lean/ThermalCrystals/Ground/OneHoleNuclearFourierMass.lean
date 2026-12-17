import ThermalCrystals.Ground.OneHoleNuclearFourierShell
import ThermalCrystals.Ground.TwoTagCount
import ThermalCrystals.WeightedShellMoment

/-! # Polynomially weighted shell mass at the selected nuclear cutoff

Bessel uses probability-normalized modes. Multiplication by the physical
volume converts to the very cell measure used by the selected chart. The
count pays for the full selection multiplicity before summing the gates.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary TaggedHessian RadialCountGate
open private oneHoleNuclear_count_integrable from ThermalCrystals.Ground.OneHoleNuclearTraceInputs

variable {S : Lattice} {n m : ℕ}

private theorem selected_cutoff_modes_mass (hn : n = m + 1) {r₀ b : ℝ} (hr₀ : 0 < r₀)
    (hb : 2 * r₀ ≤ b) (y : Phys) (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖) (I : Finset (Fin 3 → ℤ)) :
    S.vol * (∑ i ∈ I, ‖oneHoleNuclear_selectedModes S hn hr₀ y v i‖ ^ 2) ≤
      ∫ p, (1 + taggedCount (radialCoreBall S y b) p.2.2) ^ 2 * ‖v p‖ ^ 2
        ∂columnMeasure S n := by
  let U := radialCoreBall S y b
  let f (θ : Cell) := (s3aNuclearCutoff S hr₀ y θ : ℂ) • singleSelection S hn v θ
  let W := nuclearRestCountMul S m y b
  have hu : MeasurableSet U := measurableSet_radialCoreBall S y b
  have hv : 0 ≤ S.vol := abs_nonneg _
  have hmem : MemLp f 2 μcell := memLp_s3aCutoff_singleSelection_μcell S hn hr₀ y v
  obtain ⟨hs, he⟩ := physLoc_bessel f hmem
  have hi : Integrable (fun θ => ‖f θ‖ ^ 2) (cellMeasure S) := by
    rw [cellMeasure]
    have hf : Integrable (fun θ => ‖f θ‖ ^ 2) μcell := hmem.integrable_norm_pow (by norm_num)
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hc := oneHoleNuclear_count_integrable v hu 2
  have h0 : 0 ≤ ∫ p, (1 + taggedCount U p.2.2) ^ 2 * ‖v p‖ ^ 2 ∂columnMeasure S n :=
    integral_nonneg fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ S.vol * (∫ θ, ‖f θ‖ ^ 2 ∂μcell) :=
      mul_le_mul_of_nonneg_left ((hs.sum_le_tsum I (fun _ _ => sq_nonneg _)).trans he) hv
    _ = ∫ θ, ‖f θ‖ ^ 2 ∂cellMeasure S := by
      rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal hv, smul_eq_mul]
    _ ≤ _ := by
      apply (ENNReal.ofReal_le_ofReal_iff h0).mp
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hc (ae_of_all _ fun _ =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      refine le_trans (b := ∫⁻ θ in U, ‖W (singleSelection S hn v θ)‖ₑ ^ 2 ∂cellMeasure S) ?_ ?_
      · rw [← lintegral_indicator hu]
        refine lintegral_mono fun θ => ?_
        by_cases hθ : θ ∈ U
        · rw [indicator_of_mem hθ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have hw := norm_nuclearRestCountInvMul_le S m y b (W (singleSelection S hn v θ))
          rw [show nuclearRestCountInvMul S m y b (W (singleSelection S hn v θ)) =
            singleSelection S hn v θ from nuclearRestCountInvMul_comp_mul S m y b _] at hw
          simp only [f, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (abs_s3aNuclearCutoff_le_one S hr₀ y θ)).trans hw
        · have hoff : θ ∉ radialCoreBall S y (2 * r₀) :=
            fun h => hθ (Set.image_mono (Metric.closedBall_subset_closedBall hb) h)
          have hzero : f θ = 0 := by
            unfold f
            rw [s3aNuclearCutoff_eq_zero_of_notMem S hr₀ y hoff, Complex.ofReal_zero, zero_smul]
          simp only [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero,
            Set.indicator_of_notMem hθ, le_refl]
      · change (∫⁻ θ in radialCoreBall S y b,
          ‖nuclearRestCountMul S m y b (singleSelection S hn v θ)‖ₑ ^ 2 ∂cellMeasure S) ≤ _
        rw [oneHoleNuclear_chart_mass_eq_count_sq S hn y b v hsym]
        refine lintegral_mono fun q => ?_
        have hn0 := LocalBudget.taggedCount_nonneg U q.2.2
        change ENNReal.ofReal (taggedCount U q.2.2) ^ 2 * ‖v q‖ₑ ^ 2 ≤
          ENNReal.ofReal ((1 + taggedCount U q.2.2) ^ 2 * ‖v q‖ ^ 2)
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (add_nonneg zero_le_one hn0),
          ENNReal.ofReal_pow (norm_nonneg (v q)), ofReal_norm]
        exact mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith :
          taggedCount U q.2.2 ≤ 1 + taggedCount U q.2.2)) _) le_rfl

private theorem shellColumn_symm (χ : C(Cell, ℝ)) (s : ℝ) (j : ℕ) (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖) (π : Equiv.Perm (Fin n)) :
    ∀ᵐ p ∂columnMeasure S n,
      ‖oneHoleNuclear_shellColumn χ s j v (spectatorPermIndex π p)‖ =
        ‖oneHoleNuclear_shellColumn χ s j v p‖ := by
  have h := oneHoleNuclear_shellColumn_ae χ s j v
  filter_upwards [h, (measurePreserving_spectatorPermIndex S π).quasiMeasurePreserving.ae h,
    hsym π] with p hp hπ hv
  have hsum : (∑ i, χ ((spectatorPermIndex π p).2.2 i).1) =
      ∑ i, χ (p.2.2 i).1 := Equiv.sum_comp π (fun i => χ (p.2.2 i).1)
  rw [hπ, hp, hsum, norm_mul, norm_mul, hv]

/-- Any fixed polynomial shell price on the selected mass is paid by
one translated moment. The exponent increases by two, independent of
the shell family, number of modes and particle number. -/
theorem oneHoleNuclear_fourier_shell_mass (hn : n = m + 1) {r₀ b : ℝ} (hr₀ : 0 < r₀)
    (hb : 0 < b) (hr : 2 * r₀ ≤ b) (hfit : 2 * b < greenInjectivityRadius S)
    (y : Phys) (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (d : ℕ) (F : Finset ℕ) (I : Finset (Fin 3 → ℤ)) :
    let χ := (physicalCountProfile S y hb).val
    (∑ j ∈ F, weightedShellCap j ^ d * (S.vol * ∑ i ∈ I,
      ‖oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ s j v) i‖ ^ 2)) ≤
      (5 * 16 ^ d) * ∫ p, (1 + taggedCount (countWindow S y b) p.2.2) ^ (d + 2) *
        ‖v p‖ ^ 2 ∂columnMeasure S n := by
  intro χ
  let U := countWindow S y b
  let w j := oneHoleNuclear_shellColumn χ s j v
  let N (p : ColumnIndex n) := taggedCount U p.2.2
  let f (j : ℕ) (p : ColumnIndex n) :=
    weightedShellCap j ^ d * ((1 + N p) ^ 2 * ‖w j p‖ ^ 2)
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  have hi j : Integrable (f j) (columnMeasure S n) :=
    (oneHoleNuclear_count_integrable (w j) hU 2).const_mul _
  calc
    _ ≤ ∑ j ∈ F, ∫ p, f j p ∂columnMeasure S n := by
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [f]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (selected_cutoff_modes_mass hn hr₀ (by linarith : 2 * r₀ ≤ 2 * b)
          y (w j) (shellColumn_symm χ s j v hsym) I)
        (pow_nonneg (zero_le_one.trans (weightedShellCap_one_le j)) _)
    _ ≤ _ := by
      rw [← integral_finsetSum F fun j _ => hi j, ← integral_const_mul]
      apply integral_mono_ae (integrable_finsetSum F fun j _ => hi j)
        ((oneHoleNuclear_count_integrable v hU (d + 2)).const_mul _)
      filter_upwards [ae_all_iff.mpr fun j => oneHoleNuclear_shellColumn_ae χ s j v] with p hp
      let t := ∑ i, χ (p.2.2 i).1
      have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => (countProfile_le_window S y hb hfit _).1.1
      have hle : t ≤ N p := by
        unfold N
        rw [taggedCount_eq_sum]
        exact Finset.sum_le_sum fun i _ => (countProfile_le_window S y hb hfit _).2
      have hN := ht.trans hle
      have hgate : (∑ j ∈ F, weightedShellCap j ^ d * shellGate j (s + t) ^ 2) ≤
          5 * 16 ^ d * (1 + N p) ^ d := by
        refine (dyadic_shell_price_sum (add_nonneg hs.1 ht) d F).trans ?_
        have hpow := pow_le_pow_left₀ (by linarith [hs.1] : 0 ≤ 1 + (s + t))
          (by linarith [hs.2] : 1 + (s + t) ≤ 2 * (1 + N p)) d
        refine (mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ) ≤ 5 * 8 ^ d)).trans_eq ?_
        rw [mul_pow, show (16:ℝ) = 8 * 2 by norm_num, mul_pow]
        ring
      calc
        _ = (∑ j ∈ F, weightedShellCap j ^ d * shellGate j (s + t) ^ 2) *
            ((1 + N p) ^ 2 * ‖v p‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hw : w j p = (shellGate j (s + t) : ℂ) * v p := hp j
          dsimp only [f]
          rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        _ ≤ 5 * 16 ^ d * (1 + N p) ^ d * ((1 + N p) ^ 2 * ‖v p‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hgate (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = 5 * 16 ^ d * ((1 + N p) ^ (d + 2) * ‖v p‖ ^ 2) := by rw [pow_add]; ring

end ThermalCrystals.Ground
