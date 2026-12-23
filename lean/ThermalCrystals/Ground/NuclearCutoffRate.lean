module

public import ThermalCrystals.Ground.NuclearCutoffLoss
public import ThermalCrystals.Ground.SpectatorPointInterpolation

/-!
# Removal of the auxiliary hole at the rate `ρ^(1/7)`

The contact of a column at a point `R` and the contact seen through the two-hole mask of width `ρ`
differ by at most `C ρ^(1/7)`, uniformly in the supercell. The part removed by the mask is `O(ρ)` in
`L²` by Hardy's inequality and bounded in `H^(7/4)`, and point values are interpolated between the
two.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground

open Interacting

/-- **Removal of the auxiliary hole.** Let `v` have a hole of radius `r_c` at `c`, and let its
selected point satisfy the regularity bounds with constant `K` near `R`. Then the contact at `R`
exceeds the contact seen through the two-hole mask of width `ρ` by at most `C ρ^(1/7)`. The constant
`C` does not depend on the supercell, the number of spectators, `v`, `c`, `R` or `ρ`. -/
theorem secondElectronDensity_le_cutoff_add (Λ : Lattice) {r₀ r_c K : ℝ}
    (hr₀ : 0 < r₀) (hr_c : 0 < r_c) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1) (c R : Phys)
        (v : ColumnSpace (Λ.supercell l hl) n),
        Transport.ChartFits (Λ.supercell l hl) (2 * r₀) →
        (∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) n,
          ‖v (spectatorPermIndex π p)‖ = ‖v p‖) →
        Transport.HasHole (Λ.supercell l hl) c r_c v →
        OneHoleNuclearFractionalSplitBound (Λ.supercell l hl) hn hr₀ (7 / 4) R K v →
        ∀ ρ : ℝ, 0 < ρ →
          secondElectronDensity (Λ.supercell l hl) hn hr₀ R v ≤
            cutoffSecondElectronDensity (Λ.supercell l hl) hn hr₀ c R ρ l v + C * ρ ^ (1 / 7 : ℝ) := by
  have ht : (3 / 2 : ℝ) < 7 / 4 := by norm_num
  obtain ⟨ρ₀, C_hardy, hρ₀, hC_hardy, hhardy⟩ := nuclearCutoff_loss_le Λ hr₀
  obtain ⟨C_sup, hC_sup, hsup⟩ := spectatorPointValue_supercell_bounded Λ ht
  obtain ⟨C_int, hC_int, hint⟩ := norm_spectatorPointValue_le_rpow_seventh Λ
  have hbox := nuclearBoxConst_pos Λ
  let ρ₁ : ℝ := min (min ρ₀ 1) (r_c / nuclearBoxConst Λ)
  have hρ₁ : 0 < ρ₁ := lt_min (lt_min hρ₀ one_pos) (div_pos hr_c hbox)
  let B : ℝ := C_sup * Real.sqrt K
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * B * (C_int * Real.sqrt (C_hardy * K + K)) + B ^ 2 / ρ₁ ^ (1 / 7 : ℝ),
    by positivity, ?_⟩
  intro l hl n m hn c R v hfit hsym hhole hbound ρ hρ
  obtain ⟨⟨hsum, hsob⟩, hjet⟩ := hbound
  let S := Λ.supercell l hl
  let θ₀ := reducePosition S R
  let f : Cell → ColumnSpace' S m := fun θ =>
    (nuclearChartCutoff S hr₀ R θ : ℂ) • holdOneMoreL2 S hn v θ
  let z := UnitAddTorus.mFourierCoeff f
  have hfull : ‖spectatorPointValue z θ₀‖ ≤ B :=
    (hsup hl z hsum R).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsob) hC_sup)
  have hrpow : 0 < ρ ^ (1 / 7 : ℝ) := by positivity
  rw [add_mul, ← add_assoc]
  rcases le_or_gt ρ ρ₁ with hle | hgt
  · -- small width: the removed part `(1 - J) z` is small at `R`
    have hρ_mem : ρ ∈ Ioc 0 ρ₀ := ⟨hρ, hle.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hρ_one : ρ ≤ 1 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hρ_hole : nuclearBoxConst Λ * ρ ≤ r_c :=
      (le_div_iff₀' hbox).mp (hle.trans (min_le_right _ _))
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    let J := nuclearCutoffMask S m θ₀ (ρ / (l : ℝ))
    let L := ContinuousLinearMap.id ℂ (ColumnSpace' S m) - J
    have hf : MemLp f 2 μcell := memLp_nuclearChartCutoff_holdOneMoreL2_μcell S hn hr₀ R v
    -- the hole at `c` makes the two-hole mask act as the mask at `R` alone
    have hz_ret : UnitAddTorus.mFourierCoeff (fun θ => (nuclearChartCutoff S hr₀ R θ : ℂ) •
        twoHoleSmoothMask S m (reducePosition S c) θ₀ (ρ / (l : ℝ))
          (holdOneMoreL2 S hn v θ)) = fun k => J (z k) := by
      have hmask := (ae_cellMeasure_iff S).mp (twoHoleSmoothMask_eq_nuclearCutoffMask_of_hasHole S hn c θ₀
        (div_pos hρ hl0) (fun _ hdist => mem_radialCoreBall_of_dist_lt_supercell Λ hl c hρ hρ_hole
          hdist) v hhole)
      funext k
      rw [← mFourierCoeff_comp_clm J (hf.integrable one_le_two) k]
      refine integral_congr_ae ?_
      filter_upwards [hmask] with θ hθ
      simp only [f, map_smul]
      rw [hθ]
    have hz_lost : UnitAddTorus.mFourierCoeff (fun θ => L (f θ)) = fun k => L (z k) :=
      funext fun k => mFourierCoeff_comp_clm L (hf.integrable one_le_two) k
    have hL_le (k : Fin 3 → ℤ) : ‖L (z k)‖ ^ 2 ≤ ‖z k‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_id_sub_nuclearCutoffMask_apply_le S m _ _ _) 2
    have hw (k : Fin 3 → ℤ) : 0 ≤ supercellFourierWeight S k ^ (7 / 4 : ℝ) :=
      Real.rpow_nonneg (supercellFourierWeight_pos S k).le _
    have hlost_le (k : Fin 3 → ℤ) : supercellFourierWeight S k ^ (7 / 4 : ℝ) * ‖L (z k)‖ ^ 2 ≤
        supercellFourierWeight S k ^ (7 / 4 : ℝ) * ‖z k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hL_le k) (hw k)
    have hlost_sum : Summable fun k => supercellFourierWeight S k ^ (7 / 4 : ℝ) * ‖L (z k)‖ ^ 2 :=
      hsum.of_nonneg_of_le (fun k => mul_nonneg (hw k) (sq_nonneg _)) hlost_le
    have hlost_sob : supercellSobolevNormSq S (7 / 4) (fun k => L (z k)) ≤ K :=
      (mul_le_mul_of_nonneg_left (hlost_sum.tsum_le_tsum hlost_le hsum) (abs_nonneg _)).trans hsob
    obtain ⟨hlost_l2, hbessel⟩ := physLoc_bessel (fun θ => L (f θ)) (L.comp_memLp' hf)
    rw [hz_lost] at hlost_l2 hbessel
    have hlost_int : S.vol * ∑' k, ‖L (z k)‖ ^ 2 ≤ C_hardy * K * ρ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hbessel (vol_pos S).le).trans ?_
      refine Eq.trans_le ?_ (hhardy hl hn R v hfit hsym hjet ρ hρ_mem)
      rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos S).le, smul_eq_mul]
      simp only [f, L, J, θ₀, map_smul, sub_apply, ContinuousLinearMap.id_apply]
      rfl
    have hlost := hint hl (fun k => L (z k)) (mul_nonneg hC_hardy hK) hρ hρ_one hlost_sum
      hlost_sob hlost_l2 hlost_int R
    have hsplit : spectatorPointValue (fun k => J (z k)) θ₀ =
        spectatorPointValue z θ₀ - spectatorPointValue (fun k => L (z k)) θ₀ := by
      have h1 := summable_spectatorPointValue ht z
        ((summable_supercellFourierWeight_iff S _ z).mp hsum) θ₀
      have h2 := summable_spectatorPointValue ht (fun k => L (z k))
        ((summable_supercellFourierWeight_iff S _ _).mp hlost_sum) θ₀
      unfold spectatorPointValue
      rw [← h1.tsum_sub h2]
      refine tsum_congr fun k => ?_
      rw [← smul_sub]
      simp [L]
    have hκ : ‖spectatorPointValue z θ₀‖ ^ 2 ≤ ‖spectatorPointValue (fun k => J (z k)) θ₀‖ ^ 2 +
        2 * ‖spectatorPointValue z θ₀‖ * ‖spectatorPointValue (fun k => L (z k)) θ₀‖ := by
      rw [hsplit, norm_sub_sq (𝕜 := ℂ)]
      nlinarith [re_inner_le_norm (𝕜 := ℂ) (spectatorPointValue z θ₀)
        (spectatorPointValue (fun k => L (z k)) θ₀),
        sq_nonneg ‖spectatorPointValue (fun k => L (z k)) θ₀‖]
    have hmul : 2 * ‖spectatorPointValue z θ₀‖ * ‖spectatorPointValue (fun k => L (z k)) θ₀‖ ≤
        2 * B * (C_int * Real.sqrt (C_hardy * K + K)) * ρ ^ (1 / 7 : ℝ) := by
      rw [mul_assoc (2 * B)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hfull zero_le_two) hlost (norm_nonneg _)
        (by positivity)
    have hrest : 0 ≤ B ^ 2 / ρ₁ ^ (1 / 7 : ℝ) * ρ ^ (1 / 7 : ℝ) := by positivity
    unfold secondElectronDensity cutoffSecondElectronDensity spectatorPointTrace
    change ‖spectatorPointValue z θ₀‖ ^ 2 ≤ _
    rw [hz_ret]
    linarith
  · -- large width: the contact itself is bounded
    have hone : 1 ≤ ρ ^ (1 / 7 : ℝ) / ρ₁ ^ (1 / 7 : ℝ) :=
      (one_le_div (by positivity)).mpr (Real.rpow_le_rpow hρ₁.le hgt.le (by norm_num))
    have hκ : secondElectronDensity S hn hr₀ R v ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hfull 2
    have hτ := cutoffSecondElectronDensity_nonneg S hn hr₀ c R ρ l v
    have hlow : 0 ≤ 2 * B * (C_int * Real.sqrt (C_hardy * K + K)) * ρ ^ (1 / 7 : ℝ) := by
      positivity
    have hhigh : B ^ 2 ≤ B ^ 2 / ρ₁ ^ (1 / 7 : ℝ) * ρ ^ (1 / 7 : ℝ) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact le_mul_of_one_le_right (sq_nonneg B) hone
    linarith

end ThermalCrystals.Ground
