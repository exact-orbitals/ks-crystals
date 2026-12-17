import ThermalCrystals.PassageShift

/-!
# A common shift for finite-exponent Bloch potentials

Between the Kato threshold
and the potential exponent choose `3/2 < s < p`. The subcritical cell Sobolev
estimate controls the square of an H¹ test in the conjugate exponent of `s`.
The pointwise inequality `a ≤ R + δ a^(p/s)` gives an infinitesimal form
bound uniform on the *whole* Lᵖ ball, including all grid and limit potentials.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace ThermalCrystals.Passage

private theorem eh_nonneg (f : Cell → ℂ) : 0 ≤ cellEnergy f :=
  tsum_nonneg fun _ => by positivity

private theorem linear_le_small_power {t δ : ℝ} (ht : 1 < t) (hδ : 0 < δ) :
    ∃ R > (0 : ℝ), ∀ a ≥ (0 : ℝ), a ≤ R + δ * a ^ t := by
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr ht)) (1 / δ)
  refine ⟨max 1 N, zero_lt_one.trans_le (le_max_left _ _), fun a ha => ?_⟩
  by_cases h : a ≤ max 1 N
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg hδ.le (Real.rpow_nonneg ha _)))
  have hpos : 0 < a := (zero_lt_one.trans_le (le_max_left _ _)).trans (lt_of_not_ge h)
  have hh := (div_le_iff₀ hδ).mp (hN a ((le_max_right _ _).trans (le_of_not_ge h)))
  have he : a ^ t = a ^ (t - 1) * a := by rw [← Real.rpow_add_one hpos.ne']; ring_nf
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right hh ha, le_max_left (1:ℝ) N]

private theorem cell_sobolev_exact_radius (u : ℝ) (hu : 2 < u) (hu6 : u < 6) :
    ∃ K > (0 : ℝ), ∀ f : Cell → ℂ, MemH1 f →
      eLpNorm f (ENNReal.ofReal u) μcell ≤ ENNReal.ofReal (K * Real.sqrt (cellEnergy f)) := by
  obtain ⟨K, hK, hb⟩ := SubcriticalCell.uniform_eLpNorm_le_mul u hu hu6
  refine ⟨K, hK, fun f hf => ?_⟩
  let z := Real.sqrt (cellEnergy f)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z ^ 2 = cellEnergy f := Real.sq_sqrt (eh_nonneg f)
  have hall (d : ℝ) (hd : 0 < d) : eLpNorm f (ENNReal.ofReal u) μcell ≤ ENNReal.ofReal (K*(z+d)) := by
    apply hb (z+d) (by positivity) f hf
    change cellEnergy f ≤ _
    rw [← hz2]
    gcongr
    linarith
  have hmem : MemLp f (ENNReal.ofReal u) μcell := (hall 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_lpNorm hmem]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_pos_le_add
  intro d hd
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hall (d/K) (by positivity))
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ K*(z+d/K)), toReal_eLpNorm, mul_add,
    mul_div_cancel₀ _ hK.ne'] at this
  exact this

private theorem power_pair_bound {s d t W K : ℝ} (hs : 0 < s) (hd : 0 < d)
    (ht : 0 < t) (hsd : s.HolderConjugate d) (hW : 0 ≤ W) (hK : 0 ≤ K)
    {v : Cell → ℝ} {f : Cell → ℂ} (hv : MemLp v (ENNReal.ofReal (s*t)) μcell)
    (hf : MemH1 f) (hvW : eLpNorm v (ENNReal.ofReal (s*t)) μcell ≤ ENNReal.ofReal W)
    (hfK : eLpNorm f (ENNReal.ofReal (2*d)) μcell ≤ ENNReal.ofReal (K * Real.sqrt (cellEnergy f))) :
    Integrable (fun x => ‖v x‖ ^ t * ‖f x‖ ^ 2) μcell ∧
    (∫ x, ‖v x‖ ^ t * ‖f x‖ ^ 2 ∂μcell) ≤ (W ^ t * K ^ 2) * cellEnergy f := by
  let A (x : Cell) := ‖v x‖ ^ t
  let B (x : Cell) := ‖f x‖ ^ (2 : ℕ)
  have hA : eLpNorm A (ENNReal.ofReal s) μcell ≤ ENNReal.ofReal (W ^ t) := by
    dsimp only [A]
    rw [eLpNorm_norm_rpow v hv.aestronglyMeasurable ht, ← ENNReal.ofReal_mul hs.le,
      ← ENNReal.ofReal_rpow_of_nonneg hW ht.le]
    exact ENNReal.rpow_le_rpow hvW ht.le
  have hB : eLpNorm B (ENNReal.ofReal d) μcell ≤ ENNReal.ofReal ((K*Real.sqrt (cellEnergy f))^2) := by
    dsimp [B]
    simp_rw [← Real.rpow_two]
    rw [eLpNorm_norm_rpow f hf.1.aestronglyMeasurable (by norm_num : (0:ℝ) < 2),
      ← ENNReal.ofReal_mul hd.le, mul_comm d 2,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ) ≤ 2)]
    exact ENNReal.rpow_le_rpow hfK (by norm_num)
  let : ENNReal.HolderConjugate (ENNReal.ofReal s) (ENNReal.ofReal d) := hsd.ennrealOfReal
  have he : eLpNorm (A • B) 1 μcell ≤ ENNReal.ofReal ((W^t * K^2) * cellEnergy f) := by
    refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := ENNReal.ofReal s)
      (q := ENNReal.ofReal d) zero_lt_one).trans ((mul_le_mul' hA hB).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hW _), mul_pow, Real.sq_sqrt (eh_nonneg f), mul_assoc]
  have hi : Integrable (A • B) μcell := memLp_one_iff_integrable.mp (he.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  have hH := eh_nonneg f
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hi.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (W^t*K^2)*cellEnergy f)] at hreal
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, A, B, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))] using hreal

/-- Uniform infinitesimal form bound on a ball of finite-exponent potentials.
The form domain is the original Fourier H¹ space for every such potential. -/
theorem lp_ball_infinitesimal {p W : ℝ} (hp : 3 / 2 < p) (hW : 0 ≤ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > (0 : ℝ), ∀ v : Cell → ℝ, eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      ∀ f : Cell → ℂ, MemH1 f → FormDom v f ∧
        (∫ x, |v x| * ‖f x‖ ^ 2 ∂μcell) ≤
          ε * cellEnergy f + R * (∫ x, ‖f x‖ ^ 2 ∂μcell) := by
  let s := (p + 3/2) / 2
  let d := Real.conjExponent s
  let t := p / s
  have hs : 3/2 < s := by dsimp [s]; linarith
  have hs1 : 1 < s := by linarith
  have hs0 : 0 < s := by linarith
  have ht : 1 < t := (one_lt_div hs0).mpr (by dsimp [s]; linarith)
  have hst : s*t = p := mul_div_cancel₀ _ hs0.ne'
  have hsd : s.HolderConjugate d := Real.HolderConjugate.conjExponent hs1
  have hd : 1 < d := (Real.holderConjugate_iff.mp hsd.symm).1
  have hd3 : d < 3 := (div_lt_iff₀ (sub_pos.mpr hs1)).mpr (by linarith)
  obtain ⟨K,hK,hfK⟩ := cell_sobolev_exact_radius (2*d) (by linarith) (by linarith)
  let B := W^t * K^2
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hW _) (sq_nonneg _)
  let δ := ε / (B+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall : δ*B ≤ ε := by
    have hh : δ*(B+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨R,hR,hlin⟩ := linear_le_small_power ht hδ
  refine ⟨R, hR, fun v hvW f hf => ?_⟩
  have hv : MemLp v (ENNReal.ofReal p) μcell := hvW.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hi, hpow⟩ := power_pair_bound hs0 (by linarith : 0 < d) (by linarith : 0 < t)
    hsd hW hK.le (hst ▸ hv) hf (hst ▸ hvW) (hfK f hf)
  have hi₂ : Integrable (fun x => ‖f x‖^2) μcell := hf.1.integrable_norm_pow (p := 2) (by decide)
  have hM := (hi₂.const_mul R).add (hi.const_mul δ)
  have hpoint (x : Cell) : |v x| * ‖f x‖^2 ≤
      R * ‖f x‖^2 + δ * (‖v x‖^t * ‖f x‖^2) := by
    have hh := mul_le_mul_of_nonneg_right (hlin ‖v x‖ (norm_nonneg _)) (sq_nonneg ‖f x‖)
    simpa only [add_mul, mul_assoc, Real.norm_eq_abs] using hh
  have hfabs : Integrable (fun x => |v x| * ‖f x‖^2) μcell := by
    apply hM.mono' (hv.aestronglyMeasurable.norm.mul (hf.1.aestronglyMeasurable.norm.pow _))
    filter_upwards with x
    change ‖|v x| * ‖f x‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact hpoint x
  refine ⟨⟨hf,hfabs⟩, ?_⟩
  have hI := integral_mono hfabs hM hpoint
  simp only [Pi.add_apply] at hI
  rw [integral_add (hi₂.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul] at hI
  have habsorb := mul_le_mul_of_nonneg_right hsmall (eh_nonneg f)
  change _ ≤ B * cellEnergy f at hpow
  nlinarith only [hI, mul_le_mul_of_nonneg_left hpow hδ.le, habsorb]

/-- The lattice coercivity margin, shift and H¹ domain work at every
quasi-momentum and for *all* potentials in the given Lᵖ ball, including the
diagonal grid subsequence and the potential extracted from its residuals. -/
theorem lp_ball_common_shift (L : Lattice) {p W : ℝ} (hp : 3 / 2 < p) (hW : 0 ≤ W) :
    ∃ S > (0 : ℝ), ∀ v : Cell → ℝ, eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f → FormDom v f ∧
        kinCoercConst L / 2 * cellEnergy f + (inner2 f f).re ≤
          (form L v κ f f).re + S * (inner2 f f).re := by
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  obtain ⟨R,hR,hpot⟩ := lp_ball_infinitesimal hp hW (half_pos hc)
  refine ⟨7*c+R+1, by positivity, fun v hvW κ hκ f hf => ?_⟩
  obtain ⟨hdom, hb⟩ := hpot v hvW f hf
  have hv : MemLp v (ENNReal.ofReal p) μcell := hvW.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hi, he⟩ := Uniqueness.form_self_re L v κ hv.aestronglyMeasurable hdom
  have hlow := integral_mono_ae hdom.2.neg hi (.of_forall fun x => by
    change -(|v x| * ‖f x‖^2) ≤ v x*‖f x‖^2
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le _) (sq_nonneg _))
  change (∫ x, -(|v x| * ‖f x‖^2) ∂μcell) ≤ _ at hlow
  rw [integral_neg] at hlow
  refine ⟨hdom, ?_⟩
  have hfree := Uniqueness.kinetic_h1_coercive L hκ hf
  change c * cellEnergy f ≤ (kinForm L κ f f).re + 7*c * (∫ x, ‖f x‖^2 ∂μcell) at hfree
  rw [Uniqueness.inner2_self_re hf.1, he]
  change c/2 * cellEnergy f + _ ≤ _ + (7*c+R+1)*_
  linarith

end ThermalCrystals.Passage
