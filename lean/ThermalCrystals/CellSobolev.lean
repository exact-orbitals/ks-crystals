module

public import ThermalCrystals.H1Embedding
public import ThermalCrystals.FourierCoefficients

/-!
# Subcritical Sobolev bounds on the three-dimensional cell

Group Fourier modes by dyadic shells of the inhomogeneous ℓ¹ radius. A shell of
radius R has O(R³) frequencies and Fourier H¹ weight at least R²/4. Parseval
and Cauchy–Schwarz therefore bound its L² norm by O(R⁻¹) and its uniform norm
by O(√R) on each H¹ ball. Interpolation gives the summable shell bound
O(R^(1/2 - 3/q)) for every 2 < q < 6. Convergence in measure of the Fourier
partial sums transfers the finite-polynomial estimate to the original function.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.SubcriticalCell

local notation "Modes" => Fin 3 → ℤ
/-- One plus the sum of the absolute values of the components of a frequency. -/
private def rad (n : Modes) : ℕ := 1 + ∑ i, (n i).natAbs
/-- The dyadic shell that contains a frequency. -/
private def level (n : Modes) : ℕ := Nat.log 2 (rad n)
private theorem rad_pos (n : Modes) : 0 < rad n := by simp [rad]
private theorem rad_bounds (n : Modes) :
    2^(level n) ≤ rad n ∧ rad n < 2^(level n + 1) :=
  ⟨Nat.pow_log_le_self 2 (rad_pos n).ne', Nat.lt_pow_succ_log_self (by decide) _⟩

private theorem w_lower (n : Modes) : ((2 : ℝ)^level n)^2 ≤ 4 * modeWeight n := by
  have h : (2 : ℝ)^level n ≤ (rad n : ℝ) := by exact_mod_cast (rad_bounds n).1
  have hh := pow_le_pow_left₀ (by positivity) h 2
  refine hh.trans ?_
  have hc (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    calc
      (z.natAbs : ℝ) = ((z.natAbs : ℤ) : ℝ) := by simp
      _ = _ := by rw [Int.natCast_natAbs, Int.cast_abs]
  simp only [rad, modeWeight, Fin.sum_univ_three, Nat.cast_add, Nat.cast_one, hc]
  have h0 := sq_abs (n 0 : ℝ)
  have h1 := sq_abs (n 1 : ℝ)
  have h2 := sq_abs (n 2 : ℝ)
  nlinarith [sq_nonneg (1-|(n 0 : ℝ)|), sq_nonneg (1-|(n 1 : ℝ)|),
    sq_nonneg (1-|(n 2 : ℝ)|), sq_nonneg (|(n 0 : ℝ)|-|(n 1 : ℝ)|),
    sq_nonneg (|(n 0 : ℝ)|-|(n 2 : ℝ)|), sq_nonneg (|(n 1 : ℝ)|-|(n 2 : ℝ)|)]

private theorem shell_card (S : Finset Modes) (j : ℕ) (hS : ∀ n ∈ S, level n = j) :
    (S.card : ℝ) ≤ 125 * ((2:ℝ)^j)^3 := by
  let R := 2^j
  let B := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(2*R : ℤ)) (2*R : ℤ))
  have hsub : S ⊆ B := by
    intro n hn
    apply Fintype.mem_piFinset.mpr
    intro i
    have h₁ := (rad_bounds n).2
    rw [hS n hn, pow_succ] at h₁
    have h₂ := Finset.single_le_sum (f := fun i => (n i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change 1 + ∑ i, (n i).natAbs < R * 2 at h₁
    apply Finset.mem_Icc.mpr
    omega
  have hcard := Finset.card_le_card hsub
  have hB : B.card = (4 * R + 1)^3 := by
    simp [B, Int.card_Icc, show (2 * (R : ℤ) + 1 - -(2 * (R : ℤ))) = ((4*R+1 : ℕ) : ℤ) by push_cast; ring]
    omega
  rw [hB] at hcard
  have hR : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
  calc
    (S.card : ℝ) ≤ (4*(R:ℝ)+1)^3 := by exact_mod_cast hcard
    _ ≤ (5*(R:ℝ))^3 := by gcongr; exact_mod_cast (show 4*R+1 ≤ 5*R by omega)
    _ = _ := by dsimp [R]; push_cast; ring

private theorem polynomial_L2 (S : Finset Modes) (a : Modes → ℂ) :
    (∫ x, ‖cellFourierPolynomial S a x‖^2 ∂μcell) = ∑ n ∈ S, ‖a n‖^2 := by
  classical
  have hc (k : Modes) : coeff (cellFourierPolynomial S a) k = if k ∈ S then a k else 0 := by
    unfold coeff
    simp only [cellFourierPolynomial, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm (UnitAddTorus.mFourier (-k) _)]
    rw [integral_finsetSum S]
    · simp_rw [integral_const_mul]
      change (∑ n ∈ S, a n * coeff (UnitAddTorus.mFourier n) k) = _
      simp [coeff_mFourier]
    · intro i hi
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      exact continuous_const.mul ((UnitAddTorus.mFourier (-k)).continuous.mul (UnitAddTorus.mFourier i).continuous)
  rw [← (parseval (ContinuousMap.memLp (p := 2) μcell ℂ (cellFourierPolynomial S a))).tsum_eq,
    tsum_eq_sum (s := S) (fun k hk => by simp [hc, hk])]
  exact Finset.sum_congr rfl fun k hk => by simp only [hc, hk, ite_true]

private theorem shell_bounds (S : Finset Modes) (j : ℕ) (hS : ∀ n ∈ S, level n = j)
    (a : Modes → ℂ) (M : ℝ) (hM : 0 < M)
    (hE : ∑ n ∈ S, modeWeight n * ‖a n‖^2 ≤ M^2) :
    (∀ x, ‖cellFourierPolynomial S a x‖ ≤ (32*M) * Real.sqrt ((2:ℝ)^j)) ∧
    (∫ x, ‖cellFourierPolynomial S a x‖^2 ∂μcell) ≤ ((32*M) / (2:ℝ)^j)^2 := by
  let R := (2:ℝ)^j
  have hR : 0 < R := by dsimp [R]; positivity
  have hlow : R^2 * (∑ n ∈ S, ‖a n‖^2) ≤ 4 * M^2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun n => 4 * (modeWeight n * ‖a n‖^2)) ?_).trans ?_
    · intro n hn
      have hh := w_lower n
      rw [hS n hn] at hh
      exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by ring)
    · rw [← Finset.mul_sum]; linarith
  constructor
  · intro x
    have hpt : ‖cellFourierPolynomial S a x‖ ≤ ∑ n ∈ S, ‖a n‖ := by
      refine ((cellFourierPolynomial S a).norm_coe_le_norm x).trans ?_
      simpa only [cellFourierPolynomial, norm_smul, UnitAddTorus.mFourier_norm, mul_one] using
        (norm_sum_le S (fun n => a n • UnitAddTorus.mFourier n))
    refine hpt.trans ?_
    have hcs := sq_sum_le_card_mul_sum_sq (f := fun n : Modes => ‖a n‖) (s := S)
    have hcard := shell_card S j hS
    have hb := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun n (_ : n ∈ S) => sq_nonneg ‖a n‖)
    change (S.card:ℝ) * _ ≤ 125 * R ^ 3 * _ at hb
    have hprod := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 125*R by positivity)
    have hs := Real.sq_sqrt hR.le
    have hsq : (∑ n ∈ S, ‖a n‖)^2 ≤ (32*M * Real.sqrt R)^2 := by
      calc
        _ ≤ _ := hcs.trans hb
        _ ≤ 500*M^2*R := by convert hprod using 1 <;> ring
        _ ≤ _ := by rw [mul_pow, hs]; nlinarith [mul_nonneg (sq_nonneg M) hR.le]
    exact le_of_sq_le_sq hsq (by positivity)
  · rw [polynomial_L2, div_pow, le_div_iff₀ (by positivity)]
    nlinarith only [hlow, sq_nonneg M]

private theorem shell_lpNorm (q : ℝ) (hq : 2 < q) (S : Finset Modes) (j : ℕ)
    (hS : ∀ n ∈ S, level n = j) (a : Modes → ℂ) (M : ℝ) (hM : 0 < M)
    (hE : ∑ n ∈ S, modeWeight n * ‖a n‖^2 ≤ M^2) :
    lpNorm (cellFourierPolynomial S a) (ENNReal.ofReal q) μcell ≤
      (32*M) * ((2:ℝ)^(1/2-3/q))^j := by
  let R := (2:ℝ)^j
  let A := 32*M
  let P := cellFourierPolynomial S a
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hq0 : 0 < q := by linarith
  obtain ⟨hpt,h2⟩ := shell_bounds S j hS a M hM hE
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hP : MemLp P (ENNReal.ofReal q) μcell := ContinuousMap.memLp μcell ℂ P
  have hInt : (∫ x, ‖P x‖ ^ q ∂μcell) ≤ (A * R^(1/2:ℝ))^(q-2) * (A/R)^2 := by
    calc
      _ ≤ ∫ x, (A * R^(1/2:ℝ))^(q-2) * ‖P x‖^2 ∂μcell := by
        apply integral_mono
        · exact (P.continuous.norm.rpow_const fun _ => Or.inr hq0.le).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact (continuous_const.mul (P.continuous.norm.pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · intro x
          have h := Real.rpow_le_rpow (norm_nonneg (P x)) (by simpa [Real.sqrt_eq_rpow] using hpt x :
            ‖P x‖ ≤ A * R^(1/2:ℝ)) (by linarith : 0 ≤ q-2)
          calc
            ‖P x‖ ^ q = ‖P x‖^(q-2) * ‖P x‖^2 := by
              rw [← Real.rpow_ofNat, ← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num)]
              congr 1; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hid : (A * R^(1/2:ℝ))^(q-2) * (A/R)^2 = (A * R^(1/2-3/q:ℝ))^q := by
    rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hR.le, div_pow,
      Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hR.le,
      show (1/2-3/q)*q = 1/2*(q-2)-2 by field_simp; ring,
      Real.rpow_sub hR, Real.rpow_ofNat]
    have he : A^(q-2) * A^2 = A^q := by rw [← Real.rpow_ofNat A 2, ← Real.rpow_add hA]; congr 1; ring
    linear_combination (R^(1/2*(q-2)) / R^2) * he
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hP.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  calc
    _ ≤ ((A * R^(1/2-3/q:ℝ))^q)^(q⁻¹) :=
      Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
        (hInt.trans_eq hid) (by positivity)
    _ = A * R^(1/2-3/q:ℝ) := by rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hq0.ne', Real.rpow_one]
    _ = _ := by dsimp only [R]; rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (j:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

/-- The subcritical cell embedding has a constant independent of the Fourier H¹ radius. -/
theorem uniform_eLpNorm_le_mul (q : ℝ) (hq : 2 < q) (h6 : q < 6) :
    ∃ C > (0 : ℝ), ∀ M : ℝ, 0 < M → ∀ f : Cell → ℂ, MemH1 f →
      (∑' n : Modes, (1 + ∑ i, (n i : ℝ)^2) * ‖coeff f n‖^2) ≤ M^2 →
      eLpNorm f (ENNReal.ofReal q) μcell ≤ ENNReal.ofReal (C*M) := by
  classical
  let t := (2:ℝ)^(1/2-3/q)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    have := (lt_div_iff₀ (by linarith : 0 < q)).2 (by linarith : 1/2*q < 3)
    linarith
  have hgeo := summable_geometric_of_lt_one ht ht1
  have hpos : 0 < ∑' j : ℕ, t^j := by
    have h := hgeo.le_tsum 0 (fun _ _ => by positivity)
    simpa only [pow_zero] using zero_lt_one.trans_le h
  refine ⟨32 * ∑' j : ℕ, t^j, by positivity, fun M hM f hf hE => ?_⟩
  have hsum := hgeo.mul_left (32*M)
  have heq : (32 * ∑' j : ℕ, t^j) * M = ∑' j : ℕ, 32*M*t^j := by
    rw [tsum_mul_left]; ring
  rw [heq]
  let a := coeff f
  let p := ENNReal.ofReal q
  have hp : 1 ≤ p := by change 1 ≤ ENNReal.ofReal q; exact ENNReal.one_le_ofReal.mpr (by linarith)
  let : Fact (1 ≤ p) := ⟨hp⟩
  let P (S : Finset Modes) : C(Cell,ℂ) := cellFourierPolynomial S a
  refine eLpNorm_le_of_tendstoInMeasure (C := ENNReal.ofReal (∑' j : ℕ, 32*M*t^j))
    ?_ (polynomial_tendstoInMeasure hf.1) (fun S => (P S).continuous.aestronglyMeasurable)
  apply Eventually.of_forall
  intro S
  rw [← ofReal_lpNorm (ContinuousMap.memLp (p := p) μcell ℂ (P S))]
  apply ENNReal.ofReal_le_ofReal
  let T := S.image level
  let B (j : ℕ) := S.filter fun n => level n = j
  have hsplit : (P S : Cell → ℂ) = ∑ j ∈ T, (P (B j) : Cell → ℂ) := by
    funext x
    simp only [P, cellFourierPolynomial, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      Finset.sum_apply, B]
    exact (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem level hn)
      (fun n => a n • UnitAddTorus.mFourier n x)).symm
  change lpNorm (P S : Cell → ℂ) p μcell ≤ _
  rw [hsplit]
  refine (lpNorm_sum_le (fun j _ => ContinuousMap.memLp (p := p) μcell ℂ (P (B j))) hp).trans ?_
  refine (Finset.sum_le_sum (g := fun j => 32*M*t^j) (fun j _ => ?_)).trans
    (hsum.sum_le_tsum T (fun _ _ => by positivity))
  apply shell_lpNorm q hq (B j) j (fun n hn => (Finset.mem_filter.mp hn).2) a M hM
  exact (hf.2.sum_le_tsum _ (fun _ _ => by positivity)).trans hE

end ThermalCrystals.SubcriticalCell
