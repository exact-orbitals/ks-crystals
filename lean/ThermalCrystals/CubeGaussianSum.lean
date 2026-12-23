module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.Pi

/-! Gaussian sums over the Fourier modes and spins of `n` particles in a cubic cell. -/

@[expose] public noncomputable section
open scoped ENNReal

namespace ThermalCrystals.Compression

private lemma summable_gauss_int {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℤ => Real.exp (-c * (m : ℝ) ^ 2) := by
  have hnat : Summable fun n : ℕ => Real.exp (-c) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hcomp : Summable fun m : ℤ => Real.exp (-c) ^ m.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> refine hnat.congr fun n => ?_ <;> simp
  refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) (fun m => ?_) hcomp
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hle : (m.natAbs : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hsq : (m.natAbs : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [← hsq]
    have h1 : m.natAbs ≤ m.natAbs ^ 2 := Nat.le_self_pow (by decide) _
    exact_mod_cast h1
  nlinarith

private lemma gauss_int_real_tsum_le {c : ℝ} (hc : 0 < c) :
    (∑' m : ℤ, Real.exp (-c * (m : ℝ) ^ 2)) ≤ 1 + 2 / c := by
  let f : ℤ → ℝ := fun m => Real.exp (-c * (m : ℝ) ^ 2)
  let r : ℝ := Real.exp (-c)
  have hf : Summable f := summable_gauss_int hc
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : (∑' m : ℤ, f m) = 1 + 2 * ∑' n : ℕ, f (n + 1) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun m => by simp [f]) hf]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    change f 0 + 2 * (∑' n : ℕ+, f (n : ℤ)) = _
    have hp : (∑' n : ℕ+, f (n : ℤ)) = ∑' n : ℕ, f (n + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (n : ℤ)))
    rw [hp]
    simp [f]
  have hmajor : (∑' n : ℕ, f (n + 1)) ≤ ∑' n : ℕ, r ^ (n + 1) := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ) + 1) := by
      intro a b hab
      have hab' : (a : ℤ) = b := add_right_cancel hab
      exact_mod_cast hab'
    refine (hf.comp_injective hinj).tsum_le_tsum ?_
      (by simpa only [pow_succ'] using (summable_geometric_of_lt_one hr0.le hr1).mul_left r)
    intro n
    simp only [Function.comp_apply, f, r]
    rw [pow_succ', ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
      have hn' : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) _
      exact_mod_cast hn'
    push_cast
    nlinarith
  have hgeom : (∑' n : ℕ, r ^ (n + 1)) = r / (1 - r) := by
    simp_rw [pow_succ']
    rw [(summable_geometric_of_lt_one hr0.le hr1).tsum_mul_left,
      tsum_geometric_of_lt_one hr0.le hr1]
    rfl
  have hratio : r / (1 - r) ≤ 1 / c := by
    rw [div_le_div_iff₀ (sub_pos.mpr hr1) hc]
    have hexp : r * (1 + c) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp c) hr0.le
      rw [← Real.exp_add] at h
      simpa [r, add_comm] using h
    nlinarith
  change (∑' m : ℤ, f m) ≤ 1 + 2 / c
  rw [hsum]
  calc
    1 + 2 * (∑' n : ℕ, f (n + 1)) ≤ 1 + 2 * ∑' n : ℕ, r ^ (n + 1) := by
      gcongr
    _ = 1 + 2 * (r / (1 - r)) := by rw [hgeom]
    _ ≤ 1 + 2 / c := by
      simpa [div_eq_mul_inv] using
        add_le_add_left (mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2)) 1

/-- The Gaussian sum over the integers is at most `1 + 2/c`. -/
theorem gauss_int_tsum_le {c : ℝ} (hc : 0 < c) :
    (∑' m : ℤ, ENNReal.ofReal (Real.exp (-c * (m:ℝ)^2))) ≤ ENNReal.ofReal (1 + 2/c) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (Real.exp_pos _).le)
    (summable_gauss_int hc)]
  exact ENNReal.ofReal_le_ofReal (gauss_int_real_tsum_le hc)

private lemma ennreal_tsum_fin_prod {α : Type*} (f : α → ℝ≥0∞) (n : ℕ) :
    (∑' p : Fin n → α, ∏ i, f (p i)) = (∑' a, f a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).tsum_eq]
      simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, ih]
      rw [ENNReal.tsum_mul_right, pow_succ]
      ac_rfl

/-- The Gaussian sum over the spins and modes of `n` particles is at most `(2 (1 + 2/c)³)ⁿ`. -/
theorem gauss_config_tsum_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (∑' p : (Fin n → Fin 2) × (Fin n → Fin 3 → ℤ),
        ENNReal.ofReal (Real.exp (-c * ∑ i, ∑ j, ((p.2 i j : ℤ) : ℝ)^2))) ≤
      ENNReal.ofReal ((2 * (1 + 2/c)^3)^n) := by
  let w : ℤ → ℝ≥0∞ := fun m => ENNReal.ofReal (Real.exp (-c * (m : ℝ) ^ 2))
  have hpoint (q : Fin n → Fin 3 → ℤ) :
      ENNReal.ofReal (Real.exp (-c * ∑ i, ∑ j, ((q i j : ℤ) : ℝ) ^ 2)) =
        ∏ i, ∏ j, w (q i j) := by
    have hexp : Real.exp (-c * ∑ i, ∑ j, ((q i j : ℤ) : ℝ) ^ 2) =
        ∏ i, ∏ j, Real.exp (-c * ((q i j : ℤ) : ℝ) ^ 2) := by
      simp_rw [← Real.exp_sum]
      congr 1
      simp [Finset.mul_sum]
    rw [hexp, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)]
    apply Finset.prod_congr rfl
    intro i hi
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  have hspace : (∑' q : Fin n → Fin 3 → ℤ, ∏ i, ∏ j, w (q i j)) =
      ((∑' m, w m) ^ 3) ^ n := by
    calc
      (∑' q : Fin n → Fin 3 → ℤ, ∏ i, ∏ j, w (q i j)) =
          (∑' v : Fin 3 → ℤ, ∏ j, w (v j)) ^ n :=
        ennreal_tsum_fin_prod (fun v : Fin 3 → ℤ => ∏ j, w (v j)) n
      _ = ((∑' m, w m) ^ 3) ^ n := by rw [ennreal_tsum_fin_prod]
  have hsum : (∑' p : (Fin n → Fin 2) × (Fin n → Fin 3 → ℤ),
        ENNReal.ofReal (Real.exp (-c * ∑ i, ∑ j, ((p.2 i j : ℤ) : ℝ)^2))) =
      (2 : ℝ≥0∞) ^ n * ((∑' m, w m) ^ 3) ^ n := by
    simp_rw [hpoint]
    rw [tsum_prod']
    simp_rw [hspace]
    simp [tsum_fintype]
  rw [hsum]
  have hA : 0 ≤ 1 + 2 / c := by positivity
  have hw : (∑' m, w m) ≤ ENNReal.ofReal (1 + 2 / c) := gauss_int_tsum_le hc
  have hw3 : (∑' m, w m) ^ 3 ≤ (ENNReal.ofReal (1 + 2 / c)) ^ 3 :=
    pow_le_pow_left₀ (by simp) hw 3
  calc
    (2 : ℝ≥0∞) ^ n * ((∑' m, w m) ^ 3) ^ n =
        (2 * (∑' m, w m) ^ 3) ^ n := by rw [mul_pow]
    _ ≤ (2 * (ENNReal.ofReal (1 + 2 / c)) ^ 3) ^ n := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hw3 (by norm_num)) n
    _ = ENNReal.ofReal ((2 * (1 + 2 / c) ^ 3) ^ n) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow hA]
      norm_num

/-- Only finitely many spin and mode configurations have squared length at most `C`. -/
theorem config_sublevel_finite (n : ℕ) (C : ℝ) :
    {p : (Fin n → Fin 2) × (Fin n → Fin 3 → ℤ) |
      (∑ i, ∑ j, ((p.2 i j : ℤ) : ℝ)^2) ≤ C}.Finite := by
  let N : ℤ := ⌈Real.sqrt C⌉
  let B : Finset ((Fin n → Fin 2) × (Fin n → Fin 3 → ℤ)) :=
    (Finset.univ : Finset (Fin n → Fin 2)) ×ˢ
      (Fintype.piFinset fun _ : Fin n =>
        Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-N) N)
  apply B.finite_toSet.subset
  intro p hp
  simp only [Finset.mem_coe, B, Finset.mem_product, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, Finset.mem_Icc]
  intro i j
  have hij : ((p.2 i j : ℤ) : ℝ) ^ 2 ≤ ∑ i, ∑ j, ((p.2 i j : ℤ) : ℝ) ^ 2 := by
    calc
      ((p.2 i j : ℤ) : ℝ) ^ 2 ≤ ∑ j, ((p.2 i j : ℤ) : ℝ) ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin 3 => ((p.2 i j : ℤ) : ℝ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ((p.2 i j : ℤ) : ℝ) ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun i : Fin n => ∑ j : Fin 3, ((p.2 i j : ℤ) : ℝ) ^ 2)
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hsq : ((p.2 i j : ℤ) : ℝ) ^ 2 ≤ C := hij.trans hp
  have habs : |(p.2 i j : ℝ)| ≤ (N : ℝ) :=
    (Real.abs_le_sqrt hsq).trans (Int.le_ceil _)
  have habsZ : |p.2 i j| ≤ N := by exact_mod_cast habs
  exact abs_le.mp habsZ

end ThermalCrystals.Compression
