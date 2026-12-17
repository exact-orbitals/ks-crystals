import ThermalCrystals.ProbeFree

/-!
# Uniform lattice sums and kinetic-mode counting

The matrix upper bound is valid for every reduced quasi-momentum.  On `BZ`, the
coercive lower bound from `ProbeFree` gives majorants independent of the fibre.
-/

open MeasureTheory Set Filter Topology Real Complex
open scoped ENNReal ComplexConjugate

noncomputable section

namespace ThermalCrystals

lemma kin_nonneg (L : Lattice) (κ : Fin 3 → ℝ) (n : Fin 3 → ℤ) : 0 ≤ L.kin κ n := by
  unfold Lattice.kin
  positivity

/-- A quadratic upper bound for the kinetic symbol, valid for every fibre. -/
theorem kin_le (L : Lattice) :
    ∃ C : ℝ, ∀ (κ : Fin 3 → ℝ) (n : Fin 3 → ℤ),
      L.kin κ n ≤ C * ∑ i, ((n i : ℝ) + κ i) ^ 2 := by
  refine ⟨2 * Real.pi ^ 2 * ∑ j : Fin 3, ∑ i : Fin 3, (L.A⁻¹ i j) ^ 2, fun κ n => ?_⟩
  let u : Fin 3 → ℝ := fun i => (n i : ℝ) + κ i
  let w : Fin 3 → ℝ := (Matrix.transpose L.A⁻¹).mulVec u
  have hkin : L.kin κ n = 2 * Real.pi ^ 2 * ∑ j, (w j) ^ 2 := by
    unfold Lattice.kin Lattice.momentum
    have hmul : ∀ j : Fin 3,
        (((2 * Real.pi) • (Matrix.transpose L.A⁻¹).mulVec u) j) ^ 2 =
          4 * Real.pi ^ 2 * (w j) ^ 2 := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, w]
      ring
    change (1 / 2 : ℝ) * ∑ j,
      (((2 * Real.pi) • (Matrix.transpose L.A⁻¹).mulVec u) j) ^ 2 = _
    simp_rw [hmul, ← Finset.mul_sum]
    ring
  have hw : ∀ j : Fin 3, (w j) ^ 2 ≤
      (∑ i : Fin 3, (L.A⁻¹ i j) ^ 2) * ∑ i, (u i) ^ 2 := by
    intro j
    have hj : w j = ∑ i, L.A⁻¹ i j * u i := by
      simp [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hj]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => L.A⁻¹ i j) u
  rw [hkin]
  calc
    2 * Real.pi ^ 2 * ∑ j, (w j) ^ 2 ≤
        2 * Real.pi ^ 2 * ∑ j, (∑ i, (L.A⁻¹ i j) ^ 2) * ∑ i, (u i) ^ 2 := by
      gcongr with j
      exact hw j
    _ = (2 * Real.pi ^ 2 * ∑ j : Fin 3, ∑ i : Fin 3, (L.A⁻¹ i j) ^ 2) *
        ∑ i, ((n i : ℝ) + κ i) ^ 2 := by
      rw [← Finset.sum_mul]
      ring

/-- The Gaussian product majorant associated with `t > 0`. -/
def expKinMajorant (L : Lattice) (t : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  Real.exp (6 * t * kinCoercConst L) *
    ∏ i : Fin 3, Real.exp (-(t * kinCoercConst L * (n i : ℝ) ^ 2))

lemma expKinMajorant_summable (L : Lattice) {t : ℝ} (ht : 0 < t) :
    Summable (expKinMajorant L t) := by
  unfold expKinMajorant
  exact (summable_prod_exp_neg_mul_sq (mul_pos ht (kinCoercConst_pos L))).mul_left _

lemma exp_neg_kin_le_expKinMajorant (L : Lattice) {t : ℝ} (ht : 0 < t)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (n : Fin 3 → ℤ) :
    Real.exp (-(t * L.kin κ n)) ≤ expKinMajorant L t n := by
  have hlb := kin_ge_of_mem_BZ L hκ n
  have hprod : ∏ i : Fin 3, Real.exp (-(t * kinCoercConst L * (n i : ℝ) ^ 2)) =
      Real.exp (-(t * kinCoercConst L * ∑ i : Fin 3, (n i : ℝ) ^ 2)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  unfold expKinMajorant
  rw [hprod, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Gaussian kinetic sums are summable and uniformly bounded over the zone. -/
theorem tsum_exp_neg_kin_le (L : Lattice) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ κ ∈ BZ,
      Summable (fun n => Real.exp (-(t * L.kin κ n))) ∧
      ∑' n, Real.exp (-(t * L.kin κ n)) ≤ C := by
  refine ⟨∑' n, expKinMajorant L t n, fun κ hκ => ?_⟩
  have hs : Summable (fun n => Real.exp (-(t * L.kin κ n))) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
      (fun n => exp_neg_kin_le_expKinMajorant L ht hκ n) (expKinMajorant_summable L ht)
  exact ⟨hs, hs.tsum_le_tsum (fun n => exp_neg_kin_le_expKinMajorant L ht hκ n)
    (expKinMajorant_summable L ht)⟩

lemma summable_one_add_int_sq_rpow {a : ℝ} (ha : 1 < 2 * a) :
    Summable fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-a) := by
  have habs : Summable fun k : ℤ => |(k : ℝ)| ^ (-2 * a) := by
    simpa only [neg_mul] using Real.summable_abs_int_rpow (b := 2 * a) ha
  have hone : Summable fun k : ℤ => if k = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq 0 1).summable
  refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _)
    (fun k => ?_) (habs.add hone)
  by_cases hk : k = 0
  · subst k
    simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), abs_zero, add_zero, one_rpow, ite_true]
    rw [show -2 * a = -(2 * a) by ring, Real.zero_rpow (by linarith : -(2 * a) ≠ 0)]
    norm_num
  · simp only [hk, ite_false, add_zero]
    have hsq : |(k : ℝ)| ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by rw [sq_abs]; linarith
    calc
      (1 + (k : ℝ) ^ 2) ^ (-a) ≤ (|(k : ℝ)| ^ 2) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
      _ = |(k : ℝ)| ^ (-2 * a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring

lemma summable_prod_fin3_int {f : ℤ → ℝ} (hf : Summable f) (hfn : ∀ k, 0 ≤ f k) :
    Summable fun n : Fin 3 → ℤ => ∏ i : Fin 3, f (n i) := by
  have h23 : Summable fun p : ℤ × ℤ => f p.1 * f p.2 :=
    hf.mul_of_nonneg hf hfn hfn
  have h123 : Summable fun p : ℤ × (ℤ × ℤ) => f p.1 * (f p.2.1 * f p.2.2) :=
    hf.mul_of_nonneg h23 hfn (fun p => mul_nonneg (hfn _) (hfn _))
  have hsum : Summable fun n : Fin 3 → ℤ => f (n 0) * (f (n 1) * f (n 2)) :=
    (fin3IntEquivProd.summable_iff (f := fun p : ℤ × (ℤ × ℤ) =>
      f p.1 * (f p.2.1 * f p.2.2))).mpr h123
  refine hsum.congr fun n => ?_
  rw [Fin.prod_univ_three, mul_assoc]

/-- The product power majorant associated with `s > 3/2`. -/
def powKinMajorant (L : Lattice) (s : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  (kinCoercConst L / (1 + 7 * kinCoercConst L)) ^ (-s) *
    ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-s / 3)

lemma powKinMajorant_summable (L : Lattice) {s : ℝ} (hs : 3 / 2 < s) :
    Summable (powKinMajorant L s) := by
  unfold powKinMajorant
  have h1 : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-s / 3)) := by
    rw [show -s / 3 = -(s / 3) by ring]
    exact summable_one_add_int_sq_rpow (a := s / 3) (by linarith)
  have hp : Summable (fun n : Fin 3 → ℤ =>
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-s / 3)) :=
    summable_prod_fin3_int (f := fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-s / 3)) h1
      (fun _ => Real.rpow_nonneg (by positivity) _)
  exact hp.mul_left _

lemma rpow_kin_le_powKinMajorant (L : Lattice) {s : ℝ} (hs : 3 / 2 < s)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (n : Fin 3 → ℤ) :
    (1 + L.kin κ n) ^ (-s) ≤ powKinMajorant L s n := by
  let c := kinCoercConst L
  let S : ℝ := ∑ i : Fin 3, (n i : ℝ) ^ 2
  have hc : 0 < c := kinCoercConst_pos L
  have hd : 0 < c / (1 + 7 * c) := by positivity
  have hkin : 0 ≤ L.kin κ n := kin_nonneg L κ n
  have hlb := kin_ge_of_mem_BZ L hκ n
  have hbase : (c / (1 + 7 * c)) * (1 + S) ≤ 1 + L.kin κ n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc.le hkin]
  have hprod : ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ≤ (1 + S) ^ 3 := by
    calc
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ≤ ∏ _i : Fin 3, (1 + S) := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          have hi : (n i : ℝ) ^ 2 ≤ S :=
            Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
          linarith
      _ = (1 + S) ^ 3 := by simp
  have hpow : (1 + S) ^ (-s) ≤ ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-s / 3) := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    have heq : (1 + S) ^ (-s) = ((1 + S) ^ 3) ^ (-s / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [heq]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hprod (by linarith)
  calc
    (1 + L.kin κ n) ^ (-s) ≤ ((c / (1 + 7 * c)) * (1 + S)) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
    _ = (c / (1 + 7 * c)) ^ (-s) * (1 + S) ^ (-s) :=
      Real.mul_rpow hd.le (by positivity)
    _ ≤ (c / (1 + 7 * c)) ^ (-s) * ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-s / 3) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hd.le _)
    _ = powKinMajorant L s n := rfl

/-- Power kinetic sums are summable and uniformly bounded over the zone for `s > 3/2`. -/
theorem tsum_rpow_kin_le (L : Lattice) {s : ℝ} (hs : 3 / 2 < s) :
    ∃ C : ℝ, ∀ κ ∈ BZ,
      Summable (fun n => (1 + L.kin κ n) ^ (-s)) ∧
      ∑' n, (1 + L.kin κ n) ^ (-s) ≤ C := by
  refine ⟨∑' n, powKinMajorant L s n, fun κ hκ => ?_⟩
  have hsummable : Summable (fun n => (1 + L.kin κ n) ^ (-s)) :=
    Summable.of_nonneg_of_le
      (fun n => Real.rpow_nonneg (add_nonneg zero_le_one (kin_nonneg L κ n)) _)
      (fun n => rpow_kin_le_powKinMajorant L hs hκ n) (powKinMajorant_summable L hs)
  exact ⟨hsummable, hsummable.tsum_le_tsum
    (fun n => rpow_kin_le_powKinMajorant L hs hκ n) (powKinMajorant_summable L hs)⟩

/-- The number of modes below `E` grows at most like `(1 + E)^(3/2)`, uniformly on `BZ`. -/
theorem card_kin_le (L : Lattice) :
    ∃ C : ℝ, ∀ κ ∈ BZ, ∀ E : ℝ, 0 ≤ E →
      {n : Fin 3 → ℤ | L.kin κ n ≤ E}.Finite ∧
      (Nat.card {n : Fin 3 → ℤ | L.kin κ n ≤ E} : ℝ) ≤ C * (1 + E) ^ (3 / 2 : ℝ) := by
  let c := kinCoercConst L
  let K : ℝ := 2 * Real.sqrt (1 / c + 6) + 3
  refine ⟨K ^ 3, fun κ hκ E hE => ?_⟩
  have hc : 0 < c := kinCoercConst_pos L
  let R : ℝ := Real.sqrt (E / c + 6)
  let N : ℤ := ⌈R⌉
  let M : ℕ := (2 * N + 1).toNat
  let B : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-N) N
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hN : 0 ≤ N := by
    exact_mod_cast hR.trans (Int.le_ceil R)
  have hsub : {n : Fin 3 → ℤ | L.kin κ n ≤ E} ⊆ (B : Set (Fin 3 → ℤ)) := by
    intro n hn
    have hlb := kin_ge_of_mem_BZ L hκ n
    have hn' : L.kin κ n ≤ E := hn
    have hS : ∑ i : Fin 3, (n i : ℝ) ^ 2 ≤ E / c + 6 := by
      have hS' : (∑ i : Fin 3, (n i : ℝ) ^ 2) - 6 ≤ E / c := by
        apply (le_div_iff₀ hc).mpr
        change c * (∑ i : Fin 3, (n i : ℝ) ^ 2) - 6 * c ≤ L.kin κ n at hlb
        nlinarith
      linarith
    simp only [Finset.mem_coe, B, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi : (n i : ℝ) ^ 2 ≤ E / c + 6 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)).trans hS
    have habs : |(n i : ℝ)| ≤ (N : ℝ) :=
      (Real.abs_le_sqrt hi).trans (Int.le_ceil R)
    have habsZ : |n i| ≤ N := by exact_mod_cast habs
    exact abs_le.mp habsZ
  have hfin : {n : Fin 3 → ℤ | L.kin κ n ≤ E}.Finite := B.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have hM0 : 0 ≤ 2 * N + 1 := by omega
  have hMcast : (M : ℝ) = 2 * (N : ℝ) + 1 := by
    have hMZ : (M : ℤ) = 2 * N + 1 := by
      dsimp [M]
      exact Int.toNat_of_nonneg hM0
    exact_mod_cast hMZ
  have hcardNat : Nat.card {n : Fin 3 → ℤ | L.kin κ n ≤ E} ≤ M ^ 3 := by
    rw [Nat.card_coe_set_eq]
    calc
      {n : Fin 3 → ℤ | L.kin κ n ≤ E}.ncard ≤ (B : Set (Fin 3 → ℤ)).ncard :=
        Set.ncard_le_ncard hsub B.finite_toSet
      _ = B.card := Set.ncard_coe_finset B
      _ = M ^ 3 := by
        simp [B, M, Fintype.card_piFinset, Int.card_Icc,
          show N + 1 - -N = 2 * N + 1 by ring]
  have hcardReal : (Nat.card {n : Fin 3 → ℤ | L.kin κ n ≤ E} : ℝ) ≤ (M : ℝ) ^ 3 := by
    exact_mod_cast hcardNat
  refine hcardReal.trans ?_
  have hrad : E / c + 6 ≤ (1 / c + 6) * (1 + E) := by
    have hinv : 0 ≤ 1 / c := by positivity
    calc
      E / c + 6 ≤ E / c + 6 + (1 / c + 6 * E) :=
        le_add_of_nonneg_right (add_nonneg hinv (mul_nonneg (by norm_num) hE))
      _ = (1 / c + 6) * (1 + E) := by ring
  have hRle : R ≤ Real.sqrt (1 / c + 6) * Real.sqrt (1 + E) := by
    dsimp [R]
    calc
      Real.sqrt (E / c + 6) ≤ Real.sqrt ((1 / c + 6) * (1 + E)) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt (1 / c + 6) * Real.sqrt (1 + E) := Real.sqrt_mul (by positivity) _
  have hsqrt_one : 1 ≤ Real.sqrt (1 + E) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + E by linarith), Real.sqrt_nonneg (1 + E)]
  have hMle : (M : ℝ) ≤ 2 * R + 3 := by
    rw [hMcast]
    have hceil := (Int.ceil_lt_add_one R).le
    linarith
  have hMleK : (M : ℝ) ≤ K * Real.sqrt (1 + E) := by
    have hnonneg : 0 ≤ Real.sqrt (1 / c + 6) * Real.sqrt (1 + E) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    dsimp [K]
    nlinarith
  calc
    (M : ℝ) ^ 3 ≤ (K * Real.sqrt (1 + E)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hMleK 3
    _ = K ^ 3 * (1 + E) ^ (3 / 2 : ℝ) := by
      rw [mul_pow]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 1 + E)]
      congr 1
      ring

end ThermalCrystals
