import ThermalCrystals.QuotientProducts
import ThermalCrystals.LatticeSums
import ThermalCrystals.Uniqueness.Recovery
import ThermalCrystals.Uniqueness.GibbsL2Forms
import ThermalCrystals.Uniqueness.Fourier
import ThermalCrystals.Uniqueness.KatoH1

/-!
# Bloch eigenfunctions of an L² potential have summable Fourier coefficients

The
occupied orbitals are continuous because the potential is in `L²`. The proof here is a
two-step Fourier bootstrap on the cell, uniform over the zone and over eigenvalues below
a fixed level.

With `ω n = 1 + |n|²`, the weak eigen equation tested on one plane wave is
`(kin κ n - ε) φ̂ n = -(φ v)^ n`, and the product coefficient is the convolution
`∑ₖ φ̂ k v̂ (n - k)`. Cauchy–Schwarz with the weight `ω^a` on `φ̂` and a Young bound on
the kernel `∑ₖ ω (k + j)^(-t) ω k^(-a)` give
`∑ ω^(-t) |(φ v)^|² ≤ K ‖v‖² ∑ ω^a |φ̂|²` whenever both kernel exponents allow it.
The steps `a = 1, t = 3/4` and `a = 5/4, t = 3/8` lift `H¹` to `ω^(13/8)`-weighted
coefficients, which are absolutely summable.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate

noncomputable section
namespace ThermalCrystals.Ground

local notation "Modes" => Fin 3 → ℤ

/-- The Fourier weight `1 + |n|²`. -/
def modeWeight (n : Modes) : ℝ := 1 + ∑ i, ((n i : ℝ)) ^ 2

theorem one_le_modeWeight (n : Modes) : 1 ≤ modeWeight n := by
  unfold modeWeight
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ((n i : ℝ))]

theorem modeWeight_pos (n : Modes) : 0 < modeWeight n := by
  linarith [one_le_modeWeight n]

theorem summable_modeWeight_rpow {s : ℝ} (hs : 3 / 2 < s) :
    Summable fun n : Modes => modeWeight n ^ (-s) := by
  have h1 : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-s / 3)) := by
    rw [show -s / 3 = -(s / 3) by ring]
    exact summable_one_add_int_sq_rpow (a := s / 3) (by linarith)
  have hp := summable_prod_fin3_int (f := fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-s / 3)) h1
    (fun _ => Real.rpow_nonneg (by positivity) _)
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (modeWeight_pos n).le _)
    (fun n => ?_) hp
  let S : ℝ := ∑ i : Fin 3, (n i : ℝ) ^ 2
  have hprod : ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ≤ (1 + S) ^ 3 := by
    calc
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ≤ ∏ _i : Fin 3, (1 + S) := by
        apply Finset.prod_le_prod₀
        · intro i _; positivity
        · intro i _
          have hi : (n i : ℝ) ^ 2 ≤ S :=
            Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
          linarith
      _ = (1 + S) ^ 3 := by simp
  change (1 + S) ^ (-s) ≤ _
  rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
  have heq : (1 + S) ^ (-s) = ((1 + S) ^ 3) ^ (-s / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [heq]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hprod (by linarith)

/-- A Young bound for the two-weight kernel, uniform in the shift. -/
theorem kernel_bound {α β p q : ℝ} (hpq : p.HolderConjugate q) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαp : 3 / 2 < α * p) (hβq : 3 / 2 < β * q) :
    ∃ K : ℝ, ∀ j : Modes,
      Summable (fun k => modeWeight (k + j) ^ (-α) * modeWeight k ^ (-β)) ∧
      (∑' k, modeWeight (k + j) ^ (-α) * modeWeight k ^ (-β)) ≤ K := by
  have hA := summable_modeWeight_rpow hαp
  have hB := summable_modeWeight_rpow hβq
  refine ⟨(∑' n, modeWeight n ^ (-(α * p))) / p + (∑' n, modeWeight n ^ (-(β * q))) / q,
    fun j => ?_⟩
  have hshift : Summable (fun k : Modes => modeWeight (k + j) ^ (-(α * p))) :=
    (Equiv.addRight j).summable_iff.mpr hA
  have hpow (n : Modes) (γ r : ℝ) : (modeWeight n ^ (-γ)) ^ r = modeWeight n ^ (-(γ * r)) := by
    rw [← Real.rpow_mul (modeWeight_pos n).le]
    ring_nf
  have hle (k : Modes) : modeWeight (k + j) ^ (-α) * modeWeight k ^ (-β) ≤
      modeWeight (k + j) ^ (-(α * p)) / p + modeWeight k ^ (-(β * q)) / q := by
    have := Real.young_inequality_of_nonneg (Real.rpow_nonneg (modeWeight_pos (k + j)).le (-α))
      (Real.rpow_nonneg (modeWeight_pos k).le (-β)) hpq
    rwa [hpow, hpow] at this
  have hmaj : Summable (fun k => modeWeight (k + j) ^ (-(α * p)) / p +
      modeWeight k ^ (-(β * q)) / q) := (hshift.div_const p).add (hB.div_const q)
  have hs := Summable.of_nonneg_of_le (fun k => mul_nonneg
    (Real.rpow_nonneg (modeWeight_pos _).le _) (Real.rpow_nonneg (modeWeight_pos _).le _))
    hle hmaj
  refine ⟨hs, (hs.tsum_le_tsum hle hmaj).trans (le_of_eq ?_)⟩
  rw [(hshift.div_const p).tsum_add (hB.div_const q), tsum_div_const, tsum_div_const]
  congr 2
  exact (Equiv.addRight j).tsum_eq (fun n => modeWeight n ^ (-(α * p)))

/-- Cauchy–Schwarz for nonnegative square-summable families. -/
theorem tsum_mul_sq_le {ι : Type*} {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsa : Summable fun i => a i ^ 2) (hsb : Summable fun i => b i ^ 2) :
    Summable (fun i => a i * b i) ∧
      (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * ∑' i, b i ^ 2 := by
  have hs : Summable (fun i => a i * b i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (hb i))
      (fun i => by nlinarith [sq_nonneg (a i - b i)]) ((hsa.add hsb).div_const 2)
  refine ⟨hs, ?_⟩
  have h0 : 0 ≤ ∑' i, a i * b i := tsum_nonneg fun i => mul_nonneg (ha i) (hb i)
  have hA : 0 ≤ ∑' i, a i ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have hB : 0 ≤ ∑' i, b i ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have hle : (∑' i, a i * b i) ≤ Real.sqrt ((∑' i, a i ^ 2) * ∑' i, b i ^ 2) := by
    refine hs.tsum_le_of_sum_le fun s => ?_
    apply Real.le_sqrt_of_sq_le
    refine (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans ?_
    exact mul_le_mul (hsa.sum_le_tsum s fun i _ => sq_nonneg _)
      (hsb.sum_le_tsum s fun i _ => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => sq_nonneg _) hA
  calc (∑' i, a i * b i) ^ 2 ≤ (Real.sqrt ((∑' i, a i ^ 2) * ∑' i, b i ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 hle 2
    _ = _ := Real.sq_sqrt (mul_nonneg hA hB)

/-- The weak eigen equation tested on one plane wave. -/
theorem eigen_coeff {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} {φ : Cell → ℂ} {ε : ℝ}
    (hv : Integrable v μcell) (h : IsWeakEigen L v κ φ ε) (n : Modes) :
    ((L.kin κ n : ℂ) - ε) * coeff φ n = -coeff (fun x => φ x * (v x : ℂ)) n := by
  have he := h.2 _ (Uniqueness.formDom_mFourier_of_integrable hv n)
  have hkin : kinForm L κ φ (fun θ => UnitAddTorus.mFourier n θ) =
      (L.kin κ n : ℂ) * conj (coeff φ n) := by
    unfold kinForm
    simp_rw [coeff_mFourier]
    rw [tsum_eq_single n]
    · simp
    · intro m hm
      simp [hm]
  have hconj (g : Cell → ℂ) : conj (coeff g n) =
      ∫ x, conj (g x) * UnitAddTorus.mFourier n x ∂μcell := by
    unfold coeff
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, UnitAddTorus.mFourier_neg, starRingEnd_self_apply]
    ring
  have hin : inner2 φ (fun θ => UnitAddTorus.mFourier n θ) = conj (coeff φ n) := by
    rw [hconj]; rfl
  have hpot : (∫ x, (v x : ℂ) * (conj (φ x) * UnitAddTorus.mFourier n x) ∂μcell) =
      conj (coeff (fun x => φ x * (v x : ℂ)) n) := by
    rw [hconj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal]
    ring
  unfold form at he
  rw [hkin, hin, hpot] at he
  have := congrArg conj he
  simp only [map_add, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Complex.conj_conj] at this
  linear_combination this

set_option maxHeartbeats 800000 in
/-- One bootstrap step: a weighted `L²` bound on `φ̂` gives a negatively weighted bound
on the coefficients of `φ v`. -/
theorem bootstrap_step {v : Cell → ℝ} (hv : MemLp v 2 μcell) {φ : Cell → ℂ}
    (hφ : MemLp φ 2 μcell) {a t K : ℝ} (ha : 0 ≤ a)
    (hK : ∀ j : Modes, Summable (fun k => modeWeight (k + j) ^ (-t) * modeWeight k ^ (-a)) ∧
      (∑' k, modeWeight (k + j) ^ (-t) * modeWeight k ^ (-a)) ≤ K)
    (hA : Summable fun k => modeWeight k ^ a * ‖coeff φ k‖ ^ 2) :
    Summable (fun n => modeWeight n ^ (-t) * ‖coeff (fun x => φ x * (v x : ℂ)) n‖ ^ 2) ∧
      (∑' n, modeWeight n ^ (-t) * ‖coeff (fun x => φ x * (v x : ℂ)) n‖ ^ 2) ≤
        (∑' k, modeWeight k ^ a * ‖coeff φ k‖ ^ 2) *
          ((∫ x, ‖(v x : ℂ)‖ ^ 2 ∂μcell) * K) := by
  have hvC : MemLp (fun x => (v x : ℂ)) 2 μcell := hv.ofReal
  let V : Modes → ℝ := fun j => ‖coeff (fun x => (v x : ℂ)) j‖
  have hV := parseval hvC
  have hV2 : Summable fun j => V j ^ 2 := hV.summable
  let A := ∑' k, modeWeight k ^ a * ‖coeff φ k‖ ^ 2
  have hA0 : 0 ≤ A := tsum_nonneg fun k =>
    mul_nonneg (Real.rpow_nonneg (modeWeight_pos k).le _) (sq_nonneg _)
  have hK0 : 0 ≤ K := (tsum_nonneg fun k => mul_nonneg (Real.rpow_nonneg
    (modeWeight_pos _).le _) (Real.rpow_nonneg (modeWeight_pos k).le _)).trans (hK 0).2
  have hwle (k : Modes) : modeWeight k ^ (-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_modeWeight k) (by linarith)
  have hhalf (k : Modes) : modeWeight k ^ (a / 2) * modeWeight k ^ (-a / 2) = 1 := by
    rw [← Real.rpow_add (modeWeight_pos k), show a / 2 + -a / 2 = 0 by ring, Real.rpow_zero]
  have hsq (k : Modes) (r : ℝ) : (modeWeight k ^ (r / 2)) ^ 2 = modeWeight k ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (modeWeight_pos k).le]; norm_num
  let B : Modes → ℝ := fun n => ∑' k, modeWeight k ^ (-a) * V (n - k) ^ 2
  have hshift (n : Modes) : Summable fun k => V (n - k) ^ 2 := by
    have h := ((Equiv.neg Modes).trans (Equiv.addLeft n)).summable_iff.mpr hV2
    refine h.congr fun k => ?_
    simp [sub_eq_add_neg]
  have hBs (n : Modes) : Summable fun k => modeWeight k ^ (-a) * V (n - k) ^ 2 :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.rpow_nonneg (modeWeight_pos k).le _)
      (sq_nonneg _)) (fun k => by nlinarith [hwle k, sq_nonneg (V (n - k))]) (hshift n)
  have hc (n : Modes) : ‖coeff (fun x => φ x * (v x : ℂ)) n‖ ^ 2 ≤ A * B n := by
    have hh := Quotient.hasSum_coeff_mul hφ hvC n
    let x : Modes → ℝ := fun k => modeWeight k ^ (a / 2) * ‖coeff φ k‖
    let y : Modes → ℝ := fun k => modeWeight k ^ (-a / 2) * V (n - k)
    have hx2 : Summable fun k => x k ^ 2 := hA.congr fun k => by
      simp only [x, mul_pow, hsq]
    have hy2 : Summable fun k => y k ^ 2 := (hBs n).congr fun k => by
      simp only [y, mul_pow, hsq]
    obtain ⟨hxy, hcs⟩ := tsum_mul_sq_le (fun k => mul_nonneg (Real.rpow_nonneg
      (modeWeight_pos k).le _) (norm_nonneg _)) (fun k => mul_nonneg (Real.rpow_nonneg
      (modeWeight_pos k).le _) (norm_nonneg _)) hx2 hy2
    have hxy' : (fun k => x k * y k) = fun k => ‖coeff φ k * coeff (fun x => (v x : ℂ)) (n - k)‖ := by
      funext k
      simp only [x, y, V, norm_mul]
      calc _ = (modeWeight k ^ (a / 2) * modeWeight k ^ (-a / 2)) *
            (‖coeff φ k‖ * ‖coeff (fun x => (v x : ℂ)) (n - k)‖) := by ring
        _ = _ := by rw [hhalf, one_mul]
    rw [hxy'] at hxy hcs
    have hnorm := hh.norm_le_of_bounded hxy.hasSum (fun k => le_refl _)
    have hn0 := norm_nonneg (coeff (fun x => φ x * (v x : ℂ)) n)
    calc _ ≤ (∑' k, ‖coeff φ k * coeff (fun x => (v x : ℂ)) (n - k)‖) ^ 2 :=
          pow_le_pow_left₀ hn0 hnorm 2
      _ ≤ _ := hcs.trans (le_of_eq (by
          congr 1
          · exact tsum_congr fun k => by simp only [mul_pow, hsq]
          · exact tsum_congr fun k => by simp only [mul_pow, hsq]; rfl))
  -- the double sum over pairs
  let F : Modes × Modes → ℝ := fun p =>
    modeWeight p.1 ^ (-t) * (modeWeight p.2 ^ (-a) * V (p.1 - p.2) ^ 2)
  let G : Modes × Modes → ℝ := fun p =>
    V p.1 ^ 2 * (modeWeight (p.2 + p.1) ^ (-t) * modeWeight p.2 ^ (-a))
  let e : Modes × Modes ≃ Modes × Modes :=
    { toFun := fun p => (p.2 + p.1, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hFG : F ∘ e = G := by
    funext p
    simp only [F, G, e, Function.comp, Equiv.coe_fn_mk, add_sub_cancel_left]
    ring
  have hG0 : ∀ p, 0 ≤ G p := fun p => mul_nonneg (sq_nonneg _) (mul_nonneg
    (Real.rpow_nonneg (modeWeight_pos _).le _) (Real.rpow_nonneg (modeWeight_pos _).le _))
  have hGrow (j : Modes) : Summable fun k => G (j, k) := by
    have h := (hK j).1.mul_left (V j ^ 2)
    exact h
  have hGs : Summable G := by
    refine (summable_prod_of_nonneg hG0).mpr ⟨hGrow, ?_⟩
    refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun k => hG0 _) (fun j => ?_)
      (hV2.mul_right K)
    show (∑' k, V j ^ 2 * (modeWeight (k + j) ^ (-t) * modeWeight k ^ (-a))) ≤ V j ^ 2 * K
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hK j).2 (sq_nonneg _)
  have hGt : (∑' p, G p) ≤ (∑' j, V j ^ 2) * K := by
    rw [hGs.tsum_prod' hGrow, ← tsum_mul_right]
    refine hGs.prod.tsum_le_tsum (fun j => ?_) (hV2.mul_right K)
    show (∑' k, V j ^ 2 * (modeWeight (k + j) ^ (-t) * modeWeight k ^ (-a))) ≤ V j ^ 2 * K
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hK j).2 (sq_nonneg _)
  have hFs : Summable F := by rw [← e.summable_iff, hFG]; exact hGs
  have hFt : (∑' p, F p) = ∑' p, G p := by rw [← hFG]; exact (e.tsum_eq F).symm
  have hFrow (n : Modes) : Summable fun k => F (n, k) := hFs.prod_factor n
  have hFB (n : Modes) : (∑' k, F (n, k)) = modeWeight n ^ (-t) * B n := by
    show (∑' k, modeWeight n ^ (-t) * (modeWeight k ^ (-a) * V (n - k) ^ 2)) = _
    rw [tsum_mul_left]
  have hbd (n : Modes) : modeWeight n ^ (-t) * ‖coeff (fun x => φ x * (v x : ℂ)) n‖ ^ 2 ≤
      A * ∑' k, F (n, k) := by
    rw [hFB]
    have := mul_le_mul_of_nonneg_left (hc n) (Real.rpow_nonneg (modeWeight_pos n).le (-t))
    linarith
  have hmaj : Summable fun n => A * ∑' k, F (n, k) := hFs.prod.mul_left A
  have hs := Summable.of_nonneg_of_le (fun n => mul_nonneg
    (Real.rpow_nonneg (modeWeight_pos n).le _) (sq_nonneg _)) hbd hmaj
  refine ⟨hs, (hs.tsum_le_tsum hbd hmaj).trans ?_⟩
  rw [tsum_mul_left, ← hFs.tsum_prod' hFrow, hFt]
  rw [← hV.tsum_eq]
  exact mul_le_mul_of_nonneg_left hGt hA0

/-- The weighted bound on the product coefficients lifts through the eigen identity. -/
theorem lift_step (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) {φ : Cell → ℂ} {ε : ℝ}
    (hφ : MemLp φ 2 μcell) {c : Modes → ℂ}
    (heq : ∀ n, ((L.kin κ n : ℂ) - ε) * coeff φ n = -c n) {t : ℝ} (ht : 0 ≤ t)
    (hc : Summable fun n => modeWeight n ^ (-t) * ‖c n‖ ^ 2) {D : ℝ} (hD : |ε| ≤ D) :
    Summable (fun n => modeWeight n ^ (2 - t) * ‖coeff φ n‖ ^ 2) ∧
      (∑' n, modeWeight n ^ (2 - t) * ‖coeff φ n‖ ^ 2) ≤
        4 / kinCoercConst L ^ 2 * (∑' n, modeWeight n ^ (-t) * ‖c n‖ ^ 2) +
          (1 + 2 * (7 * kinCoercConst L + D) / kinCoercConst L) ^ 2 *
            ∫ x, ‖φ x‖ ^ 2 ∂μcell := by
  set kc := kinCoercConst L with hkc
  have hkc0 : 0 < kc := kinCoercConst_pos L
  set R := 1 + 2 * (7 * kc + D) / kc with hR
  have hD0 : 0 ≤ D := (abs_nonneg ε).trans hD
  have hR1 : 1 ≤ R := by rw [hR]; have : 0 ≤ 2 * (7 * kc + D) / kc := by positivity
                         linarith
  have hpar := parseval hφ
  have hpt (n : Modes) : modeWeight n ^ (2 - t) * ‖coeff φ n‖ ^ 2 ≤
      4 / kc ^ 2 * (modeWeight n ^ (-t) * ‖c n‖ ^ 2) + R ^ 2 * ‖coeff φ n‖ ^ 2 := by
    have hω := one_le_modeWeight n
    have hωt : modeWeight n ^ (2 - t) = modeWeight n ^ (-t) * modeWeight n ^ 2 := by
      rw [show (2 : ℝ) - t = -t + 2 by ring, Real.rpow_add (modeWeight_pos n)]
      norm_cast
    have hwt0 : 0 ≤ modeWeight n ^ (-t) := Real.rpow_nonneg (modeWeight_pos n).le _
    have hwt1 : modeWeight n ^ (-t) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hω (by linarith)
    rw [hωt]
    rcases le_or_gt R (modeWeight n) with hbig | hsmall
    · have hk := kin_ge_of_mem_BZ L hκ n
      have hlow : kc * modeWeight n / 2 ≤ L.kin κ n - ε := by
        have h1 : kc * modeWeight n - 7 * kc ≤ L.kin κ n := by
          unfold modeWeight; rw [← hkc] at hk; nlinarith
        have h2 : 2 * (7 * kc + D) ≤ kc * modeWeight n := by
          have := mul_le_mul_of_nonneg_left hbig hkc0.le
          rw [hR, mul_add, mul_div_cancel₀ _ hkc0.ne'] at this
          linarith
        have := le_abs_self ε
        linarith
      have hnorm := congrArg norm (heq n)
      rw [norm_mul, norm_neg, show ((L.kin κ n : ℂ) - ε) = ((L.kin κ n - ε : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith [modeWeight_pos n])] at hnorm
      have hφc : modeWeight n * ‖coeff φ n‖ ≤ 2 / kc * ‖c n‖ := by
        rw [← hnorm, div_mul_eq_mul_div, le_div_iff₀ hkc0]
        nlinarith [norm_nonneg (coeff φ n)]
      have hsq2 : modeWeight n ^ 2 * ‖coeff φ n‖ ^ 2 ≤ 4 / kc ^ 2 * ‖c n‖ ^ 2 := by
        have h0 : 0 ≤ modeWeight n * ‖coeff φ n‖ :=
          mul_nonneg (modeWeight_pos n).le (norm_nonneg _)
        have := pow_le_pow_left₀ h0 hφc 2
        rw [mul_pow, mul_pow, div_pow] at this
        linarith [this]
      nlinarith [sq_nonneg (R * ‖coeff φ n‖), mul_le_mul_of_nonneg_left hsq2 hwt0]
    · have hsq2 : modeWeight n ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (modeWeight_pos n).le hsmall.le 2
      have h1 : modeWeight n ^ (-t) * modeWeight n ^ 2 * ‖coeff φ n‖ ^ 2 ≤
          R ^ 2 * ‖coeff φ n‖ ^ 2 := by
        have := mul_le_mul hwt1 hsq2 (sq_nonneg _) zero_le_one
        nlinarith [sq_nonneg ‖coeff φ n‖]
      have h2 : 0 ≤ 4 / kc ^ 2 * (modeWeight n ^ (-t) * ‖c n‖ ^ 2) := by positivity
      linarith
  have hmaj : Summable fun n => 4 / kc ^ 2 * (modeWeight n ^ (-t) * ‖c n‖ ^ 2) +
      R ^ 2 * ‖coeff φ n‖ ^ 2 := (hc.mul_left _).add (hpar.summable.mul_left _)
  have hs := Summable.of_nonneg_of_le (fun n => mul_nonneg
    (Real.rpow_nonneg (modeWeight_pos n).le _) (sq_nonneg _)) hpt hmaj
  refine ⟨hs, (hs.tsum_le_tsum hpt hmaj).trans (le_of_eq ?_)⟩
  rw [(hc.mul_left _).tsum_add (hpar.summable.mul_left _), tsum_mul_left, tsum_mul_left,
    hpar.tsum_eq]

/-- Weighted square summability above the critical exponent gives absolute
summability. -/
theorem summable_norm_of_weighted {f : Modes → ℂ} {s : ℝ} (hs : 3 / 2 < s)
    (hf : Summable fun n => modeWeight n ^ s * ‖f n‖ ^ 2) :
    Summable (fun n => ‖f n‖) ∧ (∑' n, ‖f n‖) ≤
      ((∑' n, modeWeight n ^ s * ‖f n‖ ^ 2) + ∑' n, modeWeight n ^ (-s)) / 2 := by
  have hS := summable_modeWeight_rpow hs
  have hpt (n : Modes) : ‖f n‖ ≤ (modeWeight n ^ s * ‖f n‖ ^ 2 + modeWeight n ^ (-s)) / 2 := by
    have hp := modeWeight_pos n
    have h1 : modeWeight n ^ (s / 2) * modeWeight n ^ (-s / 2) = 1 := by
      rw [← Real.rpow_add hp, show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
    have h2 : (modeWeight n ^ (s / 2)) ^ 2 = modeWeight n ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    have h3 : (modeWeight n ^ (-s / 2)) ^ 2 = modeWeight n ^ (-s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    have hx := sq_nonneg (modeWeight n ^ (s / 2) * ‖f n‖ - modeWeight n ^ (-s / 2))
    have : ‖f n‖ = (modeWeight n ^ (s / 2) * ‖f n‖) * modeWeight n ^ (-s / 2) := by
      calc ‖f n‖ = (modeWeight n ^ (s / 2) * modeWeight n ^ (-s / 2)) * ‖f n‖ := by
            rw [h1, one_mul]
        _ = _ := by ring
    calc ‖f n‖ = (modeWeight n ^ (s / 2) * ‖f n‖) * modeWeight n ^ (-s / 2) := this
      _ ≤ ((modeWeight n ^ (s / 2) * ‖f n‖) ^ 2 + (modeWeight n ^ (-s / 2)) ^ 2) / 2 := by
          nlinarith [hx]
      _ = _ := by rw [mul_pow, h2, h3]
  have hmaj : Summable fun n => (modeWeight n ^ s * ‖f n‖ ^ 2 + modeWeight n ^ (-s)) / 2 :=
    (hf.add hS).div_const 2
  have hsum := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpt hmaj
  refine ⟨hsum, (hsum.tsum_le_tsum hpt hmaj).trans (le_of_eq ?_)⟩
  rw [tsum_div_const, hf.tsum_add hS]

/-- Uniform absolute summability of the Fourier coefficients of normalized Bloch
eigenfunctions of an `L²` potential, over the zone and over eigenvalues below `μ`. -/
theorem eigen_coeff_uniform (L : Lattice) {v : Cell → ℝ} (hv : MemLp v 2 μcell) (μ : ℝ) :
    ∃ M : ℝ, ∀ κ ∈ BZ, ∀ (φ : Cell → ℂ) (ε : ℝ), IsWeakEigen L v κ φ ε →
      (∫ x, ‖φ x‖ ^ 2 ∂μcell) = 1 → ε ≤ μ →
      Summable (fun n => ‖coeff φ n‖) ∧ (∑' n, ‖coeff φ n‖) ≤ M := by
  obtain ⟨C, hC, hb⟩ := Uniqueness.l2_bloch_form_bound L hv (ε := 1 / 2) (by norm_num)
  obtain ⟨K1, hK1⟩ := kernel_bound (α := 3 / 4) (β := 1) (p := 5 / 2) (q := 5 / 3)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨K2, hK2⟩ := kernel_bound (α := 3 / 8) (β := 5 / 4) (p := 5) (q := 5 / 4)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hK1' : ∀ j : Modes,
      Summable (fun k => modeWeight (k + j) ^ (-(3 / 4 : ℝ)) * modeWeight k ^ (-(1 : ℝ))) ∧
      (∑' k, modeWeight (k + j) ^ (-(3 / 4 : ℝ)) * modeWeight k ^ (-(1 : ℝ))) ≤ K1 := hK1
  have hK0 (K a t : ℝ) (h : ∀ j : Modes,
      Summable (fun k => modeWeight (k + j) ^ (-t) * modeWeight k ^ (-a)) ∧
      (∑' k, modeWeight (k + j) ^ (-t) * modeWeight k ^ (-a)) ≤ K) : 0 ≤ K :=
    (tsum_nonneg fun k => mul_nonneg (Real.rpow_nonneg (modeWeight_pos _).le _)
      (Real.rpow_nonneg (modeWeight_pos k).le _)).trans (h 0).2
  have hK10 := hK0 K1 1 (3 / 4) hK1'
  have hK20 := hK0 K2 (5 / 4) (3 / 8) hK2
  set kc := kinCoercConst L with hkc
  have hkc0 : 0 < kc := kinCoercConst_pos L
  set N := ∫ x, ‖(v x : ℂ)‖ ^ 2 ∂μcell with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  set D := |μ| + C with hD
  set R := 1 + 2 * (7 * kc + D) / kc with hR
  set B1 := (2 * |μ| + 2 * C + 7 * kc) / kc with hB1
  set B2 := 4 / kc ^ 2 * (B1 * (N * K1)) + R ^ 2 with hB2
  set B3 := 4 / kc ^ 2 * (B2 * (N * K2)) + R ^ 2 with hB3
  refine ⟨(B3 + ∑' n, modeWeight n ^ (-(13 / 8 : ℝ))) / 2, ?_⟩
  intro κ hκ φ ε he hn hεμ
  have hH1 : MemH1 φ := he.1.1
  have hφ2 : MemLp φ 2 μcell := hH1.1
  -- energy bounds
  have hform := congrArg Complex.re (he.2 φ he.1)
  rw [Complex.re_ofReal_mul, Uniqueness.inner2_self_re hφ2, hn, mul_one] at hform
  obtain ⟨hiv, hfr⟩ := Uniqueness.form_self_re L v κ hv.aestronglyMeasurable he.1
  obtain ⟨_, hpot⟩ := hb κ hκ φ hH1
  rw [hn, mul_one] at hpot
  have hneg : -(∫ x, |v x| * ‖φ x‖ ^ 2 ∂μcell) ≤ ∫ x, v x * ‖φ x‖ ^ 2 ∂μcell := by
    rw [← integral_neg]
    exact integral_mono_ae he.1.2.neg hiv (Eventually.of_forall fun x => by
      change -(|v x| * ‖φ x‖ ^ 2) ≤ v x * ‖φ x‖ ^ 2
      nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (v x)) (sq_nonneg ‖φ x‖)])
  have hkin0 : 0 ≤ (kinForm L κ φ φ).re :=
    (Uniqueness.hasSum_kinetic_norm_sq L κ hH1).nonneg fun n => mul_nonneg (kin_nonneg L κ n) (sq_nonneg _)
  have hkin : (kinForm L κ φ φ).re ≤ 2 * |μ| + 2 * C := by
    have := le_abs_self μ; linarith
  have hεD : |ε| ≤ D := by
    rw [abs_le]; constructor <;> linarith [le_abs_self μ, abs_nonneg μ]
  -- H¹
  have hfree := Uniqueness.kinetic_h1_coercive L hκ hH1
  rw [hn, mul_one] at hfree
  have hA1s : Summable fun k => modeWeight k ^ (1 : ℝ) * ‖coeff φ k‖ ^ 2 := by
    simpa only [Real.rpow_one, modeWeight] using hH1.2
  have hA1 : (∑' k, modeWeight k ^ (1 : ℝ) * ‖coeff φ k‖ ^ 2) ≤ B1 := by
    simp only [Real.rpow_one, modeWeight]
    rw [hB1, le_div_iff₀ hkc0]
    linarith
  have hA10 : 0 ≤ ∑' k, modeWeight k ^ (1 : ℝ) * ‖coeff φ k‖ ^ 2 :=
    tsum_nonneg fun k => mul_nonneg (Real.rpow_nonneg (modeWeight_pos k).le _) (sq_nonneg _)
  have heq := eigen_coeff (hv.integrable one_le_two) he
  -- first step
  obtain ⟨s1, t1⟩ := bootstrap_step hv hφ2 zero_le_one hK1' hA1s
  obtain ⟨s2, t2⟩ := lift_step L hκ hφ2 heq (by norm_num) s1 hεD
  rw [hn, mul_one, show (2 : ℝ) - 3 / 4 = 5 / 4 by norm_num] at t2
  rw [show (2 : ℝ) - 3 / 4 = 5 / 4 by norm_num] at s2
  have hA2 : (∑' n, modeWeight n ^ (5 / 4 : ℝ) * ‖coeff φ n‖ ^ 2) ≤ B2 := by
    refine t2.trans ?_
    rw [hB2]
    gcongr
    exact t1.trans (mul_le_mul_of_nonneg_right hA1 (mul_nonneg hN0 hK10))
  -- second step
  obtain ⟨s3, t3⟩ := bootstrap_step hv hφ2 (by norm_num) hK2 s2
  obtain ⟨s4, t4⟩ := lift_step L hκ hφ2 heq (by norm_num) s3 hεD
  rw [hn, mul_one, show (2 : ℝ) - 3 / 8 = 13 / 8 by norm_num] at t4
  rw [show (2 : ℝ) - 3 / 8 = 13 / 8 by norm_num] at s4
  have hA3 : (∑' n, modeWeight n ^ (13 / 8 : ℝ) * ‖coeff φ n‖ ^ 2) ≤ B3 := by
    refine t4.trans ?_
    rw [hB3]
    gcongr
    exact t3.trans (mul_le_mul_of_nonneg_right hA2 (mul_nonneg hN0 hK20))
  obtain ⟨hs, ht⟩ := summable_norm_of_weighted (s := 13 / 8) (by norm_num) s4
  exact ⟨hs, ht.trans (by linarith)⟩

/-- The absolutely convergent Fourier series of a cell function. -/
def fourierRep (f : Cell → ℂ) (θ : Cell) : ℂ := ∑' n : Modes, coeff f n * UnitAddTorus.mFourier n θ

theorem fourierRep_continuous {f : Cell → ℂ} (hs : Summable fun n => ‖coeff f n‖) :
    Continuous (fourierRep f) :=
  continuous_tsum (fun n => continuous_const.mul (UnitAddTorus.mFourier n).continuous)
    hs fun n θ => by rw [norm_mul, norm_mFourier_apply, mul_one]

theorem norm_fourierRep_le {f : Cell → ℂ} (hs : Summable fun n => ‖coeff f n‖) (θ : Cell) :
    ‖fourierRep f θ‖ ≤ ∑' n, ‖coeff f n‖ := by
  have hs' : Summable (fun n : Modes => ‖coeff f n * UnitAddTorus.mFourier n θ‖) :=
    hs.congr fun n => by rw [norm_mul, norm_mFourier_apply, mul_one]
  refine (norm_tsum_le_tsum_norm hs').trans (le_of_eq ?_)
  exact tsum_congr fun n => by rw [norm_mul, norm_mFourier_apply, mul_one]

/-- An `L²` cell function with absolutely summable coefficients equals its Fourier series
almost everywhere. -/
theorem ae_eq_fourierRep {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (hs : Summable fun n => ‖coeff f n‖) : f =ᵐ[μcell] fourierRep f := by
  have hc := fourierRep_continuous hs
  have hb : ∀ θ, ‖fourierRep f θ‖ ≤ ∑' n, ‖coeff f n‖ := norm_fourierRep_le hs
  have hg2 : MemLp (fourierRep f) 2 μcell :=
    MemLp.of_bound hc.aestronglyMeasurable _ (Eventually.of_forall hb)
  have hcoeff : ∀ m, coeff (fourierRep f) m = coeff f m := by
    intro m
    unfold coeff fourierRep
    have hmul : (fun θ : Cell => UnitAddTorus.mFourier (-m) θ *
        ∑' n : Modes, coeff f n * UnitAddTorus.mFourier n θ) =
        fun θ => ∑' n : Modes,
          UnitAddTorus.mFourier (-m) θ * (coeff f n * UnitAddTorus.mFourier n θ) := by
      ext θ
      have hterm : Summable (fun n : Modes => coeff f n * UnitAddTorus.mFourier n θ) :=
        Summable.of_norm_bounded hs fun n => by rw [norm_mul, norm_mFourier_apply, mul_one]
      exact (hterm.tsum_mul_left _).symm
    rw [hmul, integral_tsum]
    · have hterm : ∀ n : Modes,
          (∫ θ : Cell, UnitAddTorus.mFourier (-m) θ *
            (coeff f n * UnitAddTorus.mFourier n θ) ∂μcell) =
          if n = m then coeff f m else 0 := by
        intro n
        have hre : (fun θ : Cell => UnitAddTorus.mFourier (-m) θ *
            (coeff f n * UnitAddTorus.mFourier n θ)) =
            fun θ : Cell => coeff f n *
              (UnitAddTorus.mFourier (-m) θ * UnitAddTorus.mFourier n θ) := by
          ext θ; ring
        rw [hre, integral_const_mul]
        have hc : ∫ θ : Cell, UnitAddTorus.mFourier (-m) θ * UnitAddTorus.mFourier n θ ∂μcell =
            if n = m then (1 : ℂ) else 0 := by
          simpa [coeff] using coeff_mFourier n m |>.trans (by simp [eq_comm])
        rw [hc]
        split_ifs with h
        · subst h; ring
        · simp
      simp_rw [hterm, tsum_ite_eq]
      rfl
    · intro n
      exact ((UnitAddTorus.mFourier (-m)).continuous.mul
        (continuous_const.mul (UnitAddTorus.mFourier n).continuous)).aestronglyMeasurable
    · have hle : ∀ n : Modes,
          (∫⁻ θ : Cell, ‖UnitAddTorus.mFourier (-m) θ *
            (coeff f n * UnitAddTorus.mFourier n θ)‖ₑ ∂μcell) =
          ENNReal.ofReal ‖coeff f n‖ := by
        intro n
        have hconst : (fun θ : Cell => ‖UnitAddTorus.mFourier (-m) θ *
            (coeff f n * UnitAddTorus.mFourier n θ)‖ₑ) =
            fun _ => ENNReal.ofReal ‖coeff f n‖ := by
          ext θ
          rw [← ofReal_norm, norm_mul, norm_mul, norm_mFourier_apply, norm_mFourier_apply,
            one_mul, mul_one]
        rw [hconst, lintegral_const, measure_univ, mul_one]
      simp_rw [hle]
      exact hs.tsum_ofReal_lt_top.ne
  have hdiff : MemLp (fun θ => f θ - fourierRep f θ) 2 μcell := hf.sub hg2
  have hz : ∀ m, coeff (fun θ => f θ - fourierRep f θ) m = 0 := by
    intro m
    unfold coeff
    simp only [mul_sub]
    rw [integral_sub]
    · have h1 := hcoeff m
      unfold coeff at h1
      rw [h1, sub_self]
    · exact (hf.integrable one_le_two).bdd_mul
        (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (.of_forall fun x => (norm_mFourier_apply (-m) x).le)
    · exact (hg2.integrable one_le_two).bdd_mul
        (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (.of_forall fun x => (norm_mFourier_apply (-m) x).le)
  have h0 := Uniqueness.ae_zero_of_coeff_zero (hdiff.integrable one_le_two) hz
  filter_upwards [h0] with x hx
  exact sub_eq_zero.mp hx

end ThermalCrystals.Ground
