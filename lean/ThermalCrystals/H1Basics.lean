import ThermalCrystals.Rellich

/-!
# Thermal crystals: basic Fourier `H¹` and kinetic-form lemmas

This file proves linearity of Fourier coefficients on `L²`, closure of `MemH1` under addition
and complex scalar multiplication, and the basic summability and Hermitian properties of the
fibre kinetic form.
-/

open MeasureTheory Filter Topology Complex
open scoped ENNReal ComplexConjugate

noncomputable section

namespace ThermalCrystals

lemma coeff_add {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell)
    (n : Fin 3 → ℤ) : coeff (f + g) n = coeff f n + coeff g n := by
  have hm : AEStronglyMeasurable (fun θ => UnitAddTorus.mFourier (-n) θ) μcell :=
    (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
  have hbound : ∀ᵐ θ ∂μcell, ‖UnitAddTorus.mFourier (-n) θ‖ ≤ 1 :=
    Eventually.of_forall fun θ => (norm_mFourier_apply (-n) θ).le
  have hfint : Integrable (fun θ => UnitAddTorus.mFourier (-n) θ * f θ) μcell :=
    (hf.integrable (by norm_num)).bdd_mul hm hbound
  have hgint : Integrable (fun θ => UnitAddTorus.mFourier (-n) θ * g θ) μcell :=
    (hg.integrable (by norm_num)).bdd_mul hm hbound
  unfold coeff
  simp only [Pi.add_apply, mul_add]
  exact integral_add hfint hgint

lemma coeff_smul {f : Cell → ℂ} (_hf : MemLp f 2 μcell) (c : ℂ) (n : Fin 3 → ℤ) :
    coeff (c • f) n = c * coeff f n := by
  unfold coeff
  simp only [Pi.smul_apply, smul_eq_mul]
  have heq : (fun θ => UnitAddTorus.mFourier (-n) θ * (c * f θ)) =
      fun θ => c * (UnitAddTorus.mFourier (-n) θ * f θ) := by
    funext θ
    ring
  rw [heq, integral_const_mul]

lemma memH1_add {f g : Cell → ℂ} (hf : MemH1 f) (hg : MemH1 g) : MemH1 (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((hf.2.mul_left 2).add (hg.2.mul_left 2))
  rw [coeff_add hf.1 hg.1]
  have hw : 0 ≤ 1 + ∑ i, ((n i : ℝ)) ^ 2 := by positivity
  have hnorm : ‖coeff f n + coeff g n‖ ^ 2 ≤
      2 * ‖coeff f n‖ ^ 2 + 2 * ‖coeff g n‖ ^ 2 := by
    nlinarith [norm_add_le (coeff f n) (coeff g n),
      sq_nonneg (‖coeff f n‖ - ‖coeff g n‖), norm_nonneg (coeff f n + coeff g n)]
  calc
    (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n + coeff g n‖ ^ 2
        ≤ (1 + ∑ i, ((n i : ℝ)) ^ 2) *
          (2 * ‖coeff f n‖ ^ 2 + 2 * ‖coeff g n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm hw
    _ = 2 * ((1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) +
          2 * ((1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff g n‖ ^ 2) := by ring

lemma memH1_smul {f : Cell → ℂ} (hf : MemH1 f) (c : ℂ) : MemH1 (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  refine (hf.2.mul_left (‖c‖ ^ 2)).congr fun n => ?_
  rw [coeff_smul hf.1, norm_mul, mul_pow]
  ring

/-- A fixed-fibre bound for the kinetic symbol by the Fourier `H¹` weight. -/
lemma kin_le_weight (L : Lattice) (κ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    L.kin κ n ≤
      (4 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) *
        (1 + ∑ i, (κ i) ^ 2)) * (1 + ∑ i, ((n i : ℝ)) ^ 2) := by
  set u : Fin 3 → ℝ := fun i => (n i : ℝ) + κ i
  set w : Fin 3 → ℝ := (Matrix.transpose L.A⁻¹).mulVec u
  set K : ℝ := ∑ j, ∑ i, |L.A⁻¹ i j| ^ 2
  set Sn : ℝ := ∑ i, ((n i : ℝ)) ^ 2
  set Sκ : ℝ := ∑ i, (κ i) ^ 2
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hSn : 0 ≤ Sn := by dsimp only [Sn]; positivity
  have hSκ : 0 ≤ Sκ := by dsimp only [Sκ]; positivity
  have hkin : L.kin κ n = 2 * Real.pi ^ 2 * ∑ j, (w j) ^ 2 := by
    unfold Lattice.kin Lattice.momentum
    have hmul : ∀ j, (((2 * Real.pi) • w) j) ^ 2 = 4 * Real.pi ^ 2 * (w j) ^ 2 := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    change (1 / 2 : ℝ) * ∑ j, (((2 * Real.pi) • w) j) ^ 2 = _
    simp_rw [hmul, ← Finset.mul_sum]
    ring
  have hcoord (j : Fin 3) : w j = ∑ i, L.A⁻¹ i j * u i := by
    simp [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hcs (j : Fin 3) : (w j) ^ 2 ≤ (∑ i, |L.A⁻¹ i j| ^ 2) * ∑ i, (u i) ^ 2 := by
    rw [hcoord]
    simpa only [sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => L.A⁻¹ i j) u)
  have hsum_w : ∑ j, (w j) ^ 2 ≤ K * ∑ i, (u i) ^ 2 := by
    calc
      ∑ j, (w j) ^ 2 ≤ ∑ j, (∑ i, |L.A⁻¹ i j| ^ 2) * ∑ i, (u i) ^ 2 :=
        Finset.sum_le_sum fun j _ => hcs j
      _ = K * ∑ i, (u i) ^ 2 := by rw [Finset.sum_mul]
  have hu : ∑ i, (u i) ^ 2 ≤ 2 * (1 + Sκ) * (1 + Sn) := by
    have hpoint (i : Fin 3) : (u i) ^ 2 ≤ 2 * ((n i : ℝ)) ^ 2 + 2 * (κ i) ^ 2 := by
      dsimp only [u]
      nlinarith [sq_nonneg ((n i : ℝ) - κ i)]
    calc
      ∑ i, (u i) ^ 2 ≤ ∑ i, (2 * ((n i : ℝ)) ^ 2 + 2 * (κ i) ^ 2) :=
        Finset.sum_le_sum fun i _ => hpoint i
      _ = 2 * Sn + 2 * Sκ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Sn, Sκ]
      _ ≤ 2 * (1 + Sκ) * (1 + Sn) := by nlinarith [mul_nonneg hSn hSκ]
  calc
    L.kin κ n = 2 * Real.pi ^ 2 * ∑ j, (w j) ^ 2 := hkin
    _ ≤ 2 * Real.pi ^ 2 * (K * ∑ i, (u i) ^ 2) := by gcongr
    _ ≤ 2 * Real.pi ^ 2 * (K * (2 * (1 + Sκ) * (1 + Sn))) := by gcongr
    _ = (4 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) *
        (1 + ∑ i, (κ i) ^ 2)) * (1 + ∑ i, ((n i : ℝ)) ^ 2) := by
      dsimp only [K, Sn, Sκ]
      ring

/-- A bound for the kinetic symbol uniform over the reduced Brillouin zone. -/
lemma kin_le_weight_of_mem_BZ (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (n : Fin 3 → ℤ) :
    L.kin κ n ≤ (16 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2)) *
      (1 + ∑ i, ((n i : ℝ)) ^ 2) := by
  refine (kin_le_weight L κ n).trans ?_
  have hSκ : ∑ i, (κ i) ^ 2 ≤ 3 := by
    calc
      ∑ i, (κ i) ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hκ i (Set.mem_univ i)
        nlinarith [hi.1, hi.2]
      _ = 3 := by norm_num
  have hw : 0 ≤ 1 + ∑ i, ((n i : ℝ)) ^ 2 := by positivity
  have hK : 0 ≤ ∑ j, ∑ i, |L.A⁻¹ i j| ^ 2 := by positivity
  have hconst : 4 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) *
      (1 + ∑ i, (κ i) ^ 2) ≤ 16 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) := by
    calc
      4 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) * (1 + ∑ i, (κ i) ^ 2)
          ≤ 4 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) * 4 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 16 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) := by ring
  exact mul_le_mul_of_nonneg_right hconst hw

/-- The Fourier series defining `kinForm` is absolutely summable on `MemH1`. -/
theorem summable_kinForm (L : Lattice) (κ : Fin 3 → ℝ) {f g : Cell → ℂ}
    (hf : MemH1 f) (hg : MemH1 g) :
    Summable fun n : Fin 3 → ℤ =>
      (L.kin κ n : ℂ) * (starRingEnd ℂ (coeff f n) * coeff g n) := by
  let C : ℝ := 4 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) *
    (1 + ∑ i, (κ i) ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hbound (n : Fin 3 → ℤ) :
      L.kin κ n ≤ C * (1 + ∑ i, ((n i : ℝ)) ^ 2) := kin_le_weight L κ n
  refine Summable.of_norm_bounded ((hf.2.mul_left (C / 2)).add (hg.2.mul_left (C / 2)))
    fun n => ?_
  have hk : 0 ≤ L.kin κ n := by unfold Lattice.kin; positivity
  have hw : 0 ≤ 1 + ∑ i, ((n i : ℝ)) ^ 2 := by positivity
  calc
    ‖(L.kin κ n : ℂ) * (starRingEnd ℂ (coeff f n) * coeff g n)‖ =
        L.kin κ n * ‖coeff f n‖ * ‖coeff g n‖ := by
      simp [Real.norm_eq_abs, abs_of_nonneg hk, mul_assoc]
    _ = L.kin κ n * (‖coeff f n‖ * ‖coeff g n‖) := by ring
    _ ≤ (C * (1 + ∑ i, ((n i : ℝ)) ^ 2)) * (‖coeff f n‖ * ‖coeff g n‖) :=
      mul_le_mul_of_nonneg_right (hbound n) (by positivity)
    _ ≤ C / 2 * ((1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) +
          C / 2 * ((1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff g n‖ ^ 2) := by
      have hyoung : ‖coeff f n‖ * ‖coeff g n‖ ≤
          (‖coeff f n‖ ^ 2 + ‖coeff g n‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖coeff f n‖ - ‖coeff g n‖)]
      have h := mul_le_mul_of_nonneg_left hyoung (mul_nonneg hC hw)
      nlinarith

/-- The kinetic form is conjugate symmetric on `MemH1`. -/
theorem kinForm_conj (L : Lattice) (κ : Fin 3 → ℝ) {f g : Cell → ℂ}
    (_hf : MemH1 f) (_hg : MemH1 g) : kinForm L κ g f = conj (kinForm L κ f g) := by
  unfold kinForm
  rw [RCLike.conj_tsum]
  apply tsum_congr
  intro n
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- The diagonal kinetic form is real and nonnegative on `MemH1`. -/
theorem kinForm_self_nonneg (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) : (kinForm L κ f f).im = 0 ∧ 0 ≤ (kinForm L κ f f).re := by
  have hs : Summable fun n : Fin 3 → ℤ =>
      (L.kin κ n : ℂ) * (starRingEnd ℂ (coeff f n) * coeff f n) :=
    summable_kinForm L κ hf hf
  have hterm (n : Fin 3 → ℤ) :
      (L.kin κ n : ℂ) * (starRingEnd ℂ (coeff f n) * coeff f n) =
        ((L.kin κ n * ‖coeff f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    norm_cast
  constructor
  · unfold kinForm
    rw [im_tsum hs]
    calc
      (∑' n, ((L.kin κ n : ℂ) *
          (starRingEnd ℂ (coeff f n) * coeff f n)).im) = ∑' _n : Fin 3 → ℤ, (0 : ℝ) :=
        tsum_congr fun n => by rw [hterm, Complex.ofReal_im]
      _ = 0 := tsum_zero
  · unfold kinForm
    rw [re_tsum hs]
    apply tsum_nonneg
    intro n
    rw [hterm]
    simp only [Complex.ofReal_re]
    have hk : 0 ≤ L.kin κ n := by unfold Lattice.kin; positivity
    positivity

/-- The diagonal kinetic form is bounded by the Fourier `H¹` weight, uniformly on `BZ`. -/
theorem kinForm_self_le (L : Lattice) :
    ∃ C : ℝ, ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
      (kinForm L κ f f).re ≤
        C * (∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) := by
  refine ⟨16 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2), ?_⟩
  intro κ hκ f hf
  have hs : Summable fun n : Fin 3 → ℤ =>
      (L.kin κ n : ℂ) * (starRingEnd ℂ (coeff f n) * coeff f n) :=
    summable_kinForm L κ hf hf
  have hterm (n : Fin 3 → ℤ) :
      (L.kin κ n : ℂ) * (starRingEnd ℂ (coeff f n) * coeff f n) =
        ((L.kin κ n * ‖coeff f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    norm_cast
  have hreal : Summable fun n : Fin 3 → ℤ => L.kin κ n * ‖coeff f n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (hf.2.mul_left (16 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2)))
    · have hk : 0 ≤ L.kin κ n := by unfold Lattice.kin; positivity
      positivity
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (kin_le_weight_of_mem_BZ L hκ n) (sq_nonneg ‖coeff f n‖)
  unfold kinForm
  rw [re_tsum hs]
  calc
    (∑' n, ((L.kin κ n : ℂ) * (starRingEnd ℂ (coeff f n) * coeff f n)).re) =
        ∑' n, L.kin κ n * ‖coeff f n‖ ^ 2 :=
      tsum_congr fun n => by rw [hterm, Complex.ofReal_re]
    _ ≤ ∑' n, (16 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2)) *
          ((1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) := by
      refine Summable.tsum_le_tsum (fun n => ?_) hreal
        (hf.2.mul_left (16 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2)))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (kin_le_weight_of_mem_BZ L hκ n) (sq_nonneg ‖coeff f n‖)
    _ = (16 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2)) *
        (∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) := tsum_mul_left

end ThermalCrystals
