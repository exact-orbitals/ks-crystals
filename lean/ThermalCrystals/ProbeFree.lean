import ThermalCrystals.Probes

/-!
# Thermal crystals probe: free electrons and constant density

Substantive non-vacuity probe for `ThermalCrystals.Defs`: the zero potential `v = 0` has the
multivariate Fourier modes as a weak `Eigenbasis` (`freeEigenbasis`) at every quasi-momentum `κ`
with eigenvalues `L.kin κ n`, and for every `β > 0` and `μ : ℝ` it represents a strictly positive
constant density `ρ₀` in both `BlochFDRep` and `GridFDRep` (for every `G > 0`).
-/

open MeasureTheory Set Filter Topology Real Complex
open scoped ENNReal ComplexConjugate

noncomputable section

namespace ThermalCrystals

/-! ## Part 1: Enumeration of `ℤ³` and `freeEigenbasis` -/

section FreeEigenbasis

/-- Explicit equivalence between `Fin 3 → ℤ` and `ℤ × (ℤ × ℤ)`. -/
def fin3IntEquivProd : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) where
  toFun n := (n 0, (n 1, n 2))
  invFun p i := if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
  left_inv n := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl

/-- Fixed enumeration `ℕ ≃ (Fin 3 → ℤ)`. -/
def freeEnum : ℕ ≃ (Fin 3 → ℤ) :=
  (Denumerable.eqv (ℤ × (ℤ × ℤ))).symm.trans fin3IntEquivProd.symm

lemma norm_mFourier_apply (n : Fin 3 → ℤ) (θ : Cell) :
    ‖UnitAddTorus.mFourier n θ‖ = 1 := by
  simp [UnitAddTorus.mFourier, UnitAddCircle]

lemma inner2_mFourier (m n : Fin 3 → ℤ) :
    inner2 (fun θ => UnitAddTorus.mFourier m θ) (fun θ => UnitAddTorus.mFourier n θ) =
      if m = n then 1 else 0 := by
  let μT : Measure (UnitAddTorus (Fin 3)) := Measure.pi fun _ => AddCircle.haarAddCircle
  have h1 : inner2 (fun θ => UnitAddTorus.mFourier m θ) (fun θ => UnitAddTorus.mFourier n θ) =
      ∫ θ, conj ((UnitAddTorus.mFourierLp (d := Fin 3) 2 m : Cell → ℂ) θ) *
        (UnitAddTorus.mFourierLp (d := Fin 3) 2 n : Cell → ℂ) θ ∂μT := by
    change ∫ θ, starRingEnd ℂ (UnitAddTorus.mFourier m θ) * UnitAddTorus.mFourier n θ ∂μT = _
    refine integral_congr_ae ?_
    filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 m,
      UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n] with θ hm hn
    rw [hm, hn]
  have horth := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 3))) m n
  have hinner : @inner ℂ (Lp ℂ 2 μT) _
      (UnitAddTorus.mFourierLp (d := Fin 3) 2 m) (UnitAddTorus.mFourierLp (d := Fin 3) 2 n) =
      ∫ θ, conj ((UnitAddTorus.mFourierLp (d := Fin 3) 2 m : Cell → ℂ) θ) *
        (UnitAddTorus.mFourierLp (d := Fin 3) 2 n : Cell → ℂ) θ ∂μT := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards with θ
    simp [RCLike.inner_apply, mul_comm]
  rw [h1, ← hinner]
  exact horth

lemma coeff_mFourier (m n : Fin 3 → ℤ) :
    coeff (fun θ => UnitAddTorus.mFourier m θ) n = if n = m then 1 else 0 := by
  have h : coeff (fun θ => UnitAddTorus.mFourier m θ) n =
      inner2 (fun θ => UnitAddTorus.mFourier n θ) (fun θ => UnitAddTorus.mFourier m θ) := by
    unfold coeff inner2
    congr 1; funext θ
    rw [UnitAddTorus.mFourier_neg]
  rw [h, inner2_mFourier]

lemma inner2_eq_coeff (n : Fin 3 → ℤ) (ψ : Cell → ℂ) :
    inner2 (fun θ => UnitAddTorus.mFourier n θ) ψ = coeff ψ n := by
  unfold inner2 coeff
  congr 1; funext θ
  rw [UnitAddTorus.mFourier_neg]

lemma memH1_mFourier (m : Fin 3 → ℤ) : MemH1 (fun θ => UnitAddTorus.mFourier m θ) := by
  refine ⟨?_, ?_⟩
  · refine MemLp.of_bound ((UnitAddTorus.mFourier m).continuous.aestronglyMeasurable) 1 ?_
    filter_upwards with θ
    rw [norm_mFourier_apply]
  · have h_eq : (fun n : Fin 3 → ℤ => (1 + ∑ i, ((n i : ℝ)) ^ 2) *
        ‖coeff (fun θ => UnitAddTorus.mFourier m θ) n‖ ^ 2) =
        fun n => if n = m then (1 + ∑ i, ((m i : ℝ)) ^ 2) else 0 := by
      funext n
      rw [coeff_mFourier]
      split_ifs with h
      · subst h; simp
      · simp
    rw [h_eq]
    exact (hasSum_ite_eq m (1 + ∑ i : Fin 3, ((m i : ℝ)) ^ 2)).summable

lemma formDom_zero_mFourier (m : Fin 3 → ℤ) : FormDom 0 (fun θ => UnitAddTorus.mFourier m θ) := by
  refine ⟨memH1_mFourier m, ?_⟩
  simp

lemma isWeakEigen_zero_mFourier (L : Lattice) (κ : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    IsWeakEigen L 0 κ (fun θ => UnitAddTorus.mFourier m θ) (L.kin κ m) := by
  refine ⟨formDom_zero_mFourier m, fun ψ _ => ?_⟩
  unfold form kinForm
  have hzero : ∫ θ, ((0 : Cell → ℝ) θ : ℂ) *
      (starRingEnd ℂ (UnitAddTorus.mFourier m θ) * ψ θ) ∂μcell = 0 := by
    simp
  rw [hzero, add_zero]
  have h_eq : (fun n : Fin 3 → ℤ => (L.kin κ n : ℂ) *
      (starRingEnd ℂ (coeff (fun θ => UnitAddTorus.mFourier m θ) n) * coeff ψ n)) =
      fun n => if n = m then (L.kin κ m : ℂ) * coeff ψ m else 0 := by
    funext n
    rw [coeff_mFourier]
    split_ifs with h
    · subst h; simp
    · simp
  rw [h_eq, tsum_ite_eq, inner2_eq_coeff]

/-- **Free-electron eigenbasis** for the zero potential at reduced quasi-momentum `κ`, with
orbitals `θ ↦ mFourier (freeEnum i) θ` and eigenvalues `L.kin κ (freeEnum i)`. -/
def freeEigenbasis (L : Lattice) (κ : Fin 3 → ℝ) : Eigenbasis L 0 κ where
  φ i θ := UnitAddTorus.mFourier (freeEnum i) θ
  ε i := L.kin κ (freeEnum i)
  memL2 i := (memH1_mFourier (freeEnum i)).1
  orthonormal i j := by
    rw [inner2_mFourier]
    simp [freeEnum.apply_eq_iff_eq]
  complete f hf hperp := by
    let μT : Measure (UnitAddTorus (Fin 3)) := Measure.pi fun _ => AddCircle.haarAddCircle
    have hfT : MemLp f 2 μT := hf
    set F : Lp ℂ 2 μT := hfT.toLp f with hFdef
    have hFae : (F : Cell → ℂ) =ᵐ[μT] f := hfT.coeFn_toLp
    have hrepr : ∀ n : Fin 3 → ℤ, (UnitAddTorus.mFourierBasis (d := Fin 3)).repr F n = 0 := by
      intro n
      have hbr := UnitAddTorus.mFourierBasis_repr (d := Fin 3) F n
      have hcoeff : UnitAddTorus.mFourierCoeff (F : Cell → ℂ) n =
          inner2 (fun θ => UnitAddTorus.mFourier n θ) f := by
        unfold UnitAddTorus.mFourierCoeff inner2
        change ∫ θ, UnitAddTorus.mFourier (-n) θ • (F : Cell → ℂ) θ ∂μT =
          ∫ θ, starRingEnd ℂ (UnitAddTorus.mFourier n θ) * f θ ∂μT
        refine integral_congr_ae ?_
        filter_upwards [hFae] with θ hθ
        rw [hθ, UnitAddTorus.mFourier_neg, smul_eq_mul]
      rw [hbr, hcoeff]
      simpa [freeEnum.apply_symm_apply] using hperp (freeEnum.symm n)
    have hF0 : F = 0 := by
      apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
      ext n
      simp [hrepr n]
    have h0ae : (F : Cell → ℂ) =ᵐ[μT] 0 := by
      rw [hF0]
      exact Lp.coeFn_zero ℂ 2 μT
    exact hFae.symm.trans h0ae
  eigen i := isWeakEigen_zero_mFourier L κ (freeEnum i)

end FreeEigenbasis

/-! ## Part 2: Uniform summability of `fd β μ (L.kin κ n)` over `κ ∈ BZ` -/

section UniformSummability

/-- Frobenius norm squared of `L.A`, which is strictly positive since `L.A.det ≠ 0`. -/
def frobSq (L : Lattice) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (L.A j i) ^ 2

lemma frobSq_pos (L : Lattice) : 0 < frobSq L := by
  have hnn : 0 ≤ frobSq L := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine lt_of_le_of_ne hnn ?_
  intro h0
  have hzero : ∀ i j : Fin 3, L.A j i = 0 := by
    intro i j
    have hi : ∑ j' : Fin 3, (L.A j' i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
        h0.symm i (Finset.mem_univ i)
    have hij : (L.A j i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  have hA0 : L.A = 0 := by
    ext j i; exact hzero i j
  apply L.det_ne_zero
  rw [hA0, Matrix.det_zero]

/-- Kinetic coercivity constant `π² / frobSq L > 0`. -/
def kinCoercConst (L : Lattice) : ℝ := Real.pi ^ 2 / frobSq L

lemma kinCoercConst_pos (L : Lattice) : 0 < kinCoercConst L := by
  unfold kinCoercConst
  have := Real.pi_pos
  have := frobSq_pos L
  positivity

/-- Uniform quadratic lower bound on `L.kin κ n` for `κ ∈ BZ`. -/
lemma kin_ge_of_mem_BZ (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (n : Fin 3 → ℤ) :
    kinCoercConst L * (∑ i : Fin 3, (n i : ℝ) ^ 2) - 6 * kinCoercConst L ≤ L.kin κ n := by
  set u : Fin 3 → ℝ := fun i => (n i : ℝ) + κ i
  set w : Fin 3 → ℝ := (Matrix.transpose L.A⁻¹).mulVec u
  have hu : u = (Matrix.transpose L.A).mulVec w := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ L.det_ne_zero.isUnit, Matrix.transpose_one, Matrix.one_mulVec]
  have hcs : ∀ i : Fin 3, (u i) ^ 2 ≤ (∑ j : Fin 3, (L.A j i) ^ 2) * ∑ j : Fin 3, (w j) ^ 2 := by
    intro i
    have hi : u i = ∑ j : Fin 3, L.A j i * w j := by
      conv_lhs => rw [hu]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hi]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => L.A j i) w
  have hsum_u : ∑ i : Fin 3, (u i) ^ 2 ≤ frobSq L * ∑ j : Fin 3, (w j) ^ 2 := by
    calc ∑ i : Fin 3, (u i) ^ 2
        ≤ ∑ i : Fin 3, (∑ j : Fin 3, (L.A j i) ^ 2) * ∑ j : Fin 3, (w j) ^ 2 :=
          Finset.sum_le_sum fun i _ => hcs i
      _ = frobSq L * ∑ j : Fin 3, (w j) ^ 2 := (Finset.sum_mul _ _ _).symm
  have hkin : L.kin κ n = 2 * Real.pi ^ 2 * ∑ j : Fin 3, (w j) ^ 2 := by
    unfold Lattice.kin Lattice.momentum
    have hmul : ∀ j : Fin 3,
        (((2 * Real.pi) • (Matrix.transpose L.A⁻¹).mulVec u) j) ^ 2 =
          4 * Real.pi ^ 2 * (w j) ^ 2 := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, w]
      ring
    change (1 / 2 : ℝ) * ∑ j : Fin 3,
        (((2 * Real.pi) • (Matrix.transpose L.A⁻¹).mulVec u) j) ^ 2 = _
    simp_rw [hmul, ← Finset.mul_sum]
    ring
  have hfrob : 0 < frobSq L := frobSq_pos L
  have hpi : 2 * kinCoercConst L * ∑ i : Fin 3, (u i) ^ 2 ≤ L.kin κ n := by
    rw [hkin]
    unfold kinCoercConst
    have h1 : (Real.pi ^ 2 / frobSq L) * ∑ i : Fin 3, (u i) ^ 2 ≤
        Real.pi ^ 2 * ∑ j : Fin 3, (w j) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hfrob]
      nlinarith [Real.pi_pos]
    linarith
  have hκ_sq : ∀ i : Fin 3, (1 / 2 : ℝ) * (n i : ℝ) ^ 2 - 1 ≤ (u i) ^ 2 := by
    intro i
    have hmem := hκ i (Set.mem_univ i)
    have hle1 : (κ i) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ κ i := hmem.1
      have h1 : κ i < 1 := hmem.2
      nlinarith
    have h2 : (1 / 2 : ℝ) * (n i : ℝ) ^ 2 - (κ i) ^ 2 ≤ ((n i : ℝ) + κ i) ^ 2 := by
      nlinarith [sq_nonneg ((n i : ℝ) + 2 * κ i)]
    linarith
  have hsum_n : (1 / 2 : ℝ) * ∑ i : Fin 3, (n i : ℝ) ^ 2 - 3 ≤ ∑ i : Fin 3, (u i) ^ 2 := by
    calc (1 / 2 : ℝ) * ∑ i : Fin 3, (n i : ℝ) ^ 2 - 3
        = ∑ _i : Fin 3, ((1 / 2 : ℝ) * (n _i : ℝ) ^ 2 - 1) := by
          simp [Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ i : Fin 3, (u i) ^ 2 := Finset.sum_le_sum fun i _ => hκ_sq i
  have hc0 : 0 < kinCoercConst L := kinCoercConst_pos L
  nlinarith

lemma fd_le_two_exp (β μ ε : ℝ) :
    fd β μ ε ≤ 2 * Real.exp (β * μ) * Real.exp (-(β * ε)) := by
  unfold fd
  have hexp_pos : 0 < Real.exp (β * (ε - μ)) := Real.exp_pos _
  have hden : Real.exp (β * (ε - μ)) ≤ 1 + Real.exp (β * (ε - μ)) := by linarith
  calc 2 / (1 + Real.exp (β * (ε - μ)))
      ≤ 2 / Real.exp (β * (ε - μ)) := div_le_div_of_nonneg_left (by norm_num) hexp_pos hden
    _ = 2 * Real.exp (-(β * (ε - μ))) := by rw [div_eq_mul_inv, Real.exp_neg]
    _ = 2 * Real.exp (β * μ) * Real.exp (-(β * ε)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Exponential-quadratic series on `ℤ` is summable for `a > 0`. -/
lemma summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ => Real.exp (-(a * (k : ℝ) ^ 2)) := by
  have hnat : Summable fun n : ℕ => Real.exp (-a) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hcomp : Summable fun k : ℤ => Real.exp (-a) ^ k.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine hnat.congr fun n => ?_
      simp
    · refine hnat.congr fun n => ?_
      simp
  refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_) hcomp
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hle : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hsq : (k.natAbs : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [← hsq]
    have h1 : (k.natAbs : ℕ) ≤ (k.natAbs : ℕ) ^ 2 := Nat.le_self_pow (by decide) _
    exact_mod_cast h1
  nlinarith

/-- Product of `exp (-a k²)` over `Fin 3 → ℤ` is summable for `a > 0`. -/
lemma summable_prod_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable fun n : Fin 3 → ℤ => ∏ i : Fin 3, Real.exp (-(a * (n i : ℝ) ^ 2)) := by
  have h1 := summable_exp_neg_mul_int_sq ha
  have h23 : Summable fun p : ℤ × ℤ =>
      Real.exp (-(a * (p.1 : ℝ) ^ 2)) * Real.exp (-(a * (p.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h123 : Summable fun p : ℤ × (ℤ × ℤ) =>
      Real.exp (-(a * (p.1 : ℝ) ^ 2)) *
        Real.exp (-(a * (p.2.1 : ℝ) ^ 2)) * Real.exp (-(a * (p.2.2 : ℝ) ^ 2)) := by
    simpa [mul_assoc] using h1.mul_of_nonneg h23 (fun _ => (Real.exp_pos _).le)
      (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have h_sum : Summable fun n : Fin 3 → ℤ =>
      Real.exp (-(a * (n 0 : ℝ) ^ 2)) *
        Real.exp (-(a * (n 1 : ℝ) ^ 2)) * Real.exp (-(a * (n 2 : ℝ) ^ 2)) :=
    (fin3IntEquivProd.summable_iff (f := fun p : ℤ × (ℤ × ℤ) =>
      Real.exp (-(a * (p.1 : ℝ) ^ 2)) *
        Real.exp (-(a * (p.2.1 : ℝ) ^ 2)) * Real.exp (-(a * (p.2.2 : ℝ) ^ 2)))).mpr h123
  refine h_sum.congr fun n => ?_
  rw [Fin.prod_univ_three]

/-- Uniform majorant on `BZ` for `n ↦ fd β μ (L.kin κ n)`. -/
def fdMajorant (L : Lattice) (β μ : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  (2 * Real.exp (β * (μ + 6 * kinCoercConst L))) *
    ∏ i : Fin 3, Real.exp (-(β * kinCoercConst L * (n i : ℝ) ^ 2))

lemma fdMajorant_summable (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    Summable (fdMajorant L β μ) := by
  unfold fdMajorant
  have ha : 0 < β * kinCoercConst L := mul_pos hβ (kinCoercConst_pos L)
  exact (summable_prod_exp_neg_mul_sq ha).mul_left _

lemma fd_kin_le_fdMajorant (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (n : Fin 3 → ℤ) :
    fd β μ (L.kin κ n) ≤ fdMajorant L β μ n := by
  have hlb := kin_ge_of_mem_BZ L hκ n
  have hfd := fd_le_two_exp β μ (L.kin κ n)
  have hexp_le : Real.exp (-(β * L.kin κ n)) ≤
      Real.exp (6 * β * kinCoercConst L) *
        ∏ i : Fin 3, Real.exp (-(β * kinCoercConst L * (n i : ℝ) ^ 2)) := by
    have hprod : ∏ i : Fin 3, Real.exp (-(β * kinCoercConst L * (n i : ℝ) ^ 2)) =
        Real.exp (-(β * kinCoercConst L * ∑ i : Fin 3, (n i : ℝ) ^ 2)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [hprod, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc fd β μ (L.kin κ n)
      ≤ 2 * Real.exp (β * μ) * Real.exp (-(β * L.kin κ n)) := hfd
    _ ≤ 2 * Real.exp (β * μ) * (Real.exp (6 * β * kinCoercConst L) *
          ∏ i : Fin 3, Real.exp (-(β * kinCoercConst L * (n i : ℝ) ^ 2))) := by
        gcongr
    _ = fdMajorant L β μ n := by
        unfold fdMajorant
        rw [show 2 * Real.exp (β * μ) * (Real.exp (6 * β * kinCoercConst L) *
            ∏ i : Fin 3, Real.exp (-(β * kinCoercConst L * (n i : ℝ) ^ 2))) =
            (2 * (Real.exp (β * μ) * Real.exp (6 * β * kinCoercConst L))) *
            ∏ i : Fin 3, Real.exp (-(β * kinCoercConst L * (n i : ℝ) ^ 2)) by ring]
        rw [← Real.exp_add]
        congr 3
        ring

/-- **Uniform summability over `κ ∈ BZ`**: for `β > 0`, `n ↦ fd β μ (L.kin κ n)` is summable at
every `κ ∈ BZ`, dominated uniformly by `fdMajorant L β μ`. -/
theorem summable_fd_kin_of_mem_BZ (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    Summable fun n : Fin 3 → ℤ => fd β μ (L.kin κ n) :=
  Summable.of_nonneg_of_le (fun _ => (fd_pos β μ _).le)
    (fun n => fd_kin_le_fdMajorant L hβ μ hκ n) (fdMajorant_summable L hβ μ)

end UniformSummability

/-! ## Part 3 and Part 4: Free-electron `BlochFDRep`, `GridFDRep`, and positivity -/

section FreeDensities

lemma fibreDensity_free (L : Lattice) (β μ : ℝ) (κ : Fin 3 → ℝ) (θ : Cell) :
    fibreDensity β μ (freeEigenbasis L κ) θ = ∑' n : Fin 3 → ℤ, fd β μ (L.kin κ n) := by
  unfold fibreDensity freeEigenbasis
  simp only [norm_mFourier_apply, one_pow, mul_one]
  exact freeEnum.tsum_eq (fun n => fd β μ (L.kin κ n))

/-- Free-electron zone-averaged density `ρ₀ = (1/vol) ∫_{BZ} ∑_n fd β μ (L.kin κ n) dκ`. -/
def freeDensity (L : Lattice) (β μ : ℝ) : ℝ :=
  L.vol⁻¹ * ∫ κ in BZ, ∑' n : Fin 3 → ℤ, fd β μ (L.kin κ n)

/-- Free-electron Γ-grid density for a mesh of size `G³`. -/
def freeGridDensity (L : Lattice) (β μ : ℝ) (G : ℕ) : ℝ :=
  L.vol⁻¹ * ((G : ℝ) ^ 3)⁻¹ * ∑ j : Fin 3 → Fin G, ∑' n : Fin 3 → ℤ, fd β μ (L.kin (gridPoint G j) n)

lemma vol_pos (L : Lattice) : 0 < L.vol := abs_pos.mpr L.det_ne_zero

lemma gridPoint_mem_BZ {G : ℕ} (hG : 0 < G) (j : Fin 3 → Fin G) : gridPoint G j ∈ BZ := by
  intro i _
  unfold gridPoint
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hG0]
  exact_mod_cast (j i).isLt

lemma continuous_kin (L : Lattice) (n : Fin 3 → ℤ) : Continuous fun κ : Fin 3 → ℝ => L.kin κ n := by
  unfold Lattice.kin Lattice.momentum
  fun_prop

lemma continuous_fd_kin (L : Lattice) (β μ : ℝ) (n : Fin 3 → ℤ) :
    Continuous fun κ : Fin 3 → ℝ => fd β μ (L.kin κ n) := by
  unfold fd
  refine continuous_const.div (continuous_const.add (Real.continuous_exp.comp ?_)) fun κ => ?_
  · exact continuous_const.mul ((continuous_kin L n).sub continuous_const)
  · exact (add_pos one_pos (Real.exp_pos _)).ne'

lemma measurableSet_BZ : MeasurableSet BZ := by
  unfold BZ
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_BZ : volume BZ = 1 := by
  unfold BZ
  rw [Real.volume_pi_Ico]
  simp

attribute [local instance] Measure.Subtype.measureSpace in
instance : IsProbabilityMeasure (volume : Measure BZ) :=
  ⟨(Measure.Subtype.volume_univ measurableSet_BZ.nullMeasurableSet).trans volume_BZ⟩

lemma integrableOn_freeSum_BZ (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    IntegrableOn (fun κ : Fin 3 → ℝ => ∑' n : Fin 3 → ℤ, fd β μ (L.kin κ n)) BZ volume := by
  set F : (Fin 3 → ℝ) → ℝ := fun κ => ∑' n : Fin 3 → ℤ, fd β μ (L.kin κ n)
  have hmeas_ind : Measurable (BZ.indicator F) := by
    have hlim : Tendsto (fun N : ℕ => fun κ : Fin 3 → ℝ =>
        ∑ i ∈ Finset.range N, BZ.indicator (fun κ => fd β μ (L.kin κ (freeEnum i))) κ)
        atTop (𝓝 (BZ.indicator F)) := by
      rw [tendsto_pi_nhds]
      intro κ
      by_cases hκ : κ ∈ BZ
      · simp only [indicator_of_mem hκ]
        have hs := (freeEnum.summable_iff.mpr (summable_fd_kin_of_mem_BZ L hβ μ hκ)).hasSum
        change Tendsto (fun i => ∑ x ∈ Finset.range i, fd β μ (L.kin κ (freeEnum x))) atTop
          (𝓝 (∑' n : Fin 3 → ℤ, fd β μ (L.kin κ n)))
        rw [← freeEnum.tsum_eq (fun n => fd β μ (L.kin κ n))]
        exact hs.tendsto_sum_nat
      · simp [indicator_of_notMem hκ]
    refine measurable_of_tendsto_metrizable (fun N => ?_) hlim
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (continuous_fd_kin L β μ (freeEnum i)).measurable.indicator measurableSet_BZ
  have hbound : ∀ κ ∈ BZ, ‖F κ‖ ≤ ∑' n : Fin 3 → ℤ, fdMajorant L β μ n := by
    intro κ hκ
    have hsum := summable_fd_kin_of_mem_BZ L hβ μ hκ
    have hmaj := fdMajorant_summable L hβ μ
    have hnn : 0 ≤ F κ := tsum_nonneg fun n => (fd_pos β μ _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hsum.tsum_le_tsum (fun n => fd_kin_le_fdMajorant L hβ μ hκ n) hmaj
  have : IsFiniteMeasure (volume.restrict BZ) := ⟨by rw [Measure.restrict_apply_univ, volume_BZ]; exact ENNReal.one_lt_top⟩
  have hI : Integrable (BZ.indicator F) (volume.restrict BZ) := by
    refine Integrable.of_bound hmeas_ind.aestronglyMeasurable (∑' n : Fin 3 → ℤ, fdMajorant L β μ n) ?_
    rw [ae_restrict_iff' measurableSet_BZ]
    refine Eventually.of_forall fun κ hκ => ?_
    simpa [indicator_of_mem hκ] using hbound κ hκ
  refine hI.congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_BZ]
  exact Eventually.of_forall fun κ hκ => indicator_of_mem hκ F

/-- **Free-electron `BlochFDRep` probe**: for every `L`, `β > 0` and `μ : ℝ`, the zero potential
represents the constant density `freeDensity L β μ`. -/
theorem free_blochFDRep (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    Nonempty (BlochFDRep L β μ 0 (fun _ => freeDensity L β μ)) := by
  refine ⟨⟨freeEigenbasis L, ?_, ?_, ?_⟩⟩
  · intro κ hκ _
    simp only [freeEigenbasis, norm_mFourier_apply, one_pow, mul_one]
    exact freeEnum.summable_iff.mpr (summable_fd_kin_of_mem_BZ L hβ μ hκ)
  · have h_eq : (fun p : (Fin 3 → ℝ) × Cell => fibreDensity β μ (freeEigenbasis L p.1) p.2) =
        fun p => ∑' n : Fin 3 → ℤ, fd β μ (L.kin p.1 n) := by
      ext p; exact fibreDensity_free L β μ p.1 p.2
    rw [h_eq]
    exact (integrableOn_freeSum_BZ L hβ μ).comp_fst μcell
  · refine Eventually.of_forall fun θ => ?_
    simp_rw [fibreDensity_free L β μ _ θ]
    unfold freeDensity
    rw [← mul_assoc, mul_inv_cancel₀ (vol_pos L).ne', one_mul]

/-- **Free-electron `GridFDRep` probe**: for every `L`, `β > 0`, `μ : ℝ` and `G > 0`, the zero
potential represents the constant density `freeGridDensity L β μ G` on the `G³` Γ-grid. -/
theorem free_gridFDRep (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) {G : ℕ} (hG : 0 < G) :
    Nonempty (GridFDRep L β μ 0 (fun _ => freeGridDensity L β μ G) G) := by
  refine ⟨⟨freeEigenbasis L, ?_, ?_⟩⟩
  · intro j _
    simp only [freeEigenbasis, norm_mFourier_apply, one_pow, mul_one]
    exact freeEnum.summable_iff.mpr (summable_fd_kin_of_mem_BZ L hβ μ (gridPoint_mem_BZ hG j))
  · refine Eventually.of_forall fun θ => ?_
    simp_rw [fibreDensity_free L β μ _ θ]
    unfold freeGridDensity
    rw [mul_assoc, ← mul_assoc L.vol L.vol⁻¹ _, mul_inv_cancel₀ (vol_pos L).ne', one_mul]

/-- **Positivity of the free-electron continuum density** (`ρ₀ > 0`) for `β > 0`. -/
theorem freeDensity_pos (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    0 < freeDensity L β μ := by
  set K₀ : ℝ := 2 * Real.pi ^ 2 * ∑ j : Fin 3, (∑ i : Fin 3, |L.A⁻¹ i j|) ^ 2 with hK₀def
  have hkin0_le : ∀ κ ∈ BZ, L.kin κ 0 ≤ K₀ := by
    intro κ hκ
    unfold Lattice.kin Lattice.momentum
    have hterm : ∀ j : Fin 3,
        (((2 * Real.pi) • (Matrix.transpose L.A⁻¹).mulVec (fun i => ((0 : Fin 3 → ℤ) i : ℝ) + κ i)) j) ^ 2 ≤
          4 * Real.pi ^ 2 * (∑ i : Fin 3, |L.A⁻¹ i j|) ^ 2 := by
      intro j
      have hcoord : ((Matrix.transpose L.A⁻¹).mulVec (fun i => ((0 : Fin 3 → ℤ) i : ℝ) + κ i)) j =
          ∑ i : Fin 3, L.A⁻¹ i j * κ i := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have habs : |∑ i : Fin 3, L.A⁻¹ i j * κ i| ≤ ∑ i : Fin 3, |L.A⁻¹ i j| := by
        calc |∑ i : Fin 3, L.A⁻¹ i j * κ i|
            ≤ ∑ i : Fin 3, |L.A⁻¹ i j * κ i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin 3, |L.A⁻¹ i j| * |κ i| := by
              refine Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ i : Fin 3, |L.A⁻¹ i j| * 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hmem := hκ i (Set.mem_univ i)
              rw [abs_of_nonneg hmem.1]
              exact hmem.2.le
          _ = ∑ i : Fin 3, |L.A⁻¹ i j| := by simp
      have hsq : (∑ i : Fin 3, L.A⁻¹ i j * κ i) ^ 2 ≤ (∑ i : Fin 3, |L.A⁻¹ i j|) ^ 2 := by
        rw [← sq_abs (∑ i : Fin 3, L.A⁻¹ i j * κ i)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simp only [Pi.smul_apply, smul_eq_mul, hcoord]
      calc (2 * Real.pi * ∑ i : Fin 3, L.A⁻¹ i j * κ i) ^ 2
          = 4 * Real.pi ^ 2 * (∑ i : Fin 3, L.A⁻¹ i j * κ i) ^ 2 := by ring
        _ ≤ 4 * Real.pi ^ 2 * (∑ i : Fin 3, |L.A⁻¹ i j|) ^ 2 := by
            gcongr
    have hsum : ∑ j : Fin 3,
        (((2 * Real.pi) • (Matrix.transpose L.A⁻¹).mulVec (fun i => ((0 : Fin 3 → ℤ) i : ℝ) + κ i)) j) ^ 2 ≤
        4 * Real.pi ^ 2 * ∑ j : Fin 3, (∑ i : Fin 3, |L.A⁻¹ i j|) ^ 2 := by
      calc ∑ j : Fin 3, (((2 * Real.pi) • (Matrix.transpose L.A⁻¹).mulVec
              (fun i => ((0 : Fin 3 → ℤ) i : ℝ) + κ i)) j) ^ 2
          ≤ ∑ j : Fin 3, 4 * Real.pi ^ 2 * (∑ i : Fin 3, |L.A⁻¹ i j|) ^ 2 :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = 4 * Real.pi ^ 2 * ∑ j : Fin 3, (∑ i : Fin 3, |L.A⁻¹ i j|) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
    linarith
  have hfd_lower : ∀ κ ∈ BZ, fd β μ K₀ ≤ ∑' n : Fin 3 → ℤ, fd β μ (L.kin κ n) := by
    intro κ hκ
    have hle : fd β μ K₀ ≤ fd β μ (L.kin κ 0) := by
      unfold fd
      have h1 : Real.exp (β * (L.kin κ 0 - μ)) ≤ Real.exp (β * (K₀ - μ)) := by
        apply Real.exp_le_exp.mpr
        have := hkin0_le κ hκ
        nlinarith
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact hle.trans ((summable_fd_kin_of_mem_BZ L hβ μ hκ).le_tsum 0 fun n _ => (fd_pos β μ _).le)
  have hint_const : IntegrableOn (fun _ : Fin 3 → ℝ => fd β μ K₀) BZ volume :=
    integrableOn_const (by rw [volume_BZ]; exact ENNReal.one_ne_top)
  have hint_sum := integrableOn_freeSum_BZ L hβ μ
  have hint_le : ∫ _κ in BZ, fd β μ K₀ ≤ ∫ κ in BZ, ∑' n : Fin 3 → ℤ, fd β μ (L.kin κ n) :=
    setIntegral_mono_on hint_const hint_sum measurableSet_BZ hfd_lower
  have hconst_val : ∫ _κ in BZ, fd β μ K₀ = fd β μ K₀ := by
    rw [setIntegral_const, Measure.real, volume_BZ, ENNReal.toReal_one, one_smul]
  rw [hconst_val] at hint_le
  unfold freeDensity
  have hvol_inv : 0 < L.vol⁻¹ := inv_pos.mpr (vol_pos L)
  have hfd0 : 0 < fd β μ K₀ := fd_pos β μ K₀
  exact mul_pos hvol_inv (hfd0.trans_le hint_le)

/-- **Positivity of the free-electron Γ-grid density** for `β > 0` and `G > 0`. -/
theorem freeGridDensity_pos (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) {G : ℕ} (hG : 0 < G) :
    0 < freeGridDensity L β μ G := by
  unfold freeGridDensity
  have hvol_inv : 0 < L.vol⁻¹ := inv_pos.mpr (vol_pos L)
  have hG0 : (0 : ℝ) < ((G : ℝ) ^ 3)⁻¹ := by
    have : (0 : ℝ) < G := by exact_mod_cast hG
    positivity
  let j₀ : Fin 3 → Fin G := fun _ => ⟨0, hG⟩
  have hterm0 : 0 < ∑' n : Fin 3 → ℤ, fd β μ (L.kin (gridPoint G j₀) n) := by
    have hsum := summable_fd_kin_of_mem_BZ L hβ μ (gridPoint_mem_BZ hG j₀)
    exact (fd_pos β μ _).trans_le (hsum.le_tsum 0 fun n _ => (fd_pos β μ _).le)
  have hsum_pos : 0 < ∑ j : Fin 3 → Fin G, ∑' n : Fin 3 → ℤ, fd β μ (L.kin (gridPoint G j) n) := by
    refine lt_of_lt_of_le hterm0 ?_
    exact Finset.single_le_sum (fun j _ => tsum_nonneg fun n => (fd_pos β μ _).le)
      (Finset.mem_univ j₀)
  exact mul_pos (mul_pos hvol_inv hG0) hsum_pos

end FreeDensities

end ThermalCrystals
