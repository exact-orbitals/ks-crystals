module

public import ThermalCrystals.Ground.SpectatorPointTrace
public import ThermalCrystals.Ground.TransportChart
public import ThermalCrystals.LatticeSums
public import ThermalCrystals.SupercellGeometry
public import ThermalCrystals.FourierCoefficients

/-!
# Hölder bounds for point values on supercells, uniform in the size

Let `S = Λ.supercell l hl` be a supercell of the primitive lattice `Λ`, with wavevectors
`ξ(m) = S.momentum 0 m = 2π (S.A⁻¹)ᵀ m`. A function on `S` with values in a Hilbert space `H` and
Fourier coefficients `z : (Fin 3 → ℤ) → H` that is bounded in `H^t`, `t > 3/2`, is bounded and
Hölder continuous, with constants that depend on `Λ`, `t` and the Hölder exponent but not on `l`.

* The weight is `supercellFourierWeight S m = 1 + 2 * S.kin 0 m = 1 + |ξ(m)|²`, and the squared
  `H^t` norm is `supercellSobolevNormSq S t z = S.vol * ∑' m, w_S(m)^t ‖z m‖²`.
* The sum of the inverse weights, divided by the volume, is bounded uniformly in `l`. Division with
  remainder `m = l q + r` gives `S.kin 0 (l q + r) = Λ.kin (r / l) q`, each of the `l³` remainders
  contributes at most a constant, and `S.vol = l³ Λ.vol`.
* A Fourier mode at `reducePosition S x` is the plane wave `exp(i ⟨ξ(m), x⟩)`, so two values of it
  differ by at most `2^(1-γ) w_S(m)^(γ/2) ‖x - y‖^γ`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate BigOperators

namespace ThermalCrystals.Ground

local notation "Modes" => Fin 3 → ℤ

/-! ## The Fourier weight and the `H^t` norm -/

/-- The Fourier weight `1 + 2 S.kin 0 m = 1 + |2π (S.A⁻¹)ᵀ m|²` on `S`. -/
def supercellFourierWeight (S : Lattice) (m : Modes) : ℝ :=
  1 + 2 * S.kin 0 m

/-- The Fourier weight is bounded below by `1`. -/
theorem one_le_supercellFourierWeight (S : Lattice) (m : Modes) :
    1 ≤ supercellFourierWeight S m := by
  unfold supercellFourierWeight
  linarith [kin_nonneg S 0 m]

/-- The Fourier weight is positive. -/
theorem supercellFourierWeight_pos (S : Lattice) (m : Modes) :
    0 < supercellFourierWeight S m :=
  lt_of_lt_of_le zero_lt_one (one_le_supercellFourierWeight S m)

/-- The squared `H^t` norm on `S` of the function with Fourier coefficients `z`, for the volume of
`S`. -/
def supercellSobolevNormSq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Lattice) (t : ℝ) (z : Modes → H) : ℝ :=
  S.vol * ∑' m, supercellFourierWeight S m ^ t * ‖z m‖ ^ 2

/-- The squared `H^t` norm is nonnegative. -/
theorem supercellSobolevNormSq_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Lattice) (t : ℝ) (z : Modes → H) :
    0 ≤ supercellSobolevNormSq S t z := by
  unfold supercellSobolevNormSq
  refine mul_nonneg (abs_nonneg _) (tsum_nonneg fun m => ?_)
  exact mul_nonneg (Real.rpow_nonneg (supercellFourierWeight_pos S m).le _) (sq_nonneg _)

/-! ## Sums of the inverse weights, uniform in `l` -/

/-- Euclidean division equivalence `m ↦ (q, r)` on `ℤ³` with `m i = l * q i + r i` for `1 ≤ l`. -/
def modeDivModEquiv (l : ℕ) (hl : 1 ≤ l) : Modes ≃ Modes × (Fin 3 → Fin l) where
  toFun m :=
    (fun i => m i / (l : ℤ),
     fun i => ⟨(m i % (l : ℤ)).toNat, by
       have hlZ : (0 : ℤ) < (l : ℤ) := by omega
       have hlt : m i % (l : ℤ) < (l : ℤ) := Int.emod_lt_of_pos (m i) hlZ
       have hnn : 0 ≤ m i % (l : ℤ) := Int.emod_nonneg (m i) (by omega)
       omega⟩)
  invFun qr i := (l : ℤ) * qr.1 i + ((qr.2 i : ℕ) : ℤ)
  left_inv m := by
    ext i
    have hnn : 0 ≤ m i % (l : ℤ) := Int.emod_nonneg (m i) (by omega)
    have htoNat : (((m i % (l : ℤ)).toNat : ℕ) : ℤ) = m i % (l : ℤ) := Int.toNat_of_nonneg hnn
    dsimp only
    rw [htoNat]
    exact Int.mul_ediv_add_emod (m i) (l : ℤ)
  right_inv qr := by
    rcases qr with ⟨q, r⟩
    have hlZ : (0 : ℤ) < (l : ℤ) := by omega
    have hlne : (l : ℤ) ≠ 0 := by omega
    ext i
    · dsimp only
      have hr_nn : (0 : ℤ) ≤ ((r i : ℕ) : ℤ) := Nat.cast_nonneg _
      have hr_lt : ((r i : ℕ) : ℤ) < (l : ℤ) := by exact_mod_cast (r i).isLt
      rw [add_comm, Int.add_mul_ediv_left _ _ hlne, Int.ediv_eq_zero_of_lt hr_nn hr_lt, zero_add]
    · dsimp only
      have hr_nn : (0 : ℤ) ≤ ((r i : ℕ) : ℤ) := Nat.cast_nonneg _
      have hr_lt : ((r i : ℕ) : ℤ) < (l : ℤ) := by exact_mod_cast (r i).isLt
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr_nn hr_lt]
      simp

/-- Reduced quasi-momentum `κ_r(i) = r_i / l` lies in `BZ = [0, 1)³` for `1 ≤ l`. -/
theorem gridPoint_mem_BZ {l : ℕ} (hl : 1 ≤ l) (r : Fin 3 → Fin l) :
    gridPoint l r ∈ BZ := by
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  intro i _
  simp only [gridPoint, mem_Ico]
  refine ⟨by positivity, (div_lt_one hl0).mpr ?_⟩
  exact_mod_cast (r i).isLt

/-- **Wavevectors of a supercell.** On `S = Λ.supercell l hl` the mode `l * q + r` at `κ = 0`
has the momentum `Λ.momentum (gridPoint l r) q` of the primitive lattice. -/
theorem supercell_momentum_zero_divMod (Λ : Lattice) {l : ℕ} (hl : 1 ≤ l)
    (q : Modes) (r : Fin 3 → Fin l) :
    (Λ.supercell l hl).momentum 0 (fun i => (l : ℤ) * q i + ((r i : ℕ) : ℤ)) =
      Λ.momentum (gridPoint l r) q := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold Lattice.momentum
  rw [supercell_inv_A Λ l hl, Matrix.transpose_smul, Matrix.smul_mulVec, ← Matrix.mulVec_smul]
  congr 2
  ext i
  simp only [Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul, gridPoint, Int.cast_add,
    Int.cast_mul, Int.cast_natCast]
  field_simp [hl0]

/-- **Kinetic energies on a supercell.** On `S = Λ.supercell l hl`,
`S.kin 0 (l * q + r) = Λ.kin (gridPoint l r) q`. -/
theorem supercell_kin_zero_divMod (Λ : Lattice) {l : ℕ} (hl : 1 ≤ l)
    (q : Modes) (r : Fin 3 → Fin l) :
    (Λ.supercell l hl).kin 0 (fun i => (l : ℤ) * q i + ((r i : ℕ) : ℤ)) =
      Λ.kin (gridPoint l r) q := by
  unfold Lattice.kin
  rw [supercell_momentum_zero_divMod Λ hl q r]

/-- The constant `Λ.vol⁻¹ * ∑' q, powKinMajorant Λ p q`, which bounds
`S.vol⁻¹ * ∑' m, supercellFourierWeight S m ^ (-p)` for every supercell `S = Λ.supercell l hl`. -/
def inverseWeightConst (Λ : Lattice) (p : ℝ) : ℝ :=
  Λ.vol⁻¹ * ∑' q : Modes, powKinMajorant Λ p q

private lemma powKinMajorant_nonneg (Λ : Lattice) (p : ℝ) (q : Modes) :
    0 ≤ powKinMajorant Λ p q := by
  unfold powKinMajorant
  have hc : 0 < kinCoercConst Λ := kinCoercConst_pos Λ
  refine mul_nonneg (Real.rpow_nonneg (by positivity) _) ?_
  exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _

theorem inverseWeightConst_nonneg (Λ : Lattice) (p : ℝ) :
    0 ≤ inverseWeightConst Λ p := by
  unfold inverseWeightConst
  exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
    (tsum_nonneg fun q => powKinMajorant_nonneg Λ p q)

/-- On any lattice `S`, `supercellFourierWeight S m ^ (-p)` is summable for `3 / 2 < p`. -/
theorem summable_supercellFourierWeight_rpow_neg (S : Lattice) {p : ℝ} (hp : 3 / 2 < p) :
    Summable fun m : Modes => supercellFourierWeight S m ^ (-p) := by
  refine Summable.of_nonneg_of_le
    (fun m => Real.rpow_nonneg (supercellFourierWeight_pos S m).le _)
    (fun m => ?_)
    (powKinMajorant_summable S hp)
  have hkin : 0 ≤ S.kin 0 m := kin_nonneg S 0 m
  have hle : 1 + S.kin 0 m ≤ supercellFourierWeight S m := by
    unfold supercellFourierWeight
    linarith
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)).trans
    (rpow_kin_le_powKinMajorant S hp zero_mem_BZ m)

private lemma summable_prod_mul_of_nonneg {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hf : Summable f) (hg : Summable g) (hfn : ∀ a, 0 ≤ f a) (hgn : ∀ b, 0 ≤ g b) :
    Summable fun p : α × β => f p.1 * g p.2 :=
  hf.mul_of_nonneg hg hfn hgn

private lemma tsum_prod_mul_eq {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hf : Summable f) (hg : Summable g) (hfn : ∀ a, 0 ≤ f a) (hgn : ∀ b, 0 ≤ g b) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * ∑' b, g b := by
  have hprod := summable_prod_mul_of_nonneg f g hf hg hfn hgn
  rw [hprod.tsum_prod' (fun a => hg.mul_left (f a))]
  simp_rw [tsum_mul_left]
  exact tsum_mul_right

/-- The sum of the inverse weights, divided by the volume, is at most
`inverseWeightConst Λ p`, uniformly in `l`. -/
theorem supercellFourierWeight_inv_tsum_le_const (Λ : Lattice) {p : ℝ} (hp : 3 / 2 < p)
    {l : ℕ} (hl : 1 ≤ l) :
    ((Λ.supercell l hl).vol)⁻¹ *
        (∑' m : Modes, supercellFourierWeight (Λ.supercell l hl) m ^ (-p)) ≤
      inverseWeightConst Λ p := by
  let S := Λ.supercell l hl
  let e := (modeDivModEquiv l hl).symm
  have hsumS : Summable fun m : Modes => supercellFourierWeight S m ^ (-p) :=
    summable_supercellFourierWeight_rpow_neg S hp
  have hsum_qr : Summable fun qr : Modes × (Fin 3 → Fin l) =>
      supercellFourierWeight S (e qr) ^ (-p) :=
    e.summable_iff.mpr hsumS
  have hmaj_q : Summable (powKinMajorant Λ p) := powKinMajorant_summable Λ hp
  have hfin_r : Summable (fun _ : Fin 3 → Fin l => (1 : ℝ)) :=
    (hasSum_fintype (fun _ : Fin 3 → Fin l => (1 : ℝ))).summable
  have hmaj_qr : Summable fun qr : Modes × (Fin 3 → Fin l) => powKinMajorant Λ p qr.1 * 1 :=
    summable_prod_mul_of_nonneg (powKinMajorant Λ p) (fun _ : Fin 3 → Fin l => (1 : ℝ))
      hmaj_q hfin_r (fun q => powKinMajorant_nonneg Λ p q) (fun _ => zero_le_one)
  have hpt : ∀ qr : Modes × (Fin 3 → Fin l),
      supercellFourierWeight S (e qr) ^ (-p) ≤ powKinMajorant Λ p qr.1 * 1 := by
    rintro ⟨q, r⟩
    rw [mul_one]
    have hkin_eq : S.kin 0 (e (q, r)) = Λ.kin (gridPoint l r) q :=
      supercell_kin_zero_divMod Λ hl q r
    have hkin_nn : 0 ≤ Λ.kin (gridPoint l r) q := kin_nonneg Λ (gridPoint l r) q
    have hle : 1 + Λ.kin (gridPoint l r) q ≤ supercellFourierWeight S (e (q, r)) := by
      unfold supercellFourierWeight
      rw [hkin_eq]
      linarith
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)).trans
      (rpow_kin_le_powKinMajorant Λ hp (gridPoint_mem_BZ hl r) q)
  have htsum_le : (∑' m : Modes, supercellFourierWeight S m ^ (-p)) ≤
      (l : ℝ) ^ 3 * ∑' q : Modes, powKinMajorant Λ p q := by
    rw [← e.tsum_eq (fun m => supercellFourierWeight S m ^ (-p))]
    refine (hsum_qr.tsum_le_tsum hpt hmaj_qr).trans (le_of_eq ?_)
    have hr_sum : (∑' _ : Fin 3 → Fin l, (1 : ℝ)) = (l : ℝ) ^ 3 := by
      rw [tsum_fintype]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [tsum_prod_mul_eq (powKinMajorant Λ p) (fun _ : Fin 3 → Fin l => (1 : ℝ))
      hmaj_q hfin_r (fun q => powKinMajorant_nonneg Λ p q) (fun _ => zero_le_one),
      hr_sum]
    ring
  have hvol_nn : 0 ≤ S.vol⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  calc
    S.vol⁻¹ * (∑' m : Modes, supercellFourierWeight S m ^ (-p)) ≤
        S.vol⁻¹ * ((l : ℝ) ^ 3 * ∑' q : Modes, powKinMajorant Λ p q) :=
      mul_le_mul_of_nonneg_left htsum_le hvol_nn
    _ = inverseWeightConst Λ p := by
      dsimp only [S, inverseWeightConst]
      rw [supercell_volume Λ l hl]
      have hl0 : (l : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))
      field_simp [hl0]

/-! ## Differences of a Fourier mode -/

/-- A Fourier mode of the cell is a plane wave:
`mFourier m (reducePosition S x) = exp(I * ∑ j, S.momentum 0 m j * x j)`. -/
theorem mFourier_reducePosition_eq_exp (S : Lattice) (m : Modes) (x : Phys) :
    UnitAddTorus.mFourier m (Interacting.reducePosition S x) =
      Complex.exp (Complex.I * ((∑ j : Fin 3, S.momentum 0 m j * x j : ℝ) : ℂ)) := by
  change (∏ i : Fin 3, fourier (T := 1) (m i) ((toCoord S x i : ℝ) : AddCircle (1 : ℝ))) = _
  have hfac : ∀ i : Fin 3,
      fourier (T := 1) (m i) ((toCoord S x i : ℝ) : AddCircle (1 : ℝ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * (m i : ℝ) * toCoord S x i : ℝ) : ℂ)) := by
    intro i
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  have hsum : (∑ i : Fin 3, 2 * Real.pi * (m i : ℝ) * toCoord S x i) =
      ∑ j : Fin 3, S.momentum 0 m j * x j := by
    simp only [toCoord, Lattice.momentum, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← hsum]
  push_cast
  rw [Finset.mul_sum]

/-- A Fourier mode is Lipschitz with constant `√(2 S.kin 0 m) = |S.momentum 0 m|`. -/
theorem norm_mFourier_reducePosition_sub_le (S : Lattice) (m : Modes) (x y : Phys) :
    ‖UnitAddTorus.mFourier m (Interacting.reducePosition S x) -
        UnitAddTorus.mFourier m (Interacting.reducePosition S y)‖ ≤
      Real.sqrt (2 * S.kin 0 m) * ‖x - y‖ := by
  let φ : Phys → ℝ := fun z => ∑ j : Fin 3, S.momentum 0 m j * z j
  have hnorm_y : ‖Complex.exp (Complex.I * ((φ y : ℝ) : ℂ))‖ = 1 := by
    rw [← mFourier_reducePosition_eq_exp S m y, norm_mFourier_apply]
  have hsplit : Complex.exp (Complex.I * ((φ x : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((φ y : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * ((φ x - φ y : ℝ) : ℂ)) - 1) *
        Complex.exp (Complex.I * ((φ y : ℝ) : ℂ)) := by
    rw [sub_one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hdiff_φ : φ x - φ y = ∑ j : Fin 3, S.momentum 0 m j * (x - y) j := by
    dsimp only [φ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change S.momentum 0 m j * x j - S.momentum 0 m j * y j = S.momentum 0 m j * (x j - y j)
    ring
  have hcs : (φ x - φ y) ^ 2 ≤ (2 * S.kin 0 m) * ‖x - y‖ ^ 2 := by
    rw [hdiff_φ]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S.momentum 0 m) (fun j => (x - y) j)
    have hmom : ∑ j : Fin 3, (S.momentum 0 m j) ^ 2 = 2 * S.kin 0 m := by
      unfold Lattice.kin
      ring
    have hphys : ∑ j : Fin 3, ((x - y) j) ^ 2 = ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    rwa [hmom, hphys] at h1
  rw [mFourier_reducePosition_eq_exp S m x, mFourier_reducePosition_eq_exp S m y]
  change ‖Complex.exp (Complex.I * ((φ x : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((φ y : ℝ) : ℂ))‖ ≤ _
  rw [hsplit, norm_mul, hnorm_y, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs]
  refine (Real.abs_le_sqrt hcs).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by linarith [kin_nonneg S 0 m]), Real.sqrt_sq (norm_nonneg _)]

private lemma le_two_rpow_mul_rpow_phys {γ D A : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hD0 : 0 ≤ D) (hD2 : D ≤ 2) (hDA : D ≤ A) :
    D ≤ 2 ^ (1 - γ) * A ^ γ := by
  calc
    D = D ^ ((1 - γ) + γ) := by rw [sub_add_cancel, Real.rpow_one]
    _ = D ^ (1 - γ) * D ^ γ := Real.rpow_add_of_nonneg hD0 (by linarith) hγ0
    _ ≤ 2 ^ (1 - γ) * A ^ γ :=
      mul_le_mul (Real.rpow_le_rpow hD0 hD2 (by linarith)) (Real.rpow_le_rpow hD0 hDA hγ0)
        (Real.rpow_nonneg hD0 _) (Real.rpow_nonneg (by norm_num) _)

/-- Hölder bound for a Fourier mode with the factor `(√(2 S.kin 0 m))^γ`. -/
theorem norm_mFourier_reducePosition_sub_le_rpow_kin {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (S : Lattice) (m : Modes) (x y : Phys) :
    ‖UnitAddTorus.mFourier m (Interacting.reducePosition S x) -
        UnitAddTorus.mFourier m (Interacting.reducePosition S y)‖ ≤
      2 ^ (1 - γ) * (Real.sqrt (2 * S.kin 0 m)) ^ γ * ‖x - y‖ ^ γ := by
  have h2 : ‖UnitAddTorus.mFourier m (Interacting.reducePosition S x) -
      UnitAddTorus.mFourier m (Interacting.reducePosition S y)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mFourier_apply, norm_mFourier_apply]
    norm_num
  refine (le_two_rpow_mul_rpow_phys hγ0 hγ1 (norm_nonneg _) h2
    (norm_mFourier_reducePosition_sub_le S m x y)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _), mul_assoc]

/-- Hölder bound for a Fourier mode with the factor `supercellFourierWeight S m ^ (γ / 2)`. -/
theorem norm_mFourier_reducePosition_sub_le_rpow {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (S : Lattice) (m : Modes) (x y : Phys) :
    ‖UnitAddTorus.mFourier m (Interacting.reducePosition S x) -
        UnitAddTorus.mFourier m (Interacting.reducePosition S y)‖ ≤
      2 ^ (1 - γ) * supercellFourierWeight S m ^ (γ / 2) * ‖x - y‖ ^ γ := by
  refine (norm_mFourier_reducePosition_sub_le_rpow_kin hγ0 hγ1 S m x y).trans ?_
  have hw := supercellFourierWeight_pos S m
  have hle_sqrt : Real.sqrt (2 * S.kin 0 m) ≤ Real.sqrt (supercellFourierWeight S m) := by
    apply Real.sqrt_le_sqrt
    unfold supercellFourierWeight
    linarith
  have hrpow : (Real.sqrt (2 * S.kin 0 m)) ^ γ ≤ supercellFourierWeight S m ^ (γ / 2) := by
    calc
      (Real.sqrt (2 * S.kin 0 m)) ^ γ ≤ (Real.sqrt (supercellFourierWeight S m)) ^ γ :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hle_sqrt hγ0
      _ = supercellFourierWeight S m ^ (γ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hw.le]
        congr 1
        ring
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg zero_le_two _))
    (Real.rpow_nonneg (norm_nonneg _) _)

/-! ## Bounds for point values, uniform in `l` -/

private lemma exists_supercellFourierWeight_bounds (S : Lattice) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ m : Modes,
      c₁ * modeWeight m ≤ supercellFourierWeight S m ∧
      supercellFourierWeight S m ≤ c₂ * modeWeight m := by
  let c := kinCoercConst S
  have hc : 0 < c := kinCoercConst_pos S
  obtain ⟨C, hC⟩ := kin_le S
  let C' := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  refine ⟨c / (1 + 7 * c), 1 + 2 * C', by positivity, by positivity, fun m => ⟨?_, ?_⟩⟩
  · have hkin : 0 ≤ S.kin 0 m := kin_nonneg S 0 m
    have hlb := kin_ge_of_mem_BZ S zero_mem_BZ m
    have h1 : (c / (1 + 7 * c)) * modeWeight m ≤ 1 + S.kin 0 m := by
      unfold modeWeight
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hc.le hkin]
    unfold supercellFourierWeight
    linarith
  · have hub : S.kin 0 m ≤ C' * ∑ i : Fin 3, (m i : ℝ) ^ 2 := by
      have h0 := hC 0 m
      simp only [Pi.zero_apply, add_zero] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (Finset.sum_nonneg fun i _ => sq_nonneg _))
    have hS : 0 ≤ ∑ i : Fin 3, (m i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    unfold supercellFourierWeight modeWeight
    nlinarith

/-- On a fixed lattice, summability with the weight `supercellFourierWeight S m ^ t` is equivalent
to summability with `modeWeight m ^ t`. -/
theorem summable_supercellFourierWeight_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Lattice) (t : ℝ) (z : Modes → H) :
    Summable (fun m => supercellFourierWeight S m ^ t * ‖z m‖ ^ 2) ↔
      Summable (fun m => modeWeight m ^ t * ‖z m‖ ^ 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := exists_supercellFourierWeight_bounds S
  rcases le_or_gt 0 t with ht | ht
  · constructor
    · intro hz
      have hle : ∀ m, modeWeight m ^ t * ‖z m‖ ^ 2 ≤
          c₁ ^ (-t) * (supercellFourierWeight S m ^ t * ‖z m‖ ^ 2) := by
        intro m
        have h1 := Real.rpow_le_rpow
          (mul_nonneg hc₁.le (modeWeight_pos m).le) (hbd m).1 ht
        rw [Real.mul_rpow hc₁.le (modeWeight_pos m).le] at h1
        have hcancel : c₁ ^ (-t) * c₁ ^ t = 1 := by
          rw [← Real.rpow_add hc₁]
          simp
        calc
          modeWeight m ^ t * ‖z m‖ ^ 2 =
              c₁ ^ (-t) * ((c₁ ^ t * modeWeight m ^ t) * ‖z m‖ ^ 2) := by
            rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]
          _ ≤ c₁ ^ (-t) * (supercellFourierWeight S m ^ t * ‖z m‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
              (Real.rpow_nonneg hc₁.le _)
      exact Summable.of_nonneg_of_le
        (fun m => mul_nonneg (Real.rpow_nonneg (modeWeight_pos m).le _) (sq_nonneg _))
        hle (hz.mul_left _)
    · intro hz
      have hle : ∀ m, supercellFourierWeight S m ^ t * ‖z m‖ ^ 2 ≤
          c₂ ^ t * (modeWeight m ^ t * ‖z m‖ ^ 2) := by
        intro m
        have h2 := Real.rpow_le_rpow (supercellFourierWeight_pos S m).le (hbd m).2 ht
        rw [Real.mul_rpow hc₂.le (modeWeight_pos m).le] at h2
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      exact Summable.of_nonneg_of_le
        (fun m => mul_nonneg (Real.rpow_nonneg (supercellFourierWeight_pos S m).le _) (sq_nonneg _))
        hle (hz.mul_left _)
  · constructor
    · intro hz
      have hle : ∀ m, modeWeight m ^ t * ‖z m‖ ^ 2 ≤
          c₂ ^ (-t) * (supercellFourierWeight S m ^ t * ‖z m‖ ^ 2) := by
        intro m
        have h2 := Real.rpow_le_rpow_of_nonpos
          (supercellFourierWeight_pos S m) (hbd m).2 ht.le
        rw [Real.mul_rpow hc₂.le (modeWeight_pos m).le] at h2
        have hcancel : c₂ ^ (-t) * c₂ ^ t = 1 := by
          rw [← Real.rpow_add hc₂]
          simp
        calc
          modeWeight m ^ t * ‖z m‖ ^ 2 =
              c₂ ^ (-t) * ((c₂ ^ t * modeWeight m ^ t) * ‖z m‖ ^ 2) := by
            rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]
          _ ≤ c₂ ^ (-t) * (supercellFourierWeight S m ^ t * ‖z m‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
              (Real.rpow_nonneg hc₂.le _)
      exact Summable.of_nonneg_of_le
        (fun m => mul_nonneg (Real.rpow_nonneg (modeWeight_pos m).le _) (sq_nonneg _))
        hle (hz.mul_left _)
    · intro hz
      have hle : ∀ m, supercellFourierWeight S m ^ t * ‖z m‖ ^ 2 ≤
          c₁ ^ t * (modeWeight m ^ t * ‖z m‖ ^ 2) := by
        intro m
        have h1 := Real.rpow_le_rpow_of_nonpos
          (mul_pos hc₁ (modeWeight_pos m)) (hbd m).1 ht.le
        rw [Real.mul_rpow hc₁.le (modeWeight_pos m).le] at h1
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      exact Summable.of_nonneg_of_le
        (fun m => mul_nonneg (Real.rpow_nonneg (supercellFourierWeight_pos S m).le _) (sq_nonneg _))
        hle (hz.mul_left _)

/-! ### Cauchy–Schwarz estimates -/

private lemma weighted_coeff_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Lattice) (t γ : ℝ) (z : Modes → H) (m : Modes) :
    (supercellFourierWeight S m ^ (γ / 2) * ‖z m‖) ^ 2 =
      (supercellFourierWeight S m ^ t * ‖z m‖ ^ 2) *
        supercellFourierWeight S m ^ (-(t - γ)) := by
  have hw := supercellFourierWeight_pos S m
  have h1 : (supercellFourierWeight S m ^ (γ / 2)) ^ 2 =
      supercellFourierWeight S m ^ t * supercellFourierWeight S m ^ (-(t - γ)) := by
    rw [← Real.rpow_add hw, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]
    congr 1
    push_cast
    ring
  rw [mul_pow, h1]
  ring

private lemma summable_weight_mul_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Lattice) {t γ : ℝ} (hγt : 3 / 2 < t - γ) (z : Modes → H)
    (hz : Summable fun m => supercellFourierWeight S m ^ t * ‖z m‖ ^ 2) :
    Summable fun m => supercellFourierWeight S m ^ (γ / 2) * ‖z m‖ := by
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (Real.rpow_nonneg (supercellFourierWeight_pos S m).le _) (norm_nonneg _))
    (fun m => ?_)
    ((hz.add (summable_supercellFourierWeight_rpow_neg S hγt)).mul_left (1 / 2 : ℝ))
  have h := two_mul_le_add_of_sq_le_mul
    (mul_nonneg (Real.rpow_nonneg (supercellFourierWeight_pos S m).le _) (sq_nonneg ‖z m‖))
    (Real.rpow_nonneg (supercellFourierWeight_pos S m).le _)
    (weighted_coeff_sq S t γ z m).le
  change supercellFourierWeight S m ^ (γ / 2) * ‖z m‖ ≤ (1 / 2 : ℝ) *
    (supercellFourierWeight S m ^ t * ‖z m‖ ^ 2 + supercellFourierWeight S m ^ (-(t - γ)))
  linarith

private lemma tsum_weight_mul_norm_sq_le
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Λ : Lattice) {t γ : ℝ} (hγt : 3 / 2 < t - γ) {l : ℕ} (hl : 1 ≤ l)
    (z : Modes → H)
    (hz : Summable fun m => supercellFourierWeight (Λ.supercell l hl) m ^ t * ‖z m‖ ^ 2) :
    (∑' m, supercellFourierWeight (Λ.supercell l hl) m ^ (γ / 2) * ‖z m‖) ^ 2 ≤
      inverseWeightConst Λ (t - γ) *
        supercellSobolevNormSq (Λ.supercell l hl) t z := by
  let S := Λ.supercell l hl
  have hnorm := summable_weight_mul_norm S hγt z hz
  have hneg := summable_supercellFourierWeight_rpow_neg S hγt
  have hcs : (∑' m, supercellFourierWeight S m ^ (γ / 2) * ‖z m‖) ^ 2 ≤
      (∑' m, supercellFourierWeight S m ^ t * ‖z m‖ ^ 2) *
        (∑' m, supercellFourierWeight S m ^ (-(t - γ))) := by
    refine le_of_tendsto_of_tendsto' (hnorm.hasSum.pow 2)
      (Tendsto.mul hz.hasSum hneg.hasSum) fun s => ?_
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun m _ => mul_nonneg (Real.rpow_nonneg (supercellFourierWeight_pos S m).le _) (sq_nonneg _))
      (fun m _ => Real.rpow_nonneg (supercellFourierWeight_pos S m).le _)
      (fun m _ => (weighted_coeff_sq S t γ z m).le)
  have hvol : 0 < S.vol := abs_pos.mpr S.det_ne_zero
  have hsplit : (∑' m, supercellFourierWeight S m ^ t * ‖z m‖ ^ 2) *
      (∑' m, supercellFourierWeight S m ^ (-(t - γ))) =
      (S.vol⁻¹ * ∑' m, supercellFourierWeight S m ^ (-(t - γ))) *
        supercellSobolevNormSq S t z := by
    unfold supercellSobolevNormSq
    field_simp [hvol.ne']
  rw [hsplit] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right
    (supercellFourierWeight_inv_tsum_le_const Λ hγt hl)
    (supercellSobolevNormSq_nonneg S t z))

private lemma tsum_weight_mul_norm_le
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Λ : Lattice) {t γ : ℝ} (hγt : 3 / 2 < t - γ) {l : ℕ} (hl : 1 ≤ l)
    (z : Modes → H)
    (hz : Summable fun m => supercellFourierWeight (Λ.supercell l hl) m ^ t * ‖z m‖ ^ 2) :
    (∑' m, supercellFourierWeight (Λ.supercell l hl) m ^ (γ / 2) * ‖z m‖) ≤
      Real.sqrt (inverseWeightConst Λ (t - γ)) *
        Real.sqrt (supercellSobolevNormSq (Λ.supercell l hl) t z) := by
  have hsq := tsum_weight_mul_norm_sq_le Λ hγt hl z hz
  rw [← Real.sqrt_mul (inverseWeightConst_nonneg Λ (t - γ))]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

private theorem spectatorPointTrace_cell_le_const
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (Λ : Lattice) {t : ℝ} (ht : 3 / 2 < t) {l : ℕ} (hl : 1 ≤ l)
    (z : Modes → H)
    (hz : Summable fun m => supercellFourierWeight (Λ.supercell l hl) m ^ t * ‖z m‖ ^ 2)
    (θ : Cell) :
    spectatorPointTrace z θ ≤
      inverseWeightConst Λ t *
        supercellSobolevNormSq (Λ.supercell l hl) t z := by
  have hz_std := (summable_supercellFourierWeight_iff (Λ.supercell l hl) t z).mp hz
  have hnorm_z : Summable fun m => ‖z m‖ := summable_spectator_coefficient_norm ht z hz_std
  have hval_le : ‖spectatorPointValue z θ‖ ≤ ∑' m, ‖z m‖ := by
    calc
      ‖spectatorPointValue z θ‖ ≤ ∑' m, ‖UnitAddTorus.mFourier m θ • z m‖ :=
        norm_tsum_le_tsum_norm (by simpa only [norm_smul, norm_mFourier_apply, one_mul] using hnorm_z)
      _ = ∑' m, ‖z m‖ := tsum_congr fun m => by
        simp only [norm_smul, norm_mFourier_apply, one_mul]
  have hcs := tsum_weight_mul_norm_sq_le Λ (γ := 0) (by simpa using ht) hl z hz
  simp only [zero_div, Real.rpow_zero, one_mul, sub_zero] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hval_le 2).trans hcs

private theorem spectatorPointValue_cell_le_const
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (Λ : Lattice) {t : ℝ} (ht : 3 / 2 < t) {l : ℕ} (hl : 1 ≤ l)
    (z : Modes → H)
    (hz : Summable fun m => supercellFourierWeight (Λ.supercell l hl) m ^ t * ‖z m‖ ^ 2)
    (θ : Cell) :
    ‖spectatorPointValue z θ‖ ≤
      Real.sqrt (inverseWeightConst Λ t) *
        Real.sqrt (supercellSobolevNormSq (Λ.supercell l hl) t z) := by
  have htr := spectatorPointTrace_cell_le_const Λ ht hl z hz θ
  rw [← Real.sqrt_mul (inverseWeightConst_nonneg Λ t)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt htr)

/-- The Hölder constant of the point values. -/
private def valueHolderConst (Λ : Lattice) (t γ : ℝ) : ℝ :=
  2 ^ (1 - γ) * Real.sqrt (inverseWeightConst Λ (t - γ))

private lemma valueHolderConst_nonneg (Λ : Lattice) (t γ : ℝ) :
    0 ≤ valueHolderConst Λ t γ := by
  unfold valueHolderConst
  positivity

private theorem spectatorPointValue_holder_const
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (Λ : Lattice) {t γ : ℝ} (ht : 3 / 2 < t) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγt : γ < t - 3 / 2) {l : ℕ} (hl : 1 ≤ l) (z : Modes → H)
    (hz : Summable fun m => supercellFourierWeight (Λ.supercell l hl) m ^ t * ‖z m‖ ^ 2)
    (x x' : Phys) :
    ‖spectatorPointValue z (Interacting.reducePosition (Λ.supercell l hl) x) -
        spectatorPointValue z (Interacting.reducePosition (Λ.supercell l hl) x')‖ ≤
      valueHolderConst Λ t γ * ‖x - x'‖ ^ γ *
        Real.sqrt (supercellSobolevNormSq (Λ.supercell l hl) t z) := by
  let S := Λ.supercell l hl
  have hγt' : 3 / 2 < t - γ := by linarith
  have hz_std := (summable_supercellFourierWeight_iff S t z).mp hz
  have hdiff : HasSum
      (fun m =>
        (UnitAddTorus.mFourier m (Interacting.reducePosition S x) -
          UnitAddTorus.mFourier m (Interacting.reducePosition S x')) • z m)
      (spectatorPointValue z (Interacting.reducePosition S x) -
        spectatorPointValue z (Interacting.reducePosition S x')) := by
    simpa only [spectatorPointValue, sub_smul] using
      (summable_spectatorPointValue ht z hz_std (Interacting.reducePosition S x)).hasSum.sub
        (summable_spectatorPointValue ht z hz_std (Interacting.reducePosition S x')).hasSum
  have hsum := summable_weight_mul_norm S hγt' z hz
  have hbound : ∀ m,
      ‖(UnitAddTorus.mFourier m (Interacting.reducePosition S x) -
          UnitAddTorus.mFourier m (Interacting.reducePosition S x')) • z m‖ ≤
        (2 ^ (1 - γ) * ‖x - x'‖ ^ γ) * (supercellFourierWeight S m ^ (γ / 2) * ‖z m‖) := by
    intro m
    rw [norm_smul]
    calc
      ‖UnitAddTorus.mFourier m (Interacting.reducePosition S x) -
          UnitAddTorus.mFourier m (Interacting.reducePosition S x')‖ * ‖z m‖ ≤
          (2 ^ (1 - γ) * supercellFourierWeight S m ^ (γ / 2) * ‖x - x'‖ ^ γ) * ‖z m‖ :=
        mul_le_mul_of_nonneg_right
          (norm_mFourier_reducePosition_sub_le_rpow hγ0.le hγ1 S m x x') (norm_nonneg _)
      _ = (2 ^ (1 - γ) * ‖x - x'‖ ^ γ) * (supercellFourierWeight S m ^ (γ / 2) * ‖z m‖) := by
        ring
  calc
    ‖spectatorPointValue z (Interacting.reducePosition S x) -
        spectatorPointValue z (Interacting.reducePosition S x')‖ ≤
        (2 ^ (1 - γ) * ‖x - x'‖ ^ γ) *
          ∑' m, supercellFourierWeight S m ^ (γ / 2) * ‖z m‖ :=
      hdiff.norm_le_of_bounded (hsum.hasSum.mul_left _) hbound
    _ ≤ (2 ^ (1 - γ) * ‖x - x'‖ ^ γ) *
          (Real.sqrt (inverseWeightConst Λ (t - γ)) *
            Real.sqrt (supercellSobolevNormSq S t z)) :=
      mul_le_mul_of_nonneg_left (tsum_weight_mul_norm_le Λ hγt' hl z hz) (by positivity)
    _ = valueHolderConst Λ t γ * ‖x - x'‖ ^ γ *
          Real.sqrt (supercellSobolevNormSq S t z) := by
      unfold valueHolderConst
      ring

/-- The Hölder constant of the squared norm of the point values. -/
private def traceHolderConst (Λ : Lattice) (t γ : ℝ) : ℝ :=
  2 * valueHolderConst Λ t γ * Real.sqrt (inverseWeightConst Λ t)

private theorem spectatorPointTrace_holder_const
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (Λ : Lattice) {t γ : ℝ} (ht : 3 / 2 < t) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγt : γ < t - 3 / 2) {l : ℕ} (hl : 1 ≤ l) (z : Modes → H)
    (hz : Summable fun m => supercellFourierWeight (Λ.supercell l hl) m ^ t * ‖z m‖ ^ 2)
    (x x' : Phys) :
    |spectatorPointTrace z (Interacting.reducePosition (Λ.supercell l hl) x) -
        spectatorPointTrace z (Interacting.reducePosition (Λ.supercell l hl) x')| ≤
      traceHolderConst Λ t γ * ‖x - x'‖ ^ γ *
        supercellSobolevNormSq (Λ.supercell l hl) t z := by
  let S := Λ.supercell l hl
  have hS_nn := supercellSobolevNormSq_nonneg S t z
  have hab := spectatorPointValue_holder_const Λ ht hγ0 hγ1 hγt hl z hz x x'
  have ha := spectatorPointValue_cell_le_const Λ ht hl z hz (Interacting.reducePosition S x)
  have hb := spectatorPointValue_cell_le_const Λ ht hl z hz (Interacting.reducePosition S x')
  have hC := valueHolderConst_nonneg Λ t γ
  unfold spectatorPointTrace
  calc
    |‖spectatorPointValue z (Interacting.reducePosition S x)‖ ^ 2 -
        ‖spectatorPointValue z (Interacting.reducePosition S x')‖ ^ 2| =
        |‖spectatorPointValue z (Interacting.reducePosition S x)‖ -
          ‖spectatorPointValue z (Interacting.reducePosition S x')‖| *
          (‖spectatorPointValue z (Interacting.reducePosition S x)‖ +
            ‖spectatorPointValue z (Interacting.reducePosition S x')‖) := by
      rw [show ‖spectatorPointValue z (Interacting.reducePosition S x)‖ ^ 2 -
            ‖spectatorPointValue z (Interacting.reducePosition S x')‖ ^ 2 =
          (‖spectatorPointValue z (Interacting.reducePosition S x)‖ -
            ‖spectatorPointValue z (Interacting.reducePosition S x')‖) *
            (‖spectatorPointValue z (Interacting.reducePosition S x)‖ +
              ‖spectatorPointValue z (Interacting.reducePosition S x')‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ (valueHolderConst Λ t γ * ‖x - x'‖ ^ γ *
          Real.sqrt (supercellSobolevNormSq S t z)) *
        (Real.sqrt (inverseWeightConst Λ t) *
          Real.sqrt (supercellSobolevNormSq S t z) +
          Real.sqrt (inverseWeightConst Λ t) *
            Real.sqrt (supercellSobolevNormSq S t z)) :=
      mul_le_mul ((abs_norm_sub_norm_le _ _).trans hab) (add_le_add ha hb)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = traceHolderConst Λ t γ * ‖x - x'‖ ^ γ *
          (Real.sqrt (supercellSobolevNormSq S t z) *
            Real.sqrt (supercellSobolevNormSq S t z)) := by
      unfold traceHolderConst
      ring
    _ = traceHolderConst Λ t γ * ‖x - x'‖ ^ γ *
          supercellSobolevNormSq S t z := by
      rw [Real.mul_self_sqrt hS_nn]

/-! ### The uniform bounds -/

/-- **Uniform bound of the point values (`3 / 2 < t`).** The constant `C ≥ 0` depends only on `Λ`
and `t`. -/
theorem spectatorPointValue_supercell_bounded (Λ : Lattice) {t : ℝ} (ht : 3 / 2 < t) :
    ∃ C, 0 ≤ C ∧ ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
      {l : ℕ} (hl : 1 ≤ l) (z : Modes → H),
      Summable (fun m => supercellFourierWeight (Λ.supercell l hl) m ^ t * ‖z m‖ ^ 2) →
      ∀ x : Phys,
        ‖spectatorPointValue z (Interacting.reducePosition (Λ.supercell l hl) x)‖ ≤
          C * Real.sqrt (supercellSobolevNormSq (Λ.supercell l hl) t z) :=
  ⟨Real.sqrt (inverseWeightConst Λ t), Real.sqrt_nonneg _, fun hl z hz x =>
    spectatorPointValue_cell_le_const Λ ht hl z hz
      (Interacting.reducePosition (Λ.supercell _ hl) x)⟩

/-- **Uniform Hölder bound of the point values (`3 / 2 < t`, `0 < γ ≤ 1`, `γ < t - 3 / 2`).** The
constant `C ≥ 0` depends only on `Λ`, `t` and `γ`. -/
theorem spectatorPointValue_supercell_holder (Λ : Lattice) {t γ : ℝ} (ht : 3 / 2 < t)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγt : γ < t - 3 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
      {l : ℕ} (hl : 1 ≤ l) (z : Modes → H),
      Summable (fun m => supercellFourierWeight (Λ.supercell l hl) m ^ t * ‖z m‖ ^ 2) →
      ∀ x x' : Phys,
        ‖spectatorPointValue z (Interacting.reducePosition (Λ.supercell l hl) x) -
            spectatorPointValue z (Interacting.reducePosition (Λ.supercell l hl) x')‖ ≤
          C * ‖x - x'‖ ^ γ *
            Real.sqrt (supercellSobolevNormSq (Λ.supercell l hl) t z) :=
  ⟨valueHolderConst Λ t γ, valueHolderConst_nonneg Λ t γ, fun hl z hz x x' =>
    spectatorPointValue_holder_const Λ ht hγ0 hγ1 hγt hl z hz x x'⟩

/-- **Bounds on a ball about a nucleus.** If `ρ` agrees with `spectatorPointTrace z` on the ball
`closedBall R r₀` and the squared `H^t` norm of `z` is at most `B`, then `ρ ≤ C * B` and
`|ρ(x) - ρ(x')| ≤ C * B * ‖x - x'‖^γ` on this ball, where `C` depends only on `Λ`, `t` and `γ`. -/
theorem spectatorPointTrace_bounds_near_nucleus
    (Λ : Lattice) {t γ : ℝ} (ht : 3 / 2 < t) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγt : γ < t - 3 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
      {l : ℕ} (hl : 1 ≤ l) (R : Phys) (r₀ B : ℝ) (ρ : Cell → ℝ) (z : Modes → H),
      Summable (fun m => supercellFourierWeight (Λ.supercell l hl) m ^ t * ‖z m‖ ^ 2) →
      (∀ x ∈ Metric.closedBall R r₀,
        ρ (Interacting.reducePosition (Λ.supercell l hl) x) =
          spectatorPointTrace z (Interacting.reducePosition (Λ.supercell l hl) x)) →
      supercellSobolevNormSq (Λ.supercell l hl) t z ≤ B →
      (∀ x ∈ Metric.closedBall R r₀,
        ρ (Interacting.reducePosition (Λ.supercell l hl) x) ≤ C * B) ∧
      (∀ x ∈ Metric.closedBall R r₀, ∀ x' ∈ Metric.closedBall R r₀,
        |ρ (Interacting.reducePosition (Λ.supercell l hl) x) -
            ρ (Interacting.reducePosition (Λ.supercell l hl) x')| ≤
          C * B * ‖x - x'‖ ^ γ) := by
  let C := max (inverseWeightConst Λ t) (traceHolderConst Λ t γ)
  have hC0 : 0 ≤ C := le_max_of_le_left (inverseWeightConst_nonneg Λ t)
  refine ⟨C, hC0, fun hl R r₀ B ρ z hz hρ hB => ⟨?_, ?_⟩⟩
  · intro x hx
    let S := Λ.supercell _ hl
    have hB0 : 0 ≤ B := (supercellSobolevNormSq_nonneg S t z).trans hB
    rw [hρ x hx]
    calc
      spectatorPointTrace z (Interacting.reducePosition S x) ≤
          inverseWeightConst Λ t * supercellSobolevNormSq S t z :=
        spectatorPointTrace_cell_le_const Λ ht hl z hz (Interacting.reducePosition S x)
      _ ≤ C * B :=
        mul_le_mul (le_max_left _ _) hB
          (supercellSobolevNormSq_nonneg S t z) hC0
  · intro x hx x' hx'
    let S := Λ.supercell _ hl
    rw [hρ x hx, hρ x' hx']
    calc
      |spectatorPointTrace z (Interacting.reducePosition S x) -
          spectatorPointTrace z (Interacting.reducePosition S x')| ≤
          traceHolderConst Λ t γ * ‖x - x'‖ ^ γ *
            supercellSobolevNormSq S t z :=
        spectatorPointTrace_holder_const Λ ht hγ0 hγ1 hγt hl z hz x x'
      _ = (traceHolderConst Λ t γ * supercellSobolevNormSq S t z) *
            ‖x - x'‖ ^ γ := by ring
      _ ≤ (C * B) * ‖x - x'‖ ^ γ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right _ _) hB
            (supercellSobolevNormSq_nonneg S t z) hC0)
          (Real.rpow_nonneg (norm_nonneg _) _)
      _ = C * B * ‖x - x'‖ ^ γ := by ring

end ThermalCrystals.Ground
