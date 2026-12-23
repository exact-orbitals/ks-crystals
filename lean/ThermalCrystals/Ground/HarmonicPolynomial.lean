module

public import ThermalCrystals.Defs

/-!
# Homogeneous harmonic polynomials on ℝ³

The homogeneous polynomials of degree `d` with zero Laplacian form a space of dimension at least
`2d + 1`, by counting dimensions for the Laplacian from degree `d` to degree `d - 2`. Their
values at the points of space are smooth functions that satisfy Euler's identity.
-/

@[expose] public noncomputable section

open MvPolynomial Module

namespace ThermalCrystals.Ground

/-- Real polynomials in the three Cartesian coordinates of `ℝ³`. -/
abbrev Poly3 := MvPolynomial (Fin 3) ℝ

/-- The algebraic Laplacian `∑ᵢ ∂ᵢ²` on polynomials. -/
def polyLap : Poly3 →ₗ[ℝ] Poly3 :=
  ∑ i : Fin 3, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

theorem polyLap_apply (p : Poly3) : polyLap p = ∑ i : Fin 3, pderiv i (pderiv i p) := by
  simp [polyLap]

/-- Homogeneous harmonic polynomials of degree `d` (solid harmonics). -/
def harmSpace (d : ℕ) : Submodule ℝ Poly3 :=
  homogeneousSubmodule (Fin 3) ℝ d ⊓ LinearMap.ker polyLap

theorem mem_harmSpace {d : ℕ} {p : Poly3} :
    p ∈ harmSpace d ↔ p.IsHomogeneous d ∧ polyLap p = 0 := by
  simp [harmSpace, mem_homogeneousSubmodule]

theorem polyLap_isHomogeneous {d : ℕ} {p : Poly3} (hp : p.IsHomogeneous d) :
    (polyLap p).IsHomogeneous (d - 2) := by
  rw [polyLap_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h := (hp.pderiv (i := i)).pderiv (i := i)
  rwa [Nat.sub_sub] at h

/-- A homogeneous polynomial of degree `0` is constant, so its derivatives vanish. -/
theorem pderiv_eq_zero_of_isHomogeneous_zero {p : Poly3} (hp : p.IsHomogeneous 0) (i : Fin 3) :
    pderiv i p = 0 := by
  have h := (totalDegree_zero_iff_isHomogeneous (Fin 3) (p := p)).2 hp
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

theorem polyLap_eq_zero_of_lt_two {d : ℕ} (hd : d < 2) {p : Poly3} (hp : p.IsHomogeneous d) :
    polyLap p = 0 := by
  rw [polyLap_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : (pderiv i p).IsHomogeneous 0 := by
    have := hp.pderiv (i := i)
    rwa [show d - 1 = 0 by omega] at this
  simp [pderiv_eq_zero_of_isHomogeneous_zero h1]

/-- The number of monomials of degree `d` in three variables. -/
theorem finrank_homogeneous (d : ℕ) :
    finrank ℝ (homogeneousSubmodule (Fin 3) ℝ d) = (d + 2).choose 2 := by
  classical
  have hset : {s : Fin 3 →₀ ℕ | s.degree = d} =
      ((Finset.univ : Finset (Fin 3)).finsuppAntidiag d : Set (Fin 3 →₀ ℕ)) := by
    ext s
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [homogeneousSubmodule_eq_finsupp_supported, hset, AddMonoidAlgebra.supported,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    (Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) _).finrank_eq, finrank_finsupp_self]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin]
  rw [show 3 + d - 1 = d + 2 by omega]
  exact Nat.choose_symm_of_eq_add (by ring)

/-- The Laplacian as a map between homogeneous spaces. -/
def polyLapHom (d : ℕ) :
    homogeneousSubmodule (Fin 3) ℝ d →ₗ[ℝ] homogeneousSubmodule (Fin 3) ℝ (d - 2) :=
  (polyLap.domRestrict _).codRestrict _ fun p =>
    (mem_homogeneousSubmodule _ _).2 (polyLap_isHomogeneous ((mem_homogeneousSubmodule _ _).1 p.2))

theorem finrank_harmSpace_eq_ker (d : ℕ) :
    finrank ℝ (harmSpace d) = finrank ℝ (LinearMap.ker (polyLapHom d)) := by
  refine LinearEquiv.finrank_eq ?_
  refine
    { toFun := fun p => ⟨⟨p.1, (Submodule.mem_inf.1 p.2).1⟩, ?_⟩
      invFun := fun p => ⟨p.1.1, Submodule.mem_inf.2 ⟨p.1.2, ?_⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · rw [LinearMap.mem_ker]
    ext1
    exact (Submodule.mem_inf.1 p.2).2
  · have := congrArg Subtype.val (LinearMap.mem_ker.1 p.2)
    exact LinearMap.mem_ker.2 this

instance (d : ℕ) : FiniteDimensional ℝ (homogeneousSubmodule (Fin 3) ℝ d) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (Fin 3) ℝ d)

instance (d : ℕ) : FiniteDimensional ℝ (harmSpace d) :=
  Submodule.finiteDimensional_inf_left _ _

/-- **Dimension bound.** `2d + 1 ≤ dim harmSpace d`, by rank–nullity for the Laplacian
`P_d → P_{d-2}`. -/
theorem two_mul_add_one_le_finrank_harmSpace (d : ℕ) : 2 * d + 1 ≤ finrank ℝ (harmSpace d) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (polyLapHom d)
  rw [finrank_homogeneous, ← finrank_harmSpace_eq_ker] at hrn
  rcases Nat.lt_or_ge d 2 with hd | hd
  · have hzero : LinearMap.range (polyLapHom d) = ⊥ := by
      refine LinearMap.range_eq_bot.2 (LinearMap.ext fun p => ?_)
      ext1
      exact polyLap_eq_zero_of_lt_two hd ((mem_homogeneousSubmodule _ _).1 p.2)
    rw [hzero, finrank_bot, zero_add] at hrn
    interval_cases d <;> simp_all
  · have hle : finrank ℝ (LinearMap.range (polyLapHom d)) ≤ (d - 2 + 2).choose 2 := by
      have := Submodule.finrank_le (LinearMap.range (polyLapHom d))
      rwa [finrank_homogeneous] at this
    have h2 : (d - 2 + 2).choose 2 = d.choose 2 := by
      congr 1
      omega
    have e1 : (d + 2).choose 2 = d.choose 2 + (2 * d + 1) := by
      have a : (d + 2).choose 2 = (d + 1).choose 1 + (d + 1).choose 2 := Nat.choose_succ_succ (d + 1) 1
      have b : (d + 1).choose 2 = d.choose 1 + d.choose 2 := Nat.choose_succ_succ d 1
      rw [Nat.choose_one_right] at a b
      omega
    have := hle.trans h2.le
    omega

/-! ## Evaluation on `ℝ³` -/

/-- Evaluation of a polynomial at a point of `ℝ³`. -/
def peval (p : Poly3) (x : Phys) : ℝ := eval (fun i => x i) p

@[simp] theorem peval_add (p q : Poly3) (x : Phys) : peval (p + q) x = peval p x + peval q x := by
  simp [peval]

@[simp] theorem peval_sub (p q : Poly3) (x : Phys) : peval (p - q) x = peval p x - peval q x := by
  simp [peval]

@[simp] theorem peval_mul (p q : Poly3) (x : Phys) : peval (p * q) x = peval p x * peval q x := by
  simp [peval]

@[simp] theorem peval_smul_poly (c : ℝ) (p : Poly3) (x : Phys) :
    peval (c • p) x = c * peval p x := by
  simp [peval]

@[simp] theorem peval_one (x : Phys) : peval 1 x = 1 := by simp [peval]

@[simp] theorem peval_C (c : ℝ) (x : Phys) : peval (C c) x = c := by simp [peval]

@[simp] theorem peval_X (i : Fin 3) (x : Phys) : peval (X i) x = x i := by simp [peval]

@[simp] theorem peval_sum {ι : Type*} (s : Finset ι) (p : ι → Poly3) (x : Phys) :
    peval (∑ i ∈ s, p i) x = ∑ i ∈ s, peval (p i) x := by
  simp [peval, map_sum]

@[simp] theorem peval_zero (x : Phys) : peval 0 x = 0 := by simp [peval]

@[simp] theorem peval_natCast (n : ℕ) (x : Phys) : peval (n : Poly3) x = n := by simp [peval]

/-- The derivative of a polynomial function is given by the formal partial derivatives. -/
theorem hasFDerivAt_peval (p : Poly3) (x : Phys) :
    HasFDerivAt (peval p)
      (∑ i : Fin 3, peval (pderiv i p) x • (EuclideanSpace.proj i : Phys →L[ℝ] ℝ)) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C, peval_zero, zero_smul, Finset.sum_const_zero]
    exact (hasFDerivAt_const a x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp)
  | add p q hp hq =>
    have h := hp.add hq
    have hd : (∑ i : Fin 3, peval (pderiv i (p + q)) x • (EuclideanSpace.proj i : Phys →L[ℝ] ℝ)) =
        (∑ i : Fin 3, peval (pderiv i p) x • (EuclideanSpace.proj i : Phys →L[ℝ] ℝ)) +
          ∑ i : Fin 3, peval (pderiv i q) x • (EuclideanSpace.proj i : Phys →L[ℝ] ℝ) := by
      simp only [map_add, peval_add, add_smul, Finset.sum_add_distrib]
    rw [hd]
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun y : Phys => y i) (EuclideanSpace.proj i : Phys →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Phys →L[ℝ] ℝ).hasFDerivAt
    have h := hp.mul hX
    have hd : (∑ j : Fin 3, peval (pderiv j (p * X i)) x • (EuclideanSpace.proj j : Phys →L[ℝ] ℝ)) =
        peval p x • (EuclideanSpace.proj i : Phys →L[ℝ] ℝ) +
          x i • ∑ j : Fin 3, peval (pderiv j p) x • (EuclideanSpace.proj j : Phys →L[ℝ] ℝ) := by
      ext v
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, peval_add, peval_mul, peval_X,
        add_apply, smul_apply, sum_apply,
        EuclideanSpace.proj, PiLp.proj_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp [Pi.single_apply, apply_ite (fun q => peval q x), mul_comm, mul_left_comm]
    rw [hd]
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)

theorem continuous_peval (p : Poly3) : Continuous (peval p) :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_peval p x).continuousAt

theorem differentiable_peval (p : Poly3) : Differentiable ℝ (peval p) :=
  fun x => (hasFDerivAt_peval p x).differentiableAt

theorem fderiv_peval_apply (p : Poly3) (x v : Phys) :
    fderiv ℝ (peval p) x v = ∑ i : Fin 3, peval (pderiv i p) x * v i := by
  rw [(hasFDerivAt_peval p x).fderiv]
  simp

/-- Homogeneity of the evaluated polynomial. -/
theorem peval_smul {d : ℕ} {p : Poly3} (hp : p.IsHomogeneous d) (c : ℝ) (x : Phys) :
    peval p (c • x) = c ^ d * peval p x := by
  have h := hp.eval_smul c (fun i => x i)
  simpa [peval, Pi.smul_def] using h

/-- Euler's identity `∑ xᵢ ∂ᵢ p = d p` for a homogeneous polynomial of degree `d`. -/
theorem peval_euler {d : ℕ} {p : Poly3} (hp : p.IsHomogeneous d) (x : Phys) :
    ∑ i : Fin 3, x i * peval (pderiv i p) x = d * peval p x := by
  have h := congrArg (fun q => peval q x) hp.sum_X_mul_pderiv
  simpa [nsmul_eq_mul] using h

/-- A polynomial is a smooth function on `ℝ³`. -/
theorem contDiff_peval (p : Poly3) : ContDiff ℝ (⊤ : ℕ∞) (peval p) := by
  change ContDiff ℝ (⊤ : ℕ∞) fun x : Phys => eval (fun i => x i) p
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using contDiff_const
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | mul_X p i hp => simpa only [eval_mul, eval_X] using hp.mul (by fun_prop)

end ThermalCrystals.Ground
