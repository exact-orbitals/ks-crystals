module

public import ThermalCrystals.Ground.ShellSelection
public import ThermalCrystals.CountConfigurationCutoff

/-! # The derivatives of a family of cutoffs divided by the root of the sum of their squares -/

@[expose] public noncomputable section
open Finset
namespace ThermalCrystals.Ground.ShellSelection
open SmoothMultiplier RadialCountCutoff

variable {S : Lattice} {n : ℕ} {ι : Type*} [Fintype ι]

/-- The sum of the squares of a finite family. -/
def sumSquares (T : ι → Rep n) : Rep n := ∑ k, T k * T k

private theorem sumSquares_apply (T : ι → Rep n) (q : SectorConfig n) :
    sumSquares T q = ∑ k, (T k q)^2 := by
  simp only [sumSquares, ContinuousMap.sum_apply, ContinuousMap.mul_apply, sq]

/-- The derivatives of the sum of the squares. -/
def sumSquaresJet (T : ι → Rep n) (D : ∀ k, Derivatives S (T k)) :
    Derivatives S (sumSquares T) where
  d i a := ∑ k, (productJet (D k) (D k)).d i a
  dd i a := ∑ k, (productJet (D k) (D k)).dd i a
  first i a q t := by
    let X := fun r => sectorDisplace S (sectorAxis i a r) q
    change HasDerivAt (fun r => sumSquares T (X r)) ((∑ k, (productJet (D k) (D k)).d i a) (X t)) t
    simp only [sumSquares, ContinuousMap.sum_apply]
    apply HasDerivAt.fun_sum
    intro k _
    exact (productJet (D k) (D k)).first i a q t
  second i a q t := by
    let X := fun r => sectorDisplace S (sectorAxis i a r) q
    change HasDerivAt (fun r => (∑ k, (productJet (D k) (D k)).d i a) (X r))
      ((∑ k, (productJet (D k) (D k)).dd i a) (X t)) t
    simp only [ContinuousMap.sum_apply]
    apply HasDerivAt.fun_sum
    intro k _
    exact (productJet (D k) (D k)).second i a q t

/-- The inverse square root of a positive function. -/
def invSqrt (g : Rep n) (p : ∀ q, 0 < g q) : Rep n :=
  ⟨fun q => (Real.sqrt (g q))⁻¹, (Real.continuous_sqrt.comp g.continuous).inv₀
    fun q => (Real.sqrt_pos.mpr (p q)).ne'⟩

/-- The first derivative of the inverse square root, for the derivative `v` of `g`. -/
def invSqrtDeriv (g : Rep n) (p : ∀ q, 0 < g q) (v : Rep n) : Rep n :=
  (-(1/2) : ℝ) • (invSqrt g p ^ 3 * v)

private theorem invSqrt_along (g : Rep n) (p : ∀ q, 0 < g q) (i : Fin n) (a : Fin 3)
    (v : Rep n) (d : WeightedDerivatives.Along S i a g v) :
    WeightedDerivatives.Along S i a (invSqrt g p) (invSqrtDeriv g p v) := by
  intro q t
  let X := fun r => sectorDisplace S (sectorAxis i a r) q
  have h : HasDerivAt (fun r => g (X r)) (v (X t)) t := d q t
  have hp := Real.sqrt_pos.mpr (p (X t))
  have h₁ := (h.sqrt (p (X t)).ne').inv hp.ne'
  apply h₁.congr_deriv
  change -(v (X t) / (2 * Real.sqrt (g (X t)))) / Real.sqrt (g (X t)) ^ 2 =
    -(1/2) * ((Real.sqrt (g (X t)))⁻¹ ^ 3 * v (X t))
  field_simp

/-- The derivatives of the inverse square root. -/
def invSqrtJet (g : Rep n) (D : Derivatives S g) (p : ∀ q, 0 < g q) :
    Derivatives S (invSqrt g p) where
  d i a := invSqrtDeriv g p (D.d i a)
  dd i a := (-(1/2) : ℝ) •
    ((3 : ℝ) • (invSqrt g p ^ 2 * invSqrtDeriv g p (D.d i a)) * D.d i a +
      invSqrt g p ^ 3 * D.dd i a)
  first i a := by exact invSqrt_along g p i a _ (D.first i a)
  second i a q t := by
    let X := fun r => sectorDisplace S (sectorAxis i a r) q
    have h : HasDerivAt (fun r => invSqrt g p (X r)) (invSqrtDeriv g p (D.d i a) (X t)) t :=
      invSqrt_along g p i a _ (D.first i a) q t
    have hv : HasDerivAt (fun r => (D.d i a) (X r)) ((D.dd i a) (X t)) t := D.second i a q t
    have h₁ := (((h.pow 3).mul hv).const_mul (-(1/2) : ℝ))
    apply h₁.congr_deriv
    change _ = -(1/2) * ((3*((invSqrt g p (X t))^2 * invSqrtDeriv g p (D.d i a) (X t))) *
        (D.d i a) (X t) + (invSqrt g p (X t))^3 * (D.dd i a) (X t))
    norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    ring

/-- The family `T` divided by the root of the sum of its squares, which is positive everywhere. -/
def normalizedCutoff (T : ι → Rep n) (p : ∀ q, 0 < ∑ k, (T k q)^2) (k : ι) : Rep n :=
  T k * invSqrt (sumSquares T) (fun q => by rw [sumSquares_apply]; exact p q)

/-- The derivatives of `normalizedCutoff`. -/
def normalizedCutoffDerivatives (T : ι → Rep n) (D : ∀ k, Derivatives S (T k))
    (p : ∀ q, 0 < ∑ k, (T k q)^2) (k : ι) : Derivatives S (normalizedCutoff T p k) :=
  productJet (D k) (invSqrtJet (sumSquares T) (sumSquaresJet T D) _)

theorem normalizedCutoff_apply (T : ι → Rep n) (p : ∀ q, 0 < ∑ k, (T k q)^2) (k : ι)
    (q : SectorConfig n) : normalizedCutoff T p k q = normalized (fun b => T b q) k := by
  change T k q * (Real.sqrt (sumSquares T q))⁻¹ = T k q / _
  rw [sumSquares_apply, div_eq_mul_inv]

theorem normalizedCutoffDerivatives_d (T : ι → Rep n) (D : ∀ k, Derivatives S (T k))
    (p : ∀ q, 0 < ∑ k, (T k q)^2) (k : ι) (i : Fin n) (a : Fin 3) (q : SectorConfig n) :
    (normalizedCutoffDerivatives T D p k).d i a q =
      normalizedD (fun b => T b q) (fun b => (D b).d i a q) k := by
  have hsum : ((sumSquaresJet T D).d i a) q = 2 * ∑ b, T b q * (D b).d i a q := by
    simp only [sumSquaresJet, ContinuousMap.sum_apply, productJet, ContinuousMap.add_apply,
      ContinuousMap.mul_apply, Finset.mul_sum]
    exact sum_congr rfl fun b _ => by ring
  change (D k).d i a q * (Real.sqrt (sumSquares T q))⁻¹ +
    T k q * (-(1/2) * ((Real.sqrt (sumSquares T q))⁻¹ ^ 3 * ((sumSquaresJet T D).d i a) q)) = _
  rw [sumSquares_apply, hsum]
  unfold normalizedD
  let s := ∑ b, T b q ^ 2
  let z := ∑ b, T b q * (D b).d i a q
  change _ = ((D k).d i a q - T k q * z / s) / Real.sqrt s
  have h : 0 < s := p q
  have hs := Real.sq_sqrt h.le
  have hr := (Real.sqrt_pos.mpr h).ne'
  change (D k).d i a q * (Real.sqrt s)⁻¹ + T k q * (-(1/2) * ((Real.sqrt s)⁻¹ ^ 3 * (2*z))) = _
  have algebra (x dx z r s : ℝ) (hr : r ≠ 0) (e : r^2 = s) :
      dx * r⁻¹ + x * (-(1/2) * (r⁻¹ ^ 3 * (2*z))) = (dx - x*z/s)/r := by
    subst s
    field_simp
    ring
  exact algebra _ _ _ _ _ hr hs

end ThermalCrystals.Ground.ShellSelection
