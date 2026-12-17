import ThermalCrystals.Ground.OneHoleOccupiedFieldP4

/-! # A single signed selector for all even occupied field powers -/

noncomputable section
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol OneHoleOccupiedField

/-- The half-line selector for (p=2n+4). Multiplying the preceding
selector by the same signed coordinate advances the moment by two. -/
def evenMomentSelector (n : ℕ) (x : ℝ) : ℝ := x^n * p4Selector x

theorem evenMomentSelector_sq (n : ℕ) (x : ℝ) :
    (evenMomentSelector n x)^2 = max x 0 ^ (2*n+3) := by
  rw [evenMomentSelector, mul_pow, p4Selector_sq]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, ← pow_mul, ← pow_add, Nat.mul_comm n 2]
  · simp [max_eq_right hx]

theorem evenMomentSelector_signed (n : ℕ) (x : ℝ) :
    x * evenMomentSelector n x ^ 2 + (-x) * evenMomentSelector n (-x) ^ 2 =
      |x| ^ (2*n+4) := by
  rw [evenMomentSelector_sq, evenMomentSelector_sq]
  rcases le_total 0 x with hx | hx
  · simp only [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), zero_pow (by omega : 2*n+3 ≠ 0),
      mul_zero, add_zero, abs_of_nonneg hx]
    rw [pow_succ' x (2*n+3)]
  · simp only [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_pow (by omega : 2*n+3 ≠ 0),
      mul_zero, zero_add, abs_of_nonpos hx]
    rw [pow_succ' (-x) (2*n+3)]

private theorem selector_sq_pair (n : ℕ) (x : ℝ) :
    (evenMomentSelector n x)^2 + (evenMomentSelector n (-x))^2 = |x|^(2*n+3) := by
  rw [evenMomentSelector_sq, evenMomentSelector_sq]
  rcases le_total 0 x with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

private theorem selector_slope_pair (n : ℕ) (x : ℝ) :
    (x^n * Real.sqrt x)^2 + ((-x)^n * Real.sqrt (-x))^2 = |x|^(2*n+1) := by
  rcases le_total 0 x with hx | hx
  · simp only [mul_pow, Real.sq_sqrt hx, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hx),
      zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero, abs_of_nonneg hx]
    rw [← pow_mul, Nat.mul_comm n 2, pow_succ]
  · simp only [mul_pow, Real.sq_sqrt (neg_nonneg.mpr hx), Real.sqrt_eq_zero_of_nonpos hx,
      zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_add, abs_of_nonpos hx]
    rw [← pow_mul, Nat.mul_comm n 2, pow_succ]

/-- The two signs have no cutoff or slope overlap away from the zero
field. At every even power the cost is a cutoff term of degree (p-1)
and a field-gradient term of degree (p-3). -/
theorem evenMomentSelector_pair_grad_sq (n : ℕ) (x a b d : ℝ) :
    (a * evenMomentSelector n x + b * (((n : ℝ)+3/2) * (x^n * Real.sqrt x)) * d)^2 +
    (a * evenMomentSelector n (-x) - b * (((n : ℝ)+3/2) * ((-x)^n * Real.sqrt (-x))) * d)^2 ≤
      2*a^2 * |x|^(2*n+3) + 2*(((n : ℝ)+3/2)^2*b^2*d^2) * |x|^(2*n+1) := by
  let c := (n : ℝ)+3/2
  have H (u v : ℝ) : (u+v)^2 ≤ 2*u^2 + 2*v^2 := by nlinarith only [sq_nonneg (u-v)]
  have hp := H (a * evenMomentSelector n x) (b*(c*(x^n*Real.sqrt x))*d)
  have hm := H (a * evenMomentSelector n (-x)) (-(b*(c*((-x)^n*Real.sqrt (-x)))*d))
  have hsum := add_le_add hp hm
  have hr1 := congrArg (fun y : ℝ => 2*a^2*y) (selector_sq_pair n x)
  have hr2 := congrArg (fun y : ℝ => 2*(c^2*b^2*d^2)*y) (selector_slope_pair n x)
  change _ ≤ 2*a^2 * |x|^(2*n+3) + 2*(c^2*b^2*d^2)*|x|^(2*n+1)
  change (_ + b*(c*(x^n*Real.sqrt x))*d)^2 +
    (_ - b*(c*((-x)^n*Real.sqrt (-x)))*d)^2 ≤ _
  nlinarith only [hsum, hr1, hr2]

/-- Same occupation prefactor as the checked fourth-power gate, with
only the signed selector advanced. -/
def evenMomentSymbol (n : ℕ) {N : ℕ} (χ : Cell → ℝ) (Y : (Fin N → Cell) → ℝ)
    (i : Fin N) (σ : ℝ) (q : Fin N → Cell) : ℝ :=
  match n with
  | 0 => p4Symbol χ Y i σ q
  | k+1 => p4Symbol χ Y i σ q * (σ * Y q)^(k+1)

theorem evenMomentSymbol_eq_product (n : ℕ) {N : ℕ} (χ : Cell → ℝ)
    (Y : (Fin N → Cell) → ℝ) (i : Fin N) (σ : ℝ) (q : Fin N → Cell) :
    evenMomentSymbol n χ Y i σ q = p4Symbol χ Y i σ q * (σ * Y q)^n := by
  cases n <;> simp [evenMomentSymbol]

theorem evenMomentSymbol_smooth (n : ℕ) {S : Lattice} {N : ℕ} {χ : Cell → ℝ} {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (i : Fin N) (σ : ℝ) :
    ContDiff ℝ 1 (lift S (evenMomentSymbol n χ Y i σ)) := by
  rw [show lift S (evenMomentSymbol n χ Y i σ) =
      fun x => lift S (p4Symbol χ Y i σ) x * (σ * lift S Y x)^n from
    funext fun x => evenMomentSymbol_eq_product n χ Y i σ (fun j => greenProjection S (x j))]
  exact (p4Symbol_smooth hχ hY i σ).mul ((contDiff_const.mul hY).pow n)

theorem evenMomentSymbol_perm (n : ℕ) {N : ℕ} (χ : Cell → ℝ) (Y : (Fin N → Cell) → ℝ)
    (π : Equiv.Perm (Fin N)) (q : Fin N → Cell) (hY : Y (q ∘ π) = Y q) (i : Fin N) (σ : ℝ) :
    evenMomentSymbol n χ Y i σ (q ∘ π) = evenMomentSymbol n χ Y (π i) σ q := by
  rw [evenMomentSymbol_eq_product, evenMomentSymbol_eq_product, p4Symbol_perm χ Y π q hY, hY]

/-- The two signed gate pairings sum to the unchanged occupation
prefactor times the selected even power. -/
theorem evenMomentSymbol_signed (a : ℕ) {N : ℕ} (χ : Cell → ℝ) (Y : (Fin N → Cell) → ℝ)
    (q : Fin N → Cell) :
    let A := ∑ i : Fin N, χ (q i)^2;
    (∑ i : Fin N, (Y q * evenMomentSymbol a χ Y i 1 q ^ 2 +
      (-Y q) * evenMomentSymbol a χ Y i (-1) q ^ 2)) = A*(1+A)*(Y q)^(2*a+4) := by
  intro A
  have hA : 0 ≤ 1+A := by dsimp [A]; positivity
  have hf (i : Fin N) (σ : ℝ) :
      evenMomentSymbol a χ Y i σ q =
        χ (q i) * Real.sqrt (1+A) * evenMomentSelector a (σ * Y q) := by
    simp only [evenMomentSymbol_eq_product, p4Symbol, evenMomentSelector, A]
    ring
  have h (i : Fin N) :
      Y q * evenMomentSymbol a χ Y i 1 q^2 + (-Y q)*evenMomentSymbol a χ Y i (-1) q^2 =
        (χ (q i)^2) * ((1+A)*(Y q)^(2*a+4)) := by
    rw [hf, hf, one_mul, neg_one_mul]
    have H := evenMomentSelector_signed a (Y q)
    have hEven : Even (2*a+4) := ⟨a+2, by omega⟩
    rw [← abs_pow, abs_of_nonneg (hEven.pow_nonneg _)] at H
    simp only [mul_pow, Real.sq_sqrt hA]
    linear_combination (χ (q i)^2 * (1+A)) * H
  simp only [h, ← Finset.sum_mul]
  change A*((1+A)*(Y q)^(2*a+4)) = _
  ring

/-- The multiplier representative, reducing definitionally to the
fourth-power gate at index zero. -/
def evenMomentGate (a : ℕ) {S : Lattice} {N : ℕ} {χ : Cell → ℝ} {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (i : Fin N) (σ : ℝ) : Rep N :=
  rep S _ (evenMomentSymbol_smooth a hχ hY i σ)

theorem evenMoment_signed_gate_mass_sq (a : ℕ) {S : Lattice} {N : ℕ} {χ : Cell → ℝ}
    {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (q : SectorConfig N) :
    let A := ∑ i, χ (q i).1 ^ 2;
    let F := Y (fun k => (q k).1);
    (∑ i : Fin N, ((evenMomentGate a hχ hY i 1 q)^2 +
      (evenMomentGate a hχ hY i (-1) q)^2)) = A*(1+A)*|F|^(2*a+3) := by
  intro A F
  have hA : 0 ≤ 1 + A := by dsimp only [A]; positivity
  have hf (i : Fin N) (σ : ℝ) :
      evenMomentGate a hχ hY i σ q =
        χ (q i).1 * Real.sqrt (1+A) * evenMomentSelector a (σ*F) := by
    change evenMomentSymbol a χ Y i σ (fun j => (q j).1) = _
    simp only [evenMomentSymbol_eq_product, p4Symbol, evenMomentSelector, A, F]
    ring
  have h (i : Fin N) : (evenMomentGate a hχ hY i 1 q)^2 +
      (evenMomentGate a hχ hY i (-1) q)^2 =
      χ (q i).1^2 * ((1+A)*|F|^(2*a+3)) := by
    rw [hf, hf, one_mul, neg_one_mul]
    simp only [mul_pow, Real.sq_sqrt hA]
    rw [← mul_add, selector_sq_pair]
    ring
  simp_rw [h, ← Finset.sum_mul]
  change A*((1+A)*|F|^(2*a+3)) = _
  ring

/-- The native derivative row of the powered gate, built from the same
periodic first-derivative machinery as the fourth-power gate. -/
def evenMomentGateFirst (a : ℕ) {S : Lattice} {N : ℕ} {χ : Cell → ℝ} {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (i : Fin N) (σ : ℝ) :
    FirstDerivatives S (evenMomentGate a hχ hY i σ) :=
  first (evenMomentSymbol_smooth a hχ hY i σ)

private theorem evenMomentSelector_prod_slope (a : ℕ) (x : ℝ) :
    x^a * ((3/2:ℝ)*Real.sqrt x) + p4Selector x * ((a:ℝ)*x^(a-1)) =
      ((a:ℝ)+3/2) * (x^a * Real.sqrt x) := by
  cases a with
  | zero => simp
  | succ a =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, p4Selector, pow_succ]
    ring

/-- Advance the physical one-slot gradient formula by the product rule.
In particular, the derivative is valid at a zero of the field, including
for the sixth-power gate. -/
theorem evenMomentGate_first_eq_slot (a : ℕ) {S : Lattice} {N : ℕ} {χ : Cell → ℝ}
    {Y : (Fin N → Cell) → ℝ} (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (i k : Fin N) (j : Fin 3) (σ : ℝ)
    (q : SectorConfig N) (x : Fin N → Phys) (hx : ∀ k, greenProjection S (x k) = (q k).1) :
    let e := EuclideanSpace.single j (1 : ℝ);
    let c := fun k => χ (q k).1;
    let A := ∑ t, c t ^ 2;
    let F := Y (fun k => (q k).1);
    let c' := fderiv ℝ (fun z => χ (greenProjection S z)) (x k) e;
    let F' := fderiv ℝ (fun z => lift S Y (Function.update x k z)) (x k) e;
    (evenMomentGateFirst a hχ hY i σ).d k j q =
      ((if i = k then c' else 0) * Real.sqrt (1+A) +
        c i * (c k * c' / Real.sqrt (1+A))) * evenMomentSelector a (σ*F) +
        c i * Real.sqrt (1+A) * ((((a : ℝ)+3/2) * ((σ*F)^a * Real.sqrt (σ*F))) * (σ*F')) := by
  classical
  intro e c A F c' F'
  let U (z : Phys) := lift S (p4Symbol χ Y i σ) (Function.update x k z)
  let T (z : Phys) := σ * lift S Y (Function.update x k z)
  let b := c i * Real.sqrt (1 + A)
  let v := (if i = k then c' else 0) * Real.sqrt (1 + A) + c i * (c k * c' / Real.sqrt (1+A))
  let f := σ*F
  let f' := σ*F'
  have hread := first_eq_slot (evenMomentSymbol_smooth a hχ hY i σ) k j q x hx
  have hprod : (fun z => lift S (evenMomentSymbol a χ Y i σ) (Function.update x k z)) =
      fun z => U z * (T z)^a :=
    funext fun z => evenMomentSymbol_eq_product a χ Y i σ
      (fun t => greenProjection S (Function.update x k z t))
  rw [hprod] at hread
  change (evenMomentGateFirst a hχ hY i σ).d k j q = fderiv ℝ (fun z => U z * (T z)^a) (x k) e at hread
  have hUc : ContDiff ℝ 1 U := (p4Symbol_smooth hχ hY i σ).comp (contDiff_update 1 x k)
  have hTc : ContDiff ℝ 1 T := contDiff_const.mul (hY.comp (contDiff_update 1 x k))
  have hU0 : U (x k) = b * p4Selector f := by
    dsimp only [U]
    rw [Function.update_eq_self]
    change p4Symbol χ Y i σ (fun t => greenProjection S (x t)) = _
    simp_rw [hx]
    rfl
  have hT0 : T (x k) = f := by
    dsimp only [T]
    rw [Function.update_eq_self]
    change σ * Y (fun t => greenProjection S (x t)) = _
    simp_rw [hx]
    rfl
  have hUd : fderiv ℝ U (x k) e = v * p4Selector f +
      b * (((3/2:ℝ)*Real.sqrt f)*f') := by
    have h := first_eq_slot (p4Symbol_smooth hχ hY i σ) k j q x hx
    change (p4Gate_first hχ hY i σ).d k j q = fderiv ℝ U (x k) e at h
    rw [← h]
    exact p4Gate_first_eq_slot hχ hY i k j σ q x hx
  have hTd : fderiv ℝ T (x k) e = f' := by
    have he := fderiv_const_mul ((hY.comp (contDiff_update 1 x k)).differentiable (by simp) (x k)) σ
    exact congrArg (fun L : Phys →L[ℝ] ℝ => L e) he
  have hpow : fderiv ℝ (fun z => (T z)^a) (x k) e = ((a : ℝ)*f^(a-1))*f' := by
    rw [fderiv_fun_pow a (hTc.differentiable (by simp) (x k))]
    simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, hT0, hTd]
  rw [hread, fderiv_fun_mul (hUc.differentiable (by simp) (x k))
    ((hTc.pow a).differentiable (by simp) (x k))]
  simp only [add_apply, smul_apply, smul_eq_mul, hpow, hUd, hU0, hT0, evenMomentSelector]
  have he := congrArg (fun Z : ℝ => b * Z * f') (evenMomentSelector_prod_slope a f)
  change _ = v * (f^a * p4Selector f) + b * ((((a:ℝ)+3/2) * (f^a * Real.sqrt f)) * f')
  linear_combination he

end ThermalCrystals.Ground
