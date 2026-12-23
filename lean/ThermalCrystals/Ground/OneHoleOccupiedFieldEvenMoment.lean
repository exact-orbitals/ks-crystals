module

public import ThermalCrystals.Ground.MultiplierPeriodicSymbol
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The full-configuration multiplier for the fourth field moment uses the signed positive-part
power x₊^(3/2) and its first derivatives in every particle coordinate. -/

@[expose] public noncomputable section
open Filter
open scoped Topology ContDiff

namespace ThermalCrystals.Ground.OneHoleOccupiedField

open Interacting SmoothMultiplier SpectatorSymbol

/-- The precise positive-part selector at `p=4`. -/
def evenSelector (x : ℝ) : ℝ := x * Real.sqrt x

/-- The derivative extends continuously across the cutoff at zero. -/
theorem evenSelector_hasDerivAt (x : ℝ) :
    HasDerivAt evenSelector ((3/2:ℝ) * Real.sqrt x) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sqrt_eq_zero_of_nonpos h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    simp [evenSelector, Real.sqrt_eq_zero_of_nonpos hy.le]
  · rw [Real.sqrt_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hs : Tendsto Real.sqrt (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.sqrt_zero] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ (0 : ℝ) := ht
    simp only [zero_add, evenSelector, zero_mul, sub_zero, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ ht', one_mul]
  · have hh := (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt h.ne')
    have hn : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 h).ne'
    have eq : 1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x)) =
        (3/2:ℝ) * Real.sqrt x := by
      field_simp
      nlinarith only [Real.sq_sqrt h.le]
    rw [← eq]
    exact hh

theorem evenSelector_contDiff : ContDiff ℝ 1 evenSelector := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (evenSelector_hasDerivAt x).differentiableAt, ?_⟩
  have h : deriv evenSelector = fun x => (3/2:ℝ) * Real.sqrt x :=
    funext fun x => (evenSelector_hasDerivAt x).deriv
  rw [h]
  exact continuous_const.mul Real.continuous_sqrt

theorem evenSelector_sq (x : ℝ) : evenSelector x ^ 2 = max x 0 ^ 3 := by
  rcases le_total 0 x with hx | hx
  · rw [evenSelector, mul_pow, Real.sq_sqrt hx, max_eq_left hx]
    ring
  · simp [evenSelector, max_eq_right hx, Real.sqrt_eq_zero_of_nonpos hx]

/-- The cutoff of a chosen electron times the square root of one plus *all* cutoff
squares, times the signed selector of the full one-component field. -/
def evenFieldSymbol {n : ℕ} (χ : Cell → ℝ) (Y : (Fin n → Cell) → ℝ)
    (i : Fin n) (σ : ℝ) (q : Fin n → Cell) : ℝ :=
  χ (q i) * Real.sqrt (1 + ∑ j, χ (q j) ^ 2) * evenSelector (σ * Y q)

theorem evenFieldSymbol_smooth {S : Lattice} {n : ℕ} {χ : Cell → ℝ} {Y : (Fin n → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (i : Fin n) (σ : ℝ) :
    ContDiff ℝ 1 (lift S (evenFieldSymbol χ Y i σ)) := by
  have hslot (j : Fin n) : ContDiff ℝ 1 (fun x : Fin n → Phys => χ (greenProjection S (x j))) :=
    hχ.comp (contDiff_apply ℝ _ j)
  have hs : ContDiff ℝ 1 (fun x : Fin n → Phys => 1 + ∑ j, χ (greenProjection S (x j)) ^ 2) :=
    contDiff_const.add (ContDiff.sum fun j _ => (hslot j).pow 2)
  have hs' := hs.sqrt fun x => ne_of_gt (by positivity)
  exact ((hslot i).mul hs').mul (evenSelector_contDiff.comp (contDiff_const.mul hY))

/-- Continuous first derivatives of the full-configuration multiplier. -/
def evenFieldSymbolFirst {S : Lattice} {n : ℕ} {χ : Cell → ℝ} {Y : (Fin n → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (i : Fin n) (σ : ℝ) : Rep n :=
  rep S _ (evenFieldSymbol_smooth hχ hY i σ)

/-- The first physical coordinate derivatives of the fourth-moment multiplier. -/
def evenFieldSymbolFirst_first {S : Lattice} {n : ℕ} {χ : Cell → ℝ} {Y : (Fin n → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (i : Fin n) (σ : ℝ) :
    FirstDerivatives S (evenFieldSymbolFirst hχ hY i σ) :=
  first (evenFieldSymbol_smooth hχ hY i σ)

/-- A permutation of the electrons takes the chosen cutoff to the corresponding electron.
In particular, a permutation fixing the chosen electron leaves its cutoff
unchanged whenever the full field is permutation invariant. -/
theorem evenFieldSymbol_perm {n : ℕ} (χ : Cell → ℝ) (Y : (Fin n → Cell) → ℝ)
    (π : Equiv.Perm (Fin n)) (q : Fin n → Cell) (hY : Y (q ∘ π) = Y q)
    (i : Fin n) (σ : ℝ) : evenFieldSymbol χ Y i σ (q ∘ π) = evenFieldSymbol χ Y (π i) σ q := by
  simp only [evenFieldSymbol, Function.comp_apply, hY]
  rw [Equiv.sum_comp π (fun j => χ (q j) ^ 2)]

set_option maxHeartbeats 650000 in
/-- The Cartesian derivative of the occupied multiplier differentiates the occupation prefactor at
every particle coordinate. -/
theorem evenFieldSymbolFirst_first_eq_index {S : Lattice} {n : ℕ} {χ : Cell → ℝ} {Y : (Fin n → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (i k : Fin n) (j : Fin 3) (σ : ℝ)
    (q : SectorConfig n) (x : Fin n → Phys) (hx : ∀ k, greenProjection S (x k) = (q k).1) :
    let e := EuclideanSpace.single j (1 : ℝ)
    let c := fun k => χ (q k).1
    let A := ∑ k, c k ^ 2
    let F := Y (fun k => (q k).1)
    let c' := fderiv ℝ (fun z => χ (greenProjection S z)) (x k) e
    let F' := fderiv ℝ (fun z => lift S Y (Function.update x k z)) (x k) e
    (evenFieldSymbolFirst_first hχ hY i σ).d k j q =
      ((if i = k then c' else 0) * Real.sqrt (1 + A) +
        c i * (c k * c' / Real.sqrt (1 + A))) * evenSelector (σ * F) +
        c i * Real.sqrt (1 + A) * (((3/2:ℝ) * Real.sqrt (σ * F)) * (σ * F')) := by
  classical
  intro e c A F c' F'
  let v (t : ℝ) := x k + t • e
  let u (t : ℝ) := Function.update x k (v t)
  have v0 : v 0 = x k := by simp [v]
  have u0 : u 0 = x := by simp [u, v0]
  have vd : HasDerivAt v e 0 := by
    simpa only [v, zero_smul, one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add (x k)
  let C (r : Fin n) (t : ℝ) := χ (greenProjection S (u t r))
  have C0 (r) : C r 0 = c r := by simp [C, u0, hx, c]
  have Cd (r) : HasDerivAt (C r) (if r = k then c' else 0) 0 := by
    by_cases h : r = k
    · subst r
      rw [ite_eq_left rfl]
      simpa only [C, u, Function.update_self, c', v0, Function.comp_def] using
        ((hχ.differentiable (by simp) (v 0)).hasFDerivAt.comp_hasDerivAt 0 vd)
    · rw [ite_eq_right h]
      simpa only [C, u, Function.update_of_ne h] using
        hasDerivAt_const (0:ℝ) (χ (greenProjection S (x r)))
  have hsum : HasDerivAt (fun t => 1 + ∑ r, C r t ^ 2) (2 * c k * c') 0 := by
    have all := (HasDerivAt.fun_sum (u := Finset.univ)
      (fun r _ => (Cd r).pow 2)).const_add 1
    convert all using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one, C0, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum0 : 1 + ∑ r, C r 0 ^ 2 = 1 + A := by simp only [C0, A]
  have Apos : 0 < 1 + A := by dsimp only [A]; positivity
  have hroot : HasDerivAt (fun t => Real.sqrt (1 + ∑ r, C r t ^ 2))
      (c k * c' / Real.sqrt (1 + A)) 0 := by
    have h := hsum.sqrt (by rw [hsum0]; exact Apos.ne')
    rw [hsum0] at h
    convert h using 1
    ring
  let g (t : ℝ) := lift S Y (u t)
  have g0 : g 0 = F := by
    change lift S Y (u 0) = _
    rw [u0]
    change Y (fun k => greenProjection S (x k)) = Y (fun k => (q k).1)
    simp_rw [hx]
  have gd : HasDerivAt g F' 0 := by
    have h := (hY.comp (contDiff_update 1 x k)).differentiable (by simp) (v 0)
    simpa only [g, u, v0, F', Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt 0 vd
  have hsel : HasDerivAt (fun t => evenSelector (σ * g t))
      (((3/2:ℝ) * Real.sqrt (σ * F)) * (σ * F')) 0 := by
    simpa only [g0, Function.comp_def] using (evenSelector_hasDerivAt (σ * g 0)).comp 0 (gd.const_mul σ)
  have shape := ((Cd i).mul hroot).mul hsel
  simp only [Pi.mul_apply, C0, g0] at shape
  have hreg := evenFieldSymbol_smooth hχ hY i σ
  have read := first_eq_index hreg k j q x hx
  have hjet := (hreg.comp (contDiff_update 1 x k)).differentiable (by simp) (v 0)
  have H := hjet.hasFDerivAt.comp_hasDerivAt 0 vd
  change HasDerivAt (fun t => lift S (evenFieldSymbol χ Y i σ) (u t)) _ 0 at H
  rw [v0] at H
  change (first hreg).d k j q = _
  rw [read]
  exact H.unique shape

end ThermalCrystals.Ground.OneHoleOccupiedField
