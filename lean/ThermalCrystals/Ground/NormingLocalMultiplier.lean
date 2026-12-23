module

public import ThermalCrystals.Ground.NormingLowerPairing
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Localized signed spectator multipliers for the norming test -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier
variable {S : Lattice} {n : ℕ}

/-- The product rule for the first derivative rows of two spectator multipliers. -/
def normingProductFirst {g h : Rep n} (G : FirstDerivatives S g) (D : FirstDerivatives S h) :
    FirstDerivatives S (g*h) where
  d i j := G.d i j*h+g*D.d i j
  first i j q t := (G.first i j q t).mul (D.first i j q t)

/-- The derivative rows of a spectator multiplier multiplied by a scalar. -/
def scaleFirst {g : Rep n} (G : FirstDerivatives S g) (r : ℝ) :
    FirstDerivatives S (r • g) where
  d i j := r • G.d i j
  first i j q t := (G.first i j q t).const_mul r

private theorem grad_zero_at_min {g : Rep n} (D : FirstDerivatives S g) (nonneg : ∀ q, 0≤g q)
    {q : SectorConfig n} (hz : g q=0) (i : Fin n) (j : Fin 3) : D.d i j q=0 := by
  have shift0 : WeightedDerivatives.displaceElectron S i j 0 q=q := by
    exact sectorDisplace_axis_zero S i j q
  have hmin : IsLocalMin (fun t : ℝ => g (WeightedDerivatives.displaceElectron S i j t q)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change g (WeightedDerivatives.displaceElectron S i j 0 q)≤_
    rw [shift0,hz]
    exact nonneg _
  have h := (D.first i j q 0).deriv.symm.trans hmin.deriv_eq_zero
  simpa only [shift0] using h

/-- Only values and gradients on the active part of the nonnegative cutoff enter.
At a zero of the cutoff the complete physical derivative of the product vanishes. -/
theorem normingProductFirst_bound {g h : Rep n} (G : FirstDerivatives S g) (D : FirstDerivatives S h)
    (rg : ∀ q, 0≤g q ∧ g q≤1) {A L B : ℝ} (hL : 0≤L) (hB : 0≤B)
    (gc : ∀ q, ∑ i, ∑ j, (G.d i j q)^2≤B)
    (active : ∀ q, g q≠0 → |h q|≤A ∧ (∑ i, ∑ j, (D.d i j q)^2)≤L) (q : SectorConfig n) :
    (∑ i, ∑ j, ((normingProductFirst G D).d i j q)^2)≤2*(A^2*B+L) := by
  by_cases z : g q=0
  · have dz := grad_zero_at_min G (fun q => (rg q).1) z
    simp only [normingProductFirst,ContinuousMap.add_apply,ContinuousMap.mul_apply,dz,z,zero_mul,
      add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero]
    positivity
  obtain ⟨hval,hgrad⟩ := active q z
  have hs := sq_le_sq' (abs_le.mp hval).1 (abs_le.mp hval).2
  have gs : (g q)^2≤1 := by nlinarith only [sq_le_sq' (show -1≤g q by linarith [(rg q).1]) (rg q).2]
  have each (i : Fin n) (j : Fin 3) :
      ((normingProductFirst G D).d i j q)^2≤2*(A^2*(G.d i j q)^2+(D.d i j q)^2) := by
    change (G.d i j q*h q+g q*D.d i j q)^2≤_
    nlinarith only [sq_nonneg (G.d i j q*h q-g q*D.d i j q),
      mul_le_mul_of_nonneg_left hs (sq_nonneg (G.d i j q)),mul_le_mul_of_nonneg_right gs (sq_nonneg (D.d i j q))]
  calc _ ≤ ∑ i, ∑ j, 2*(A^2*(G.d i j q)^2+(D.d i j q)^2) :=
             Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j
       _ = 2*(A^2*(∑ i, ∑ j, (G.d i j q)^2)+∑ i, ∑ j, (D.d i j q)^2) := by
             simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
       _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
             (mul_le_mul_of_nonneg_left (gc q) (sq_nonneg A)) hgrad) (by norm_num)

end ThermalCrystals.Ground
