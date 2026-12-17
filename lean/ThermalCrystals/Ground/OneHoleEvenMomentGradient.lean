import ThermalCrystals.Ground.OneHoleEvenMomentGate
import ThermalCrystals.Ground.OneHoleP4GradientBudget

/-! # Uniform summed gate loss at each even signed-receiver power -/

noncomputable section
open Set
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic SpectatorSymbol
open private greenProjection_surjective_aux from ThermalCrystals.Ground.GreenRepSmear
open private p4_cutoff_direction_sq from ThermalCrystals.Ground.OneHoleP4GradientBudget

/-- The all-particle Cartesian loss of the two signed powered gates.
The cutoff factor is the same one already paid at (p=4). For
(p=2a+4), the powers on the right are exactly (p-1,p-3). -/
theorem evenMoment_gate_grad_sq_count (a : ℕ) {S : Lattice} {N : ℕ}
    {χ : Cell → ℝ} {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (U : Set Cell) (K : ℝ) (hK : 0 ≤ K)
    (hcut : ∀ θ : Cell, χ θ ^ 2 ≤ U.indicator (fun _ => (1 : ℝ)) θ)
    (hgrad : ∀ x : Phys, (∑ j : Fin 3, (fderiv ℝ (fun z => χ (greenProjection S z)) x
        (EuclideanSpace.single j (1 : ℝ)))^2) ≤
      K * U.indicator (fun _ => (1 : ℝ)) (greenProjection S x))
    (q : SectorConfig N) :
    let m := 1 + taggedCount U q;
    let F := Y (fun k => (q k).1);
    let D := ∑ k, ∑ j : Fin 3, ((first hY).d k j q)^2;
    (∑ k : Fin N, ∑ j : Fin 3, ∑ i : Fin N,
      (((evenMomentGateFirst a hχ hY i 1).d k j q)^2 +
       ((evenMomentGateFirst a hχ hY i (-1)).d k j q)^2)) ≤
      (8*K) * m^2 * |F|^(2*a+3) + (2*((a:ℝ)+3/2)^2) * m^2 * D * |F|^(2*a+1) := by
  classical
  intro m F D
  choose x hx using fun k : Fin N => greenProjection_surjective_aux S (q k).1
  let c (k : Fin N) := χ (q k).1
  let A := ∑ k, c k^2
  let B := 1 + A
  let u (k : Fin N) (j : Fin 3) := fderiv ℝ (fun z => χ (greenProjection S z))
    (x k) (EuclideanSpace.single j (1:ℝ))
  let v (k : Fin N) (j : Fin 3) := (first hY).d k j q
  let p (k : Fin N) (j : Fin 3) (i : Fin N) :=
    (if i = k then u k j else 0) * Real.sqrt B + c i * (c k * u k j / Real.sqrt B)
  let b (i : Fin N) := c i * Real.sqrt B
  let C := 2*((a:ℝ)+3/2)^2
  let P := |F|^(2*a+3)
  let Q := |F|^(2*a+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := add_nonneg zero_le_one hA
  have hc (k) : c k ^ 2 ≤ 1 := (hcut _).trans (by
    by_cases H : (q k).1 ∈ U <;> simp [H])
  have hb : ∑ i, (b i)^2 = A*B := by
    simp only [b, mul_pow, Real.sq_sqrt hB, ← Finset.sum_mul]
    rfl
  have hrow (k j i σ) : (evenMomentGateFirst a hχ hY i σ).d k j q =
      p k j i * evenMomentSelector a (σ*F) +
        b i * ((((a:ℝ)+3/2) * ((σ*F)^a * Real.sqrt (σ*F))) * (σ*v k j)) := by
    have h := first_eq_slot hY k j q x hx
    change v k j = _ at h
    rw [h]
    exact evenMomentGate_first_eq_slot a hχ hY i k j σ q x hx
  let G (k : Fin N) (j : Fin 3) (i : Fin N) :=
    ((evenMomentGateFirst a hχ hY i 1).d k j q)^2 +
    ((evenMomentGateFirst a hχ hY i (-1)).d k j q)^2
  have hdir (k j) : (∑ i, G k j i) ≤ 8*B*(u k j)^2*P + C*A*B*(v k j)^2*Q := by
    calc
      _ ≤ ∑ i, (2*(p k j i)^2*P + C*((b i)^2*(v k j)^2)*Q) := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [G]
        rw [hrow k j i 1, hrow k j i (-1), one_mul, neg_one_mul]
        have h := evenMomentSelector_pair_grad_sq a F (p k j i) (b i) (v k j)
        convert h using 1 <;> (try dsimp only [C, P, Q]) <;> ring
      _ = (2*P) * (∑ i, (p k j i)^2) + C*A*B*(v k j)^2*Q := by
        have h₁ (i : Fin N) : 2*(p k j i)^2*P = (2*P)*(p k j i)^2 := by ring
        have h₂ (i : Fin N) : C*((b i)^2*(v k j)^2)*Q = (C*(v k j)^2*Q)*(b i)^2 := by ring
        simp_rw [Finset.sum_add_distrib, h₁, h₂, ← Finset.mul_sum, hb]
        ring
      _ ≤ _ := by
        have h := p4_cutoff_direction_sq c hc k (u k j)
        have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hP)
        change (2*P) * (∑ i, (p k j i)^2) ≤ (2*P)*(4*B*(u k j)^2) at h'
        nlinarith only [h']
  let J := ∑ k, ∑ j, (u k j)^2
  have htot : (∑ k, ∑ j, ∑ i, G k j i) ≤ 8*B*J*P + C*A*B*D*Q := by
    calc
      _ ≤ ∑ k, ∑ j, (8*B*(u k j)^2*P + C*A*B*(v k j)^2*Q) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hdir k j
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
  have hAc : A ≤ taggedCount U q := by
    rw [taggedCount_eq_sum]
    exact Finset.sum_le_sum fun i _ => hcut (q i).1
  have hBm : B ≤ m := add_le_add le_rfl hAc
  have hAm : A ≤ m := (le_add_of_nonneg_left zero_le_one).trans hBm
  have hm : 0 ≤ m := hB.trans hBm
  have hJ : J ≤ K*m := by
    have h : J ≤ K*taggedCount U q := by
      rw [taggedCount_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by simpa only [hx k] using hgrad (x k)
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK)
  have hJ0 : 0 ≤ J := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hleft := mul_le_mul_of_nonneg_right (mul_le_mul hBm hJ hJ0 hm)
    (mul_nonneg (by norm_num : 0 ≤ (8:ℝ)) hP)
  have hright := mul_le_mul_of_nonneg_right (mul_le_mul hAm hBm hB hm)
    (mul_nonneg (mul_nonneg hC hD0) hQ)
  exact htot.trans (by change _ ≤ (8*K)*m^2*P + C*m^2*D*Q; nlinarith only [hleft, hright])

end ThermalCrystals.Ground
