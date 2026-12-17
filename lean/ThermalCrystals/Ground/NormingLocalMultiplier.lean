import ThermalCrystals.Ground.NormingPhysicalPackage
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Localized signed spectator multipliers for the physical norming test -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private shift from ThermalCrystals.WardAbsorptionPilot
variable {S : Lattice} {n : ℕ}

def normingProductFirst {g h : Rep n} (G : FirstDerivatives S g) (D : FirstDerivatives S h) :
    FirstDerivatives S (g*h) where
  d i j := G.d i j*h+g*D.d i j
  first i j q t := (G.first i j q t).mul (D.first i j q t)

private def scaleFirst {g : Rep n} (G : FirstDerivatives S g) (r : ℝ) :
    FirstDerivatives S (r • g) where
  d i j := r • G.d i j
  first i j q t := (G.first i j q t).const_mul r

private theorem grad_zero_at_min {g : Rep n} (D : FirstDerivatives S g) (nonneg : ∀ q, 0≤g q)
    {q : SectorConfig n} (hz : g q=0) (i : Fin n) (j : Fin 3) : D.d i j q=0 := by
  have shift0 : shift S i j 0 q=q := by
    exact sectorDisplace_axis_zero S i j q
  have hmin : IsLocalMin (fun t : ℝ => g (shift S i j t q)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change g (shift S i j 0 q)≤_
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

/-- The physical multiplier estimate at its original scale. L is the squared
full spectator gradient bound and A is the uniform absolute value bound. -/
theorem GroundCell.norming_form_multiplier_bound {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C) {g : Rep n}
    (G : FirstDerivatives (Λ.supercell l hl) g) {A L : ℝ} (hA : 0<A)
    (values : ∀ q, |g q|≤A) (sym : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (bound : ∀ q, ∑ i, ∑ j, (G.d i j q)^2≤L) (u : Q.Carrier) :
    ∃ v : Q.Carrier, Q.evaluation v=twoHoleColumnMult (Λ.supercell l hl) g (Q.evaluation u) ∧
      ‖v‖^2≤4*A^2*‖u‖^2+L*‖Q.evaluation u‖^2 := by
  let k := A⁻¹ • g
  let D := scaleFirst G A⁻¹
  have rk (q : SectorConfig n) : |k q|≤1 := by
    change |A⁻¹*g q|≤_
    rw [abs_mul,abs_of_pos (inv_pos.mpr hA),←div_eq_inv_mul]
    exact (div_le_one hA).mpr (values q)
  have sym' (π : Equiv.Perm (Fin n)) (q) : k (q ∘ π)=k q := by
    change A⁻¹*g (q ∘ π)=A⁻¹*g q
    rw [sym]
  have budget (q) : (∑ i, ∑ j, (D.d i j q)^2)≤(A⁻¹)^2*L := by
    change (∑ i, ∑ j, (A⁻¹*G.d i j q)^2)≤_
    simp only [mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (bound q) (sq_nonneg A⁻¹)
  obtain ⟨v,hv,energy⟩ := Γ.normingExteriorForm_multiplier Q D rk sym' budget u
  refine ⟨(A:ℂ)•v,?_,?_⟩
  · rw [map_smul,hv]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (A:ℂ) (twoHoleColumnMult _ k (Q.evaluation u)),
      twoHoleColumnMult_ae k (Q.evaluation u),twoHoleColumnMult_ae g (Q.evaluation u)] with p e d a
    rw [e,a]
    change (A:ℂ)*(twoHoleColumnMult _ k (Q.evaluation u) p)=_
    rw [d]
    change (A:ℂ)*(((A⁻¹*g p.2.2.2:ℝ):ℂ)*Q.evaluation u p)=_
    push_cast
    field_simp [hA.ne']
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hA.le,mul_pow]
    convert mul_le_mul_of_nonneg_left energy (sq_nonneg A) using 1
    field_simp [hA.ne']

end ThermalCrystals.Ground
