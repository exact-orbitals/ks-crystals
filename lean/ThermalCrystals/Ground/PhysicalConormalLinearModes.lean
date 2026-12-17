import ThermalCrystals.Ground.GenericAngularHarmonicTest
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # Degree transfer of the linear Taylor term in the physical frozen interaction -/

noncomputable section
open MeasureTheory Metric Set MvPolynomial
namespace ThermalCrystals.Ground.ColumnEngine
open private polyLap_X polyLap_pderiv from ThermalCrystals.Ground.GenericAngularHarmonicTest

private theorem lap_coord_sq (i : Fin 3) (q : Poly3) :
    polyLap (X i^2*q)=X i^2*polyLap q+4*(X i*pderiv i q)+2*q := by
  rw [pow_two,mul_assoc,polyLap_X,polyLap_X,Derivation.leibniz]
  simp only [pderiv_X_self,smul_eq_mul,one_mul,mul_one]
  ring

private theorem lap_radius_sq {d : ℕ} {q : Poly3} (hm : q∈harmSpace d) :
    polyLap (normSqPoly*q)=(4*d+6) • q := by
  obtain ⟨hd,hz⟩ := mem_harmSpace.mp hm
  have e := hd.sum_X_mul_pderiv
  rw [normSqPoly,Finset.sum_mul,map_sum]
  simp only [lap_coord_sq,hz,mul_zero,zero_add]
  rw [Fin.sum_univ_three] at e ⊢
  simp only [nsmul_eq_mul] at e ⊢
  push_cast
  linear_combination 4*e

/-- Multiplication of a degree d+1 harmonic by one physical coordinate gives
just the d and d+2 spherical degrees. The lower term is the exact gradient
coefficient and is multiplied by the squared radius in the solid polynomial. -/
theorem coordinate_harmonic_split {d : ℕ} {p : Poly3} (hp : p∈harmSpace (d+1)) (i : Fin 3) :
    ∃ lo∈harmSpace d, ∃ hi∈harmSpace (d+2), X i*p=hi+normSqPoly*lo := by
  obtain ⟨hd,hz⟩ := mem_harmSpace.mp hp
  let c : ℝ := (2*(d:ℝ)+3)⁻¹
  let lo := c • pderiv i p
  have derivH : pderiv i p∈harmSpace d := mem_harmSpace.mpr ⟨by simpa using hd.pderiv (i:=i),by rw [polyLap_pderiv,hz,map_zero]⟩
  have low : lo∈harmSpace d := (harmSpace d).smul_mem c derivH
  let hi := X i*p-normSqPoly*lo
  have mulc : ((4*d+6 : ℕ):ℝ)*c=2 := by
    dsimp [c]
    push_cast
    field_simp
    <;> ring
  refine ⟨lo,low,hi,mem_harmSpace.mpr ⟨?_,?_⟩,by dsimp only [hi]; ring⟩
  · apply IsHomogeneous.sub
    · convert (isHomogeneous_X (R:=ℝ) i).mul hd using 1 <;> omega
    · convert isHomogeneous_normSqPoly.mul (mem_harmSpace.mp low).1 using 1 <;> omega
  · change polyLap (X i*p-normSqPoly*lo)=0
    rw [map_sub,polyLap_X,hz,mul_zero,zero_add,lap_radius_sq low,
      ←Nat.cast_smul_eq_nsmul ℝ (4*d+6) lo]
    change 2*pderiv i p-((4*d+6 : ℕ):ℝ) • (c • pderiv i p)=0
    rw [smul_smul,mulc,two_smul,two_mul,sub_self]

/-- The constant angular mode has only the degree-one contribution. -/
theorem coordinate_harmonic_zero {p : Poly3} (hp : p∈harmSpace 0) (i : Fin 3) : X i*p∈harmSpace 1 := by
  obtain ⟨hd,hz⟩ := mem_harmSpace.mp hp
  refine mem_harmSpace.mpr ⟨by simpa using (isHomogeneous_X (R:=ℝ) i).mul hd,?_⟩
  rw [polyLap_X,hz,pderiv_eq_zero_of_isHomogeneous_zero hd,mul_zero,mul_zero,add_zero]

private theorem coord_eval (i : Fin 3) (p : Poly3) (w : sphere (0:Phys) 1) :
    peval (X i*p) w=(w:Phys) i * peval p w := by simp [peval]

/-- A single Cartesian coordinate of the sphere transfers a positive-degree
physical harmonic only to its two adjacent degrees, with fixed real coefficients. -/
theorem coordinate_mode_expansion (d : ℕ) (Y : Fin (2*(d+1)+1)) (i : Fin 3) :
    ∃ lo : Fin (2*d+1) → ℝ, ∃ hi : Fin (2*(d+2)+1) → ℝ, ∀ᵐ w : sphere (0:Phys) 1 ∂sphMeasure,
      (w:Phys) i * Yk ⟨d+1,Y⟩ w=(∑ j, lo j*Yk ⟨d,j⟩ w)+(∑ j, hi j*Yk ⟨d+2,j⟩ w) := by
  let p := sphHarmPoly (d+1) Y
  obtain ⟨a,ma,b,mb,sum⟩ := coordinate_harmonic_split (sphHarmPoly_mem (d+1) Y) i
  obtain ⟨lo,hl⟩ := harmonic_test_expansion ma
  obtain ⟨hi,hh⟩ := harmonic_test_expansion mb
  refine ⟨lo,hi,?_⟩
  filter_upwards [hl,hh] with w lw hw
  rw [←lw,←hw]
  change (w:Phys) i * peval p w=_
  rw [←coord_eval,sum]
  have on : peval normSqPoly w=1 := (sphRestrict_apply ..).symm.trans (DFunLike.congr_fun sphRestrict_normSqPoly w)
  calc peval (b+normSqPoly*a) w=peval b w+peval normSqPoly w*peval a w := by simp [peval]
    _ = _ := by rw [on,one_mul,add_comm]

/-- At the constant mode the only target of a Cartesian linear coefficient
is the physical dipole space. -/
theorem coordinate_mode_expansion_zero (Y : Fin (2*0+1)) (i : Fin 3) :
    ∃ c : Fin (2*1+1) → ℝ, ∀ᵐ w : sphere (0:Phys) 1 ∂sphMeasure,
      (w:Phys) i * Yk ⟨0,Y⟩ w=∑ j, c j*Yk ⟨1,j⟩ w := by
  obtain ⟨c,eq⟩ := harmonic_test_expansion (coordinate_harmonic_zero (sphHarmPoly_mem 0 Y) i)
  exact ⟨c,eq.mono fun w h => (coord_eval i _ w).symm.trans h⟩

end ThermalCrystals.Ground.ColumnEngine
