import ThermalCrystals.Ground.RadialPrimitiveProjection
import ThermalCrystals.Ground.RadialPrimitiveCusp

/-! # Mean and dipole cusp asymptotics of the native physical angular coefficients -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem in_sphere_chart {R t : ℝ} (ht : t ∈ Ioo 0 R) (w : sphere (0:Phys) 1) :
    t • (w:Phys) ∈ ball 0 R := by
  simpa only [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.1.le,norm_eq_of_mem_sphere w,mul_one] using ht.2

omit [CompleteSpace H] in
/-- The mean cusp for the raw normalized degree-zero coefficient of the physical column.
The source and gauged-amplitude bounds are imposed on the original ball. -/
theorem physical_mean_cusp {ζ R Q B : ℝ} (hR : 0 < R) (hζ : 0 ≤ ζ) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (ψ q : Phys → H) {dp ddp : ℝ → H}
    (ode : ProjectedCoulombODE 0 ζ R (angCoeff ⟨0,0⟩ ψ) dp ddp (angCoeff ⟨0,0⟩ q))
    (reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ*‖x‖) • ψ x) (ball 0 R))
    (src : ∀ x ∈ ball 0 R, ‖q x‖ ≤ Q)
    (amp : ∀ x ∈ ball 0 R, ‖Real.exp (ζ*‖x‖) • ψ x‖ ≤ B) {t : ℝ} (ht : t ∈ Ioo 0 R) :
    let k : SphIdx := ⟨0,0⟩
    let A := sphericalCoefficientBound k
    ‖angCoeff k ψ t - (1-ζ*t) • angCoeff k ψ 0‖ ≤
      ((2*(A*Q)+ζ^2*(A*B))*Real.exp ((2*ζ)*R) + ζ^2*‖angCoeff k ψ 0‖)*t^2 := by
  let k : SphIdx := ⟨0,0⟩
  let A := sphericalCoefficientBound k
  let p := angCoeff k ψ
  let U := fun x => Real.exp (ζ*‖x‖) • ψ x
  have ends := physical_mean_endpoints hR ψ reg ode.first
  have bound (s : ℝ) (hs : s ∈ Ioo 0 R) : ‖meanGaugedProfile ζ p s‖ ≤ A*B := by
    have id : meanGaugedProfile ζ p s = angCoeff k U s := by
      rw [meanGaugedProfile,show p s = Real.exp (-ζ*s) • angCoeff k U s from raw_angCoeff_of_gauged hs.1.le ζ k ψ,
        smul_smul,← Real.exp_add,show ζ*s+-ζ*s=0 by ring,Real.exp_zero,one_smul]
    exact id ▸ angCoeff_norm_le_of_sphere_bound k U s B (fun w => amp _ (in_sphere_chart hs w))
  have calcODE (s : ℝ) (hs : s ∈ Ioo 0 R) := ode.mean_flux hs
  have raw := radialPrimitive_mean_cusp hζ (mul_nonneg (sphericalCoefficientBound_nonneg k) hQ)
    (mul_nonneg (sphericalCoefficientBound_nonneg k) hB) ends.1 ends.2
    (fun s hs => meanGaugedProfile_hasDerivAt ζ (ode.first s hs))
    (fun s _ => by simpa only [neg_mul] using meanCoulombFlux_eq_weight ζ p dp s)
    (fun s hs => by simpa only [neg_mul,neg_smul] using calcODE s hs)
    (fun s hs => angCoeff_norm_le_of_sphere_bound k q s Q (fun w => src _ (in_sphere_chart hs w)))
    bound ht
  simpa only [meanGaugedProfile,smul_smul,← Real.exp_add,show -ζ*t+ζ*t=0 by ring,Real.exp_zero,one_smul] using raw

/-- The actual normalized dipole coefficient has a linear leading term with correction
−ζt/2. Both its β and its source modulus come from the original physical angular data. -/
theorem physical_dipole_cusp {ζ R K L : ℝ} (hR : 0 < R) (hsmall : R ≤ 1)
    (hζ : 0 ≤ ζ) (hK : 0 ≤ K) (hL : 0 ≤ L) (i : Fin 3) (ψ q : Phys → H) {dp ddp : ℝ → H}
    (ode : ProjectedCoulombODE 1 ζ R (angCoeff ⟨1,i⟩ ψ) dp ddp (angCoeff ⟨1,i⟩ q))
    (reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ*‖x‖) • ψ x) (ball 0 R))
    (source : ContinuousOn q (ball 0 R))
    (modulus : ∀ x ∈ ball 0 R, ‖q x-q 0‖ ≤ K*Real.sqrt ‖x‖)
    (lip : ∀ x ∈ ball 0 R, ‖Real.exp (ζ*‖x‖) • ψ x-ψ 0‖ ≤ L*‖x‖)
    {t : ℝ} (ht : t ∈ Ioo 0 R) :
    let k : SphIdx := ⟨1,i⟩
    let A := sphericalCoefficientBound k
    let β := deriv (angCoeff k (fun x => Real.exp (ζ*‖x‖) • ψ x)) 0
    ‖angCoeff k ψ t - (t*(1-(ζ/2)*t)) • β‖ ≤
      ((2*(A*K)+(ζ^2/4)*(A*L))*Real.exp (ζ*R)+(ζ/2)^2*‖β‖)*t^(5/2:ℝ) := by
  let k : SphIdx := ⟨1,i⟩
  let A := sphericalCoefficientBound k
  let p := angCoeff k ψ
  let U := fun x => Real.exp (ζ*‖x‖) • ψ x
  have lipU (x) (hx : x ∈ ball 0 R) : ‖U x-U 0‖ ≤ L*‖x‖ := by simpa [U] using lip x hx
  have cap (s) (hs : s ∈ Ioo 0 R) : ‖dipoleGaugedProfile ζ p s‖ ≤ A*L := by
    exact dipoleGaugedProfile_bound (W := angCoeff k U) hζ (fun t h => raw_angCoeff_of_gauged h.1.le ζ k ψ)
      (fun t ht => by simpa only [mul_assoc] using angCoeff_dipole_modulus i U (fun t => L*t) reg.continuousOn lipU t ht) hs
  have src (s) (hs : s ∈ Ioo 0 R) : ‖angCoeff k q s‖ ≤ (A*K)*s^(1/2:ℝ) := by
    simpa only [Real.sqrt_eq_rpow,mul_assoc] using angCoeff_dipole_modulus i q (fun t => K*Real.sqrt t) source modulus s hs
  have ends := physical_dipole_endpoints hR i ψ reg ode.first
  have raw := radialPrimitive_dipole_cusp hsmall hζ (mul_nonneg (sphericalCoefficientBound_nonneg k) hK)
    (mul_nonneg (sphericalCoefficientBound_nonneg k) hL) ends.1 ends.2
    (fun s hs => dipoleGaugedProfile_hasDerivAt ζ hs.1 (ode.first s hs))
    (fun s hs => dipoleCoulombFlux_eq_weight ζ p dp hs.1)
    (fun s hs => by simpa only [show -(ζ/2)*s = -ζ*s/2 by ring,neg_mul,neg_smul] using ode.dipole_flux hs)
    src cap ht
  have cancel : (t*Real.exp (-(ζ/2)*t))*(Real.exp (ζ*t/2)/t) = 1 := by
    rw [mul_div_assoc',mul_assoc,← Real.exp_add,show -(ζ/2)*t+ζ*t/2=0 by ring,Real.exp_zero,mul_one,div_self ht.1.ne']
  simpa only [dipoleGaugedProfile,smul_smul,cancel,one_smul] using raw

end ThermalCrystals.Ground
