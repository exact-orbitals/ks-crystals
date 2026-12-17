import ThermalCrystals.Ground.RadialPrimitiveProjectionCusp
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Physical spherical mean and linear dipole reconstruction at a Coulomb centre -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem harmonic_zero_const (x : Phys) :
    Yk ⟨0,0⟩ x = Yk ⟨0,0⟩ 0 := by simpa using (sphHarm_smul 0 0 0 x).symm

/-- The normalized degree-zero angular projector fixes the original value at zero. -/
theorem meanCoefficient_at_origin (ψ : Phys → H) :
    Yk ⟨0,0⟩ 0 • angCoeff ⟨0,0⟩ ψ 0 = ψ 0 := by
  have o : (∫ w : sphere (0:Phys) 1, Yk ⟨0,0⟩ w * Yk ⟨0,0⟩ w ∂sphMeasure) = 1 := by
    simpa using integral_Yk_mul ⟨0,0⟩ ⟨0,0⟩
  unfold angCoeff
  rw [← integral_smul]
  calc
    _ = ∫ w : sphere (0:Phys) 1, (Yk ⟨0,0⟩ w * Yk ⟨0,0⟩ w) • ψ 0 ∂sphMeasure := by
      apply integral_congr_ae
      apply ae_of_all
      intro w
      change Yk ⟨0,0⟩ 0 • (Yk ⟨0,0⟩ w • ψ (0 • (w:Phys))) = (Yk ⟨0,0⟩ w * Yk ⟨0,0⟩ w) • ψ 0
      rw [zero_smul,smul_smul,harmonic_zero_const (w:Phys)]
    _ = _ := by rw [integral_smul_const,o,one_smul]

/-- The degree-one solid normalized harmonic is a genuine linear function. -/
theorem Yk_dipole_fderiv (i : Fin 3) (x : Phys) :
    fderiv ℝ (Yk ⟨1,i⟩) 0 x = Yk ⟨1,i⟩ x := by
  have sm : ContDiff ℝ ∞ (Yk ⟨1,i⟩) := contDiff_peval _
  have line := ((sm.differentiable (by simp) 0).hasFDerivAt).hasLineDerivAt x
  have eq : HasDerivAt (fun s : ℝ => s * Yk ⟨1,i⟩ x) (fderiv ℝ (Yk ⟨1,i⟩) 0 x) 0 := by
    simpa only [HasLineDerivAt,zero_add,Yk,sphHarm_smul,pow_one] using line
  exact eq.unique (by simpa using (hasDerivAt_id (0:ℝ)).mul_const (Yk ⟨1,i⟩ x))

/-- Linear coefficient β·y built from the three normalized radial dipole slopes. -/
def reconstructedDipole (β : Fin 3 → H) : Phys →L[ℝ] H :=
  ∑ i : Fin 3, (fderiv ℝ (Yk ⟨1,i⟩) 0).smulRight (β i)

omit [CompleteSpace H] in
theorem reconstructedDipole_apply (β : Fin 3 → H) (y : Phys) :
    reconstructedDipole β y = ∑ i : Fin 3, Yk ⟨1,i⟩ y • β i := by
  simp [reconstructedDipole,Yk_dipole_fderiv]

/-- The actual normalized spherical mean has the original centre value as its
leading coefficient. The bound is uniform in the direction of y. -/
theorem physical_partialWave_mean_cusp {ζ R Q B : ℝ} (hR : 0 < R) (hζ : 0 ≤ ζ) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (ψ q : Phys → H) {dp ddp : ℝ → H}
    (ode : ProjectedCoulombODE 0 ζ R (angCoeff ⟨0,0⟩ ψ) dp ddp (angCoeff ⟨0,0⟩ q))
    (reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ*‖x‖) • ψ x) (ball 0 R))
    (src : ∀ x ∈ ball 0 R, ‖q x‖ ≤ Q) (amp : ∀ x ∈ ball 0 R, ‖Real.exp (ζ*‖x‖) • ψ x‖ ≤ B)
    {y : Phys} (inside : y ∈ ball 0 R) :
    let k : SphIdx := ⟨0,0⟩
    let A := sphericalCoefficientBound k
    ‖partialWave 0 ψ y - (1-ζ*‖y‖) • ψ 0‖ ≤
      (|Yk k 0| * ((2*(A*Q)+ζ^2*(A*B))*Real.exp ((2*ζ)*R) + ζ^2*‖angCoeff k ψ 0‖))*‖y‖^2 := by
  let k : SphIdx := ⟨0,0⟩
  have eqv : partialWave 0 ψ y = Yk k 0 • angCoeff k ψ ‖y‖ := by
    change (∑ i : Fin 1, Yk ⟨0,i⟩ (‖y‖⁻¹ • y) • angCoeff ⟨0,i⟩ ψ ‖y‖) = _
    rw [Fin.sum_univ_one,harmonic_zero_const]
  have e : partialWave 0 ψ y - (1-ζ*‖y‖) • ψ 0 =
      Yk k 0 • (angCoeff k ψ ‖y‖ - (1-ζ*‖y‖) • angCoeff k ψ 0) := by
    rw [eqv,smul_sub,smul_comm (Yk k 0),show Yk k 0 • angCoeff k ψ 0 = ψ 0 from meanCoefficient_at_origin ψ]
  by_cases h0 : y = 0
  · subst y
    have origin : partialWave 0 ψ 0 = ψ 0 := eqv.trans (by simpa [k] using meanCoefficient_at_origin ψ)
    simp [origin]
  have hy : ‖y‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr h0,mem_ball_zero_iff.mp inside⟩
  have raw := physical_mean_cusp hR hζ hQ hB ψ q ode reg src amp hy
  rw [e,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left raw (abs_nonneg _)).trans_eq (mul_assoc ..).symm

/-- The Cartesian linear dipole β·y and its −ζ‖y‖/2 correction are reconstructed
using the actual three modes with their physical sphere normalization. -/
theorem physical_partialWave_dipole_cusp {ζ R K L : ℝ} (hR : 0 < R) (hsmall : R ≤ 1)
    (hζ : 0 ≤ ζ) (hK : 0 ≤ K) (hL : 0 ≤ L) (ψ q : Phys → H) {dp ddp : Fin 3 → ℝ → H}
    (ode : ∀ i, ProjectedCoulombODE 1 ζ R (angCoeff ⟨1,i⟩ ψ) (dp i) (ddp i) (angCoeff ⟨1,i⟩ q))
    (reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ*‖x‖) • ψ x) (ball 0 R))
    (source : ContinuousOn q (ball 0 R)) (modulus : ∀ x ∈ ball 0 R, ‖q x-q 0‖ ≤ K*Real.sqrt ‖x‖)
    (lip : ∀ x ∈ ball 0 R, ‖Real.exp (ζ*‖x‖) • ψ x-ψ 0‖ ≤ L*‖x‖) {y : Phys} (inside : y ∈ ball 0 R) :
    let β (i : Fin 3) := deriv (angCoeff ⟨1,i⟩ (fun x => Real.exp (ζ*‖x‖) • ψ x)) 0
    let A (i : Fin 3) := sphericalCoefficientBound ⟨1,i⟩
    let C (i : Fin 3) := (2*(A i*K)+(ζ^2/4)*(A i*L))*Real.exp (ζ*R)+(ζ/2)^2*‖β i‖
    ‖partialWave 1 ψ y - (1-(ζ/2)*‖y‖) • reconstructedDipole β y‖ ≤
      (∑ i : Fin 3, |Classical.choose (exists_bound_Yk ⟨1,i⟩)| * C i)*‖y‖^(5/2:ℝ) := by
  intro β A C
  by_cases h0 : y = 0
  · subst y
    have proj : partialWave 1 ψ 0 = 0 := by simp [partialWave,angCoeff_dipole_zero]
    simp [proj,Real.zero_rpow (by norm_num : (5/2:ℝ) ≠ 0)]
  have hy : ‖y‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr h0,mem_ball_zero_iff.mp inside⟩
  let s := ‖y‖
  let w : sphere (0:Phys) 1 := ⟨s⁻¹ • y,by rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.1.le)]; exact inv_mul_cancel₀ hy.1.ne'⟩
  have yw : s • (w:Phys) = y := by change s • (s⁻¹ • y) = y; rw [smul_smul,mul_inv_cancel₀ hy.1.ne',one_smul]
  let E := fun i : Fin 3 => angCoeff ⟨1,i⟩ ψ s - (s*(1-(ζ/2)*s)) • β i
  have decomp : partialWave 1 ψ y - (1-(ζ/2)*s) • reconstructedDipole β y =
      ∑ i : Fin 3, Yk ⟨1,i⟩ w • E i := by
    rw [reconstructedDipole_apply,Finset.smul_sum]
    change (∑ i : Fin 3, Yk ⟨1,i⟩ w • angCoeff ⟨1,i⟩ ψ s) - _ = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have yi : Yk ⟨1,i⟩ y = s * Yk ⟨1,i⟩ w := by
      calc _ = Yk ⟨1,i⟩ (s • (w:Phys)) := congrArg (Yk ⟨1,i⟩) yw.symm
           _ = _ := by simp [Yk,sphHarm_smul]
    rw [yi]
    dsimp only [E]
    module
  rw [decomp,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs,mul_assoc]
  have b := Classical.choose_spec (exists_bound_Yk ⟨1,i⟩) w
  have e : ‖E i‖ ≤ C i * s^(5/2:ℝ) :=
    physical_dipole_cusp hR hsmall hζ hK hL i ψ q (ode i) reg source modulus lip hy
  exact mul_le_mul (b.trans (le_abs_self _)) e (norm_nonneg _) (abs_nonneg _)

end ThermalCrystals.Ground
