import ThermalCrystals.Ground.AngularHardy
import ThermalCrystals.Ground.RadialPrimitiveEquationEndpoint
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Actual normalized spherical coefficients at the Coulomb endpoint -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground

private theorem zero_harmonic_const (x : Phys) :
    Yk ⟨0,0⟩ x = Yk ⟨0,0⟩ 0 := by simpa using (sphHarm_smul 0 0 0 x).symm

/-- Every normalized degree-one real harmonic annihilates constants under the actual
physical sphere measure, irrespective of the choice of basis of the degree-one space. -/
theorem integral_dipole_harmonic (i : Fin 3) :
    (∫ w : sphere (0:Phys) 1, Yk ⟨1,i⟩ w ∂sphMeasure) = 0 := by
  let c := Yk ⟨0,0⟩ 0
  have nz : c ≠ 0 := by
    intro hc
    have orth := integral_Yk_mul ⟨0,0⟩ ⟨0,0⟩
    have h0 (w : sphere (0:Phys) 1) : Yk ⟨0,0⟩ (w:Phys) = 0 := (zero_harmonic_const _).trans hc
    simp [h0] at orth
  have ne : (⟨1,i⟩ : SphIdx) ≠ ⟨0,0⟩ := fun h => Nat.one_ne_zero (congrArg (fun k : SphIdx => k.1) h)
  have orth : (∫ w : sphere (0:Phys) 1, Yk ⟨1,i⟩ w * Yk ⟨0,0⟩ w ∂sphMeasure) = 0 :=
    (integral_Yk_mul ⟨1,i⟩ ⟨0,0⟩).trans (by simp [ne])
  have eq (w : sphere (0:Phys) 1) : Yk ⟨0,0⟩ (w:Phys) = c := zero_harmonic_const _
  simp_rw [eq, integral_mul_const] at orth
  exact (mul_eq_zero.mp orth).resolve_right nz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A fixed angular projection constant, independent of the target Hilbert space. -/
def sphericalCoefficientBound (k : SphIdx) : ℝ :=
  |Classical.choose (exists_bound_Yk k)| * sphMeasure.real univ

theorem sphericalCoefficientBound_nonneg (k : SphIdx) : 0 ≤ sphericalCoefficientBound k :=
  mul_nonneg (abs_nonneg _) measureReal_nonneg

omit [CompleteSpace H] in
theorem angCoeff_norm_le_of_sphere_bound (k : SphIdx) (f : Phys → H) (s M : ℝ)
    (cap : ∀ w : sphere (0:Phys) 1, ‖f (s • (w:Phys))‖ ≤ M) :
    ‖angCoeff k f s‖ ≤ sphericalCoefficientBound k * M := by
  let b := Classical.choose (exists_bound_Yk k)
  have bd := Classical.choose_spec (exists_bound_Yk k)
  calc
    _ ≤ (|b| * M)*sphMeasure.real univ := by
      apply norm_integral_le_of_norm_le_const
      apply ae_of_all
      intro w
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul ((bd w).trans (le_abs_self b)) (cap w) (norm_nonneg _) (abs_nonneg _)
    _ = _ := by unfold sphericalCoefficientBound; dsimp [b]; ring

/-- The Cartesian source value at the origin never contributes to a dipole. -/
theorem angCoeff_dipole_zero (i : Fin 3) (q : Phys → H) : angCoeff ⟨1,i⟩ q 0 = 0 := by
  simp [angCoeff, integral_smul_const,integral_dipole_harmonic]

/-- The degree-one coefficient inherits any centred pointwise modulus. The constant
only depends on the normalized harmonic and physical surface measure. -/
theorem angCoeff_dipole_modulus (i : Fin 3) :
    ∀ {R : ℝ} (q : Phys → H) (m : ℝ → ℝ),
      ContinuousOn q (ball 0 R) →
      (∀ x ∈ ball 0 R, ‖q x-q 0‖ ≤ m ‖x‖) →
      ∀ s ∈ Ioo 0 R, ‖angCoeff ⟨1,i⟩ q s‖ ≤ sphericalCoefficientBound ⟨1,i⟩*m s := by
  let B := Classical.choose (exists_bound_Yk ⟨1,i⟩)
  have bnd := Classical.choose_spec (exists_bound_Yk ⟨1,i⟩)
  let C := |B|
  intro R q m hq modulus s hs
  let T := sphere (0:Phys) 1
  let Y := fun w : T => Yk ⟨1,i⟩ (w:Phys)
  let f := fun w : T => q (s • (w:Phys))
  have yn : Continuous Y := (continuous_Yk _).comp continuous_subtype_val
  have ns (w : T) : ‖s • (w:Phys)‖ = s := by
    rw [norm_smul,Real.norm_of_nonneg hs.1.le,norm_eq_of_mem_sphere w,mul_one]
  have inc (w : T) : s • (w:Phys) ∈ ball 0 R := mem_ball_zero_iff.mpr ((ns w).trans_lt hs.2)
  have fc : Continuous f := hq.comp_continuous (continuous_subtype_val.const_smul s) inc
  have ifn : Integrable (fun w : T => Y w • f w) sphMeasure := (yn.smul fc).integrable_of_hasCompactSupport (μ := sphMeasure) (HasCompactSupport.of_compactSpace _)
  have iz : Integrable (fun w : T => Y w • q 0) sphMeasure := (yn.smul (continuous_const (y := q 0))).integrable_of_hasCompactSupport (μ := sphMeasure) (HasCompactSupport.of_compactSpace _)
  have eqv : angCoeff ⟨1,i⟩ q s = ∫ w : T, Y w • (f w-q 0) ∂sphMeasure := by
    simp only [smul_sub]
    rw [integral_sub ifn iz,integral_smul_const,show (∫ w, Y w ∂sphMeasure) = 0 from integral_dipole_harmonic i,zero_smul,sub_zero]
    rfl
  rw [eqv]
  calc
    _ ≤ (C*m s)*sphMeasure.real univ := by
      apply norm_integral_le_of_norm_le_const
      apply ae_of_all
      intro w
      rw [norm_smul,Real.norm_eq_abs]
      apply mul_le_mul ((bnd w).trans (le_abs_self B)) _ (norm_nonneg _) (abs_nonneg B)
      simpa only [f,ns] using modulus _ (inc w)
    _ = _ := by unfold sphericalCoefficientBound; dsimp [C,B]; ring

omit [CompleteSpace H] in
private theorem angCoeff_contDiffOn_finite_radius {n : ℕ∞} {R : ℝ} {U : Phys → H} (k : SphIdx)
    (reg : ContDiffOn ℝ n U (ball 0 R)) : ContDiffOn ℝ n (angCoeff k U) (Ioo (-R) R) := by
  let T := sphere (0:Phys) 1
  let μ : Measure Phys := Measure.map ((↑) : T → Phys) sphMeasure
  let f := fun s : ℝ => fun x : Phys => Yk k x • U (s • x)
  have emb : MeasurableEmbedding ((↑) : T → Phys) := MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have almost : ∀ᵐ x ∂μ, x ∈ T := (ae_map_iff emb.measurable.aemeasurable isClosed_sphere.measurableSet).mpr (ae_of_all _ Subtype.property)
  have arg : Set.MapsTo (fun p : ℝ × Phys => p.1 • p.2) (Ioo (-R) R ×ˢ T) (ball 0 R) := by
    intro p hp
    rw [mem_ball_zero_iff,norm_smul,show ‖p.2‖=1 from mem_sphere_zero_iff_norm.mp hp.2,mul_one,Real.norm_eq_abs]
    exact abs_lt.mpr hp.1
  have smoothY : ContDiff ℝ n (Yk k) := (contDiff_peval (sphHarmPoly k.1 k.2)).of_le (by simp)
  have regF : ContDiffOn ℝ n (Function.uncurry f) (Ioo (-R) R ×ˢ T) := by
    apply (smoothY.comp contDiff_snd).contDiffOn.smul
    exact reg.comp (contDiff_fst.smul contDiff_snd).contDiffOn arg
  have integral := regF.parametric_integral (μ := μ) isOpen_Ioo (isCompact_sphere (0:Phys) 1)
    (s₀ := T) Subset.rfl (measure_ne_top μ T)
  have eq : (fun s => ∫ x in T, f s x ∂μ) = angCoeff k U := by
    funext s
    rw [Measure.restrict_eq_self_of_ae_mem almost]
    exact emb.integral_map (f s)
  exact eq ▸ integral

omit [CompleteSpace H] in
/-- Physical C¹ regularity of the gauged column passes through the actual normalized
angular coefficient, at zero as well as at every positive radius. -/
theorem angCoeff_contDiffOn_radius {R : ℝ} {U : Phys → H} (k : SphIdx)
    (reg : ContDiffOn ℝ 1 U (ball 0 R)) : ContDiffOn ℝ 1 (angCoeff k U) (Ioo (-R) R) :=
  angCoeff_contDiffOn_finite_radius (n := 1) k reg

omit [CompleteSpace H] in
/-- A continuous physical source has continuous normalized coefficients on the full
signed radius interval, including the centre. -/
theorem angCoeff_continuousOn_radius {R : ℝ} {q : Phys → H} (k : SphIdx)
    (source : ContinuousOn q (ball 0 R)) : ContinuousOn (angCoeff k q) (Ioo (-R) R) :=
  (angCoeff_contDiffOn_finite_radius (n := 0) k (contDiffOn_zero.mpr source)).continuousOn

omit [CompleteSpace H] in
/-- Restricting the physical radial gauge to a sphere multiplies each actual coefficient
by the corresponding scalar gauge, with no normalization factor. -/
theorem raw_angCoeff_of_gauged {s : ℝ} (hs : 0 ≤ s) (ζ : ℝ) (k : SphIdx) (p : Phys → H) :
    angCoeff k p s = Real.exp (-ζ*s) • angCoeff k (fun x => Real.exp (ζ*‖x‖) • p x) s := by
  unfold angCoeff
  rw [← integral_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  change Yk k w • p (s • (w : Phys)) = Real.exp (-ζ*s) • (Yk k w • (Real.exp (ζ*‖s • (w:Phys)‖) • p (s • (w:Phys))))
  rw [norm_smul,Real.norm_of_nonneg hs,norm_eq_of_mem_sphere w,mul_one,smul_comm (Yk k _),
    smul_smul,← Real.exp_add,show -ζ*s+ζ*s=0 by ring,Real.exp_zero,one_smul]

omit [CompleteSpace H] in
/-- Removing the Coulomb gauge preserves C¹ regularity of every normalized angular
coefficient on positive radii. -/
theorem raw_angCoeff_contDiffOn_pos {R ζ : ℝ} {ψ : Phys → H} (k : SphIdx)
    (reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ*‖x‖) • ψ x) (ball 0 R)) :
    ContDiffOn ℝ 1 (angCoeff k ψ) (Ioo 0 R) := by
  have sub : Ioo (0:ℝ) R ⊆ Ioo (-R) R := by
    intro s hs
    exact ⟨by linarith [hs.1, hs.2],hs.2⟩
  have scalar : ContDiff ℝ 1 (fun s : ℝ => Real.exp (-ζ*s)) := by fun_prop
  apply (scalar.contDiffOn.smul ((angCoeff_contDiffOn_radius k reg).mono sub)).congr
  exact fun s hs => raw_angCoeff_of_gauged hs.1.le ζ k ψ

/-- Finite radius-zero mean and dipole endpoint data from the original physical
gauged column. The limit of each dipole quotient is the derivative of that column's
normalized harmonic coefficient. -/
theorem physical_dipole_endpoints {ζ R : ℝ} (hR : 0 < R) (i : Fin 3) (p : Phys → H)
    (reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ*‖x‖) • p x) (ball 0 R))
    {dp : ℝ → H} (first : ∀ s ∈ Ioo 0 R, HasDerivAt (angCoeff ⟨1,i⟩ p) (dp s) s) :
    let W := angCoeff ⟨1,i⟩ (fun x => Real.exp (ζ*‖x‖) • p x)
    Tendsto (dipoleGaugedProfile ζ (angCoeff ⟨1,i⟩ p)) (𝓝[>] 0) (𝓝 (deriv W 0)) ∧
      Tendsto (dipoleCoulombFlux ζ (angCoeff ⟨1,i⟩ p) dp) (𝓝[>] 0) (𝓝 0) := by
  apply dipoleCoulomb_endpoints hR _ (angCoeff_dipole_zero i _) _ first
  · exact (angCoeff_contDiffOn_radius _ reg).contDiffAt (Ioo_mem_nhds (by linarith) hR)
  · exact fun s hs => raw_angCoeff_of_gauged hs.1.le ζ _ p

omit [CompleteSpace H] in
theorem physical_mean_endpoints {ζ R : ℝ} (hR : 0 < R) (p : Phys → H)
    (reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ*‖x‖) • p x) (ball 0 R))
    {dp : ℝ → H} (first : ∀ s ∈ Ioo 0 R, HasDerivAt (angCoeff ⟨0,0⟩ p) (dp s) s) :
    Tendsto (meanGaugedProfile ζ (angCoeff ⟨0,0⟩ p)) (𝓝[>] 0) (𝓝 (angCoeff ⟨0,0⟩ p 0)) ∧
      Tendsto (meanCoulombFlux ζ (angCoeff ⟨0,0⟩ p) dp) (𝓝[>] 0) (𝓝 0) := by
  let W := angCoeff ⟨0,0⟩ (fun x => Real.exp (ζ*‖x‖) • p x)
  have cw := (angCoeff_contDiffOn_radius ⟨0,0⟩ reg).contDiffAt (Ioo_mem_nhds (by linarith) hR)
  have at0 : W 0 = angCoeff ⟨0,0⟩ p 0 := by simp only [W,angCoeff,zero_smul,norm_zero,mul_zero,Real.exp_zero,one_smul]
  simpa only [at0] using meanCoulomb_endpoints (W := W) hR cw (fun s hs => raw_angCoeff_of_gauged hs.1.le ζ _ p) first

end ThermalCrystals.Ground
