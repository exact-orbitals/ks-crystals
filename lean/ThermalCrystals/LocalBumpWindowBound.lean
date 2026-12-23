module

public import ThermalCrystals.LocalBumpCellWindow
public import ThermalCrystals.Uniqueness.FourierFinite
public import ThermalCrystals.Uniqueness.FourierModesCartesian

/-! An `L²` bound for a sum of Fourier modes multiplied by one bump of radius `a` and periodized
to the supercell, uniform in the supercell, the centre and the radius. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Crowding

open NeutralMotif (cubicLattice)

/-- The projection of `z/4` to the unit torus, so that the unit ball lies in one period. -/
def windowRefProjection (z : Phys) : Cell := greenProjection cubicLattice ((1/4 : ℝ) • z)

/-- Let `|u| ≤ U`. The squared norm of the bump times a function `H` of `(x - y)/(4a)` on the
torus is at most `64 U²` times the squared norm of `H`. -/
theorem cellWindow_synthesis_bound {u : Phys → ℝ} (hu : UnitBump u)
    {U : ℝ} (bound : ∀ x, |u x| ≤ U) (S : Lattice) {a : ℝ} (ha : 0<a)
    (hsmall : a ≤ greenInjectivityRadius S) (y : Phys) (H : C(Cell,ℝ))
    (hs : ContDiff ℝ ∞ (fun z => H (windowRefProjection z))) :
    (∫ θ, (periodizedSmear S (fun x => bumpRoot u a y x *
      H (windowRefProjection (a⁻¹ • (x-y)))) θ)^2 ∂cellMeasure S) ≤
      64*U^2 * ∫ θ, (H θ)^2 ∂μcell := by
  let d : ℝ := 1/4
  have hd : 0 < d := by norm_num [d]
  have hrad : d ≤ greenInjectivityRadius cubicLattice := by rw [cubicLattice_greenInjectivityRadius]; norm_num [d]
  let p := fun z => H (windowRefProjection z)
  rw [cellWindow_multiplier_norm hu S ha hsmall y hs,
    ← cellWindow_multiplier_norm hu cubicLattice hd hrad 0 hs]
  have proj (x : Phys) : windowRefProjection (d⁻¹ • (x-0)) = greenProjection cubicLattice x := by
    simp only [windowRefProjection,sub_zero,smul_smul]
    change greenProjection cubicLattice ((d*d⁻¹) • x) = _
    rw [mul_inv_cancel₀ hd.ne',one_smul]
  let g := fun θ => periodizedSmear cubicLattice (fun x => bumpRoot u d 0 x * H (greenProjection cubicLattice x)) θ
  have point (θ : Cell) : (g θ)^2 ≤ 64*U^2*(H θ)^2 := by
    rcases cellWindow_common_lift hu cubicLattice hd hrad 0 θ with h | ⟨x,hx,_,h⟩
    · change (periodizedSmear _ _ _)^2 ≤ _
      rw [h (fun x => H (greenProjection cubicLattice x)), zero_pow (by decide : 2 ≠ 0)]
      positivity
    · change (periodizedSmear _ _ _)^2 ≤ _
      rw [h (fun x => H (greenProjection cubicLattice x)),hx,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [bumpRoot,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (d^3)⁻¹)]
      have hu₂ := pow_le_pow_left₀ (abs_nonneg _) (bound (d⁻¹ • (x-0))) 2
      rw [sq_abs] at hu₂
      exact (mul_le_mul_of_nonneg_left hu₂ (by positivity : 0 ≤ (d^3)⁻¹)).trans_eq (by norm_num [d])
  have measure : cellMeasure cubicLattice = μcell := by simp [cellMeasure,Lattice.vol,cubicLattice]
  simp_rw [proj]
  rw [measure,← integral_const_mul]
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test hd.ne') (0:Phys)
  have hg : ContDiff ℝ ∞ (bumpRoot u d 0) := contDiff_const.mul ht.1
  have hc : HasCompactSupport (bumpRoot u d 0) := ht.2.1.mul_left
  have hφ : ContDiff ℝ ∞ (fun x : Phys => H (greenProjection cubicLattice x)) := by
    have eqn := funext fun x => congrArg H (proj x)
    rw [← eqn]
    exact hs.comp (show ContDiff ℝ ∞ (fun x : Phys => d⁻¹ • (x-0)) by fun_prop)
  have hcont := continuous_of_isSmoothCell (periodizedSmear_smooth cubicLattice (hg.mul hφ) hc.mul_right)
  exact integral_mono ((hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((H.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) point

/-- For a finite sum of Fourier modes with complex coefficients `c`, the squared norm of the bump
times its real part is at most `64 U² Σ |cₖ|²`. -/
theorem cellWindow_fourier_synthesis {u : Phys → ℝ} (hu : UnitBump u)
    {U : ℝ} (bound : ∀ x, |u x| ≤ U) (S : Lattice) {a : ℝ} (ha : 0<a)
    (hsmall : a ≤ greenInjectivityRadius S) (y : Phys) (F : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) :
    (∫ θ, (periodizedSmear S (fun x => bumpRoot u a y x *
      (∑ k ∈ F, c k * UnitAddTorus.mFourier k (windowRefProjection (a⁻¹ • (x-y)))).re) θ)^2
      ∂cellMeasure S) ≤ 64*U^2 * ∑ k ∈ F, ‖c k‖^2 := by
  let H := fun θ : Cell => ∑ k ∈ F, c k * UnitAddTorus.mFourier k θ
  have cont : Continuous H := continuous_finsetSum _ fun k _ =>
    continuous_const.mul (UnitAddTorus.mFourier k).continuous
  let h : C(Cell,ℝ) := ⟨fun θ => (H θ).re,Complex.continuous_re.comp cont⟩
  have smooth (k : Fin 3 → ℤ) : ContDiff ℝ ∞ (fun z => UnitAddTorus.mFourier k (windowRefProjection z)) :=
    (Uniqueness.contDiff_lift_mFourier cubicLattice k).comp
      (show ContDiff ℝ ∞ (fun z : Phys => (1/4:ℝ) • z) by fun_prop)
  have hs : ContDiff ℝ ∞ (fun z => h (windowRefProjection z)) :=
    Complex.reCLM.contDiff.comp (ContDiff.sum (fun k _ => contDiff_const.mul (smooth k)))
  apply (cellWindow_synthesis_bound hu bound S ha hsmall y h hs).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Uniqueness.integral_norm_fourier_sum]
  apply integral_mono ((h.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro θ
  change (H θ).re^2 ≤ ‖H θ‖^2
  simpa using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (H θ)) 2

end ThermalCrystals.Crowding
