import ThermalCrystals.LocalBlobCellWindow
import ThermalCrystals.Uniqueness.FourierFinite
import ThermalCrystals.Uniqueness.FourierPhysical

/-! # Physical volume bound for a Fourier synthesis on one scaled blob -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.BlobBudget

private abbrev C₀ := NeutralMotif.probeLattice
def windowRefProjection (z : Phys) : Cell := greenProjection C₀ ((1/4 : ℝ) • z)

/-- Pull any smooth reference multiplier back at local cube side `4a`.
The square norm in the actual supercell is bounded by the reference Haar
norm with factor `4³ sup|u|²`, uniformly in the supercell, tag and radius. -/
theorem cellWindow_synthesis_bound {u : Phys → ℝ} (hu : UnitBlob u)
    {U : ℝ} (bound : ∀ x, |u x| ≤ U) (S : Lattice) {a : ℝ} (ha : 0<a)
    (hsmall : a ≤ greenInjectivityRadius S) (y : Phys) (H : C(Cell,ℝ))
    (hs : ContDiff ℝ ∞ (fun z => H (windowRefProjection z))) :
    (∫ θ, (periodizedSmear S (fun x => blobRoot u a y x *
      H (windowRefProjection (a⁻¹ • (x-y)))) θ)^2 ∂cellMeasure S) ≤
      64*U^2 * ∫ θ, (H θ)^2 ∂μcell := by
  let d : ℝ := 1/4
  have hd : 0 < d := by norm_num [d]
  have hrad : d ≤ greenInjectivityRadius C₀ := by rw [probe_green_geometry.1]; norm_num [d]
  let p := fun z => H (windowRefProjection z)
  rw [cellWindow_multiplier_norm hu S ha hsmall y hs,
    ← cellWindow_multiplier_norm hu C₀ hd hrad 0 hs]
  have proj (x : Phys) : windowRefProjection (d⁻¹ • (x-0)) = greenProjection C₀ x := by
    simp only [windowRefProjection,sub_zero,smul_smul]
    change greenProjection C₀ ((d*d⁻¹) • x) = _
    rw [mul_inv_cancel₀ hd.ne',one_smul]
  let g := fun θ => periodizedSmear C₀ (fun x => blobRoot u d 0 x * H (greenProjection C₀ x)) θ
  have point (θ : Cell) : (g θ)^2 ≤ 64*U^2*(H θ)^2 := by
    rcases cellWindow_common_lift hu C₀ hd hrad 0 θ with h | ⟨x,hx,_,h⟩
    · change (periodizedSmear _ _ _)^2 ≤ _
      rw [h (fun x => H (greenProjection C₀ x)), zero_pow (by decide : 2 ≠ 0)]
      positivity
    · change (periodizedSmear _ _ _)^2 ≤ _
      rw [h (fun x => H (greenProjection C₀ x)),hx,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [blobRoot,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (d^3)⁻¹)]
      have hu₂ := pow_le_pow_left₀ (abs_nonneg _) (bound (d⁻¹ • (x-0))) 2
      rw [sq_abs] at hu₂
      exact (mul_le_mul_of_nonneg_left hu₂ (by positivity : 0 ≤ (d^3)⁻¹)).trans_eq (by norm_num [d])
  have measure : cellMeasure C₀ = μcell := by simp [cellMeasure,Lattice.vol,C₀,NeutralMotif.probeLattice]
  simp_rw [proj]
  rw [measure,← integral_const_mul]
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test hd.ne') (0:Phys)
  have hg : ContDiff ℝ ∞ (blobRoot u d 0) := contDiff_const.mul ht.1
  have hc : HasCompactSupport (blobRoot u d 0) := ht.2.1.mul_left
  have hφ : ContDiff ℝ ∞ (fun x : Phys => H (greenProjection C₀ x)) := by
    have eqn := funext fun x => congrArg H (proj x)
    rw [← eqn]
    exact hs.comp (show ContDiff ℝ ∞ (fun x : Phys => d⁻¹ • (x-0)) by fun_prop)
  have hcont := continuous_of_isSmoothCell (periodizedSmear_smooth C₀ (hg.mul hφ) hc.mul_right)
  exact integral_mono ((hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((H.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) point


/-- Real synthesis with arbitrary complex coefficients controls both real
columns of every mode. The constant is independent of the number of modes. -/
theorem cellWindow_fourier_synthesis {u : Phys → ℝ} (hu : UnitBlob u)
    {U : ℝ} (bound : ∀ x, |u x| ≤ U) (S : Lattice) {a : ℝ} (ha : 0<a)
    (hsmall : a ≤ greenInjectivityRadius S) (y : Phys) (F : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) :
    (∫ θ, (periodizedSmear S (fun x => blobRoot u a y x *
      (∑ k ∈ F, c k * UnitAddTorus.mFourier k (windowRefProjection (a⁻¹ • (x-y)))).re) θ)^2
      ∂cellMeasure S) ≤ 64*U^2 * ∑ k ∈ F, ‖c k‖^2 := by
  let H := fun θ : Cell => ∑ k ∈ F, c k * UnitAddTorus.mFourier k θ
  have cont : Continuous H := continuous_finsetSum _ fun k _ =>
    continuous_const.mul (UnitAddTorus.mFourier k).continuous
  let h : C(Cell,ℝ) := ⟨fun θ => (H θ).re,Complex.continuous_re.comp cont⟩
  have smooth (k : Fin 3 → ℤ) : ContDiff ℝ ∞ (fun z => UnitAddTorus.mFourier k (windowRefProjection z)) :=
    (Uniqueness.contDiff_lift_mFourier C₀ k).comp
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

end ThermalCrystals.BlobBudget
