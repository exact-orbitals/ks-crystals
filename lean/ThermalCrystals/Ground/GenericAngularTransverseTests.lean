import ThermalCrystals.Ground.GenericAngularTransverseCurry

/-! # Original first-tag weak tests in the transverse kinetic fibre -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure (Phys × Phys))
local notation "H" => Lp K 2 volY

/-- Testing the curried column against a fixed transverse vector is the same as
testing the original first-tag slices and integrating their kinetic inner products. -/
private theorem pair_test [TopologicalSpace.SeparableSpace K] {u : Phys × Phys → K} (mu : MemLp u 2 volP)
    {U : Phys → H} (mU : MemLp U 2 volY) (rep : ∀ᵐ x ∂volY, ⇑(U x) =ᵐ[volY] fun y => u (x,y))
    (b : H) {t : Phys → ℝ} (ct : Continuous t) (ht : HasCompactSupport t) :
    ⟪b,∫ x, t x • U x⟫_ℂ = ∫ y, ⟪b y,∫ x, t x • u (x,y)⟫_ℂ := by
  let P := fun p : Phys × Phys => t p.1 • b p.2
  have mt : MemLp t 2 volY := ct.memLp_of_hasCompactSupport ht
  have mP : MemLp P 2 volP := by
    have sm : StronglyMeasurable P := (ct.stronglyMeasurable.comp_measurable measurable_fst).smul
      ((Lp.stronglyMeasurable b).comp_measurable measurable_snd)
    apply (memLp_two_iff_integrable_sq_norm sm.aestronglyMeasurable).mpr
    have sq (f : Phys → ℝ) (sf : MemLp f 2 volY) := (memLp_two_iff_integrable_sq_norm sf.aestronglyMeasurable).mp sf
    have hb := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).mp (Lp.memLp b)
    change Integrable (fun p : Phys × Phys => ‖P p‖^2) ((volume : Measure Phys).prod volume)
    simpa only [P,norm_smul,mul_pow] using (sq t mt).mul_prod hb
  have hi : Integrable (fun p : Phys × Phys => ⟪b p.2,t p.1 • u p⟫_ℂ) volP := by
    apply (L2.integrable_inner (𝕜:=ℂ) (mP.toLp P) (mu.toLp u)).congr
    filter_upwards [mP.coeFn_toLp,mu.coeFn_toLp] with p ep eu
    rw [ep,eu]
    simp only [P,inner_smul_left_eq_smul,inner_smul_right_eq_smul]
  have mtU := mU.locallyIntegrable (by norm_num) |>.integrable_smul_left_of_hasCompactSupport ct ht
  have hslice : ∀ᵐ y ∂volY, MemLp (fun x => u (x,y)) 2 volY := by
    have e := (Measure.measurePreserving_swap (μ:=volY) (ν:=volY))
    obtain ⟨p,h⟩ := exists_curry_physical_L2 (mu.comp_measurePreserving e)
    exact h.mono fun y hy => (Lp.memLp (p y)).ae_eq hy
  change (innerSL ℂ b) _ = _
  rw [←(innerSL ℂ b).integral_comp_comm mtU]
  calc
    _ = ∫ x, ∫ y, ⟪b y,t x • u (x,y)⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [rep] with x e
      change ⟪b,t x • U x⟫_ℂ=_
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul (t x) (U x),e] with y h r
      rw [h,Pi.smul_apply,r]
    _ = ∫ y, ∫ x, ⟪b y,t x • u (x,y)⟫_ℂ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hslice] with y my
      exact (innerSL ℂ (b y)).integral_comp_comm
        (my.locallyIntegrable (by norm_num) |>.integrable_smul_left_of_hasCompactSupport ct ht)

/-- The Cartesian x-gradient of a joint column is the weak x-gradient in the
transverse Hilbert space, tested against arbitrary vectors of that space. -/
theorem weak_first_of_sections [TopologicalSpace.SeparableSpace K]
    {u : Phys × Phys → K} {d : Fin 3 → Phys × Phys → K}
    (mu : MemLp u 2 volP) (md : ∀ i, MemLp (d i) 2 volP)
    {U : Phys → H} {D : Fin 3 → Phys → H} (mU : MemLp U 2 volY) (mD : ∀ i, MemLp (D i) 2 volY)
    (rep : ∀ᵐ x ∂volY, ⇑(U x) =ᵐ[volY] fun y => u (x,y))
    (der : ∀ i, ∀ᵐ x ∂volY, ⇑(D i x) =ᵐ[volY] fun y => d i (x,y))
    (weak : ∀ᵐ y ∂volY, HasHilbertWeakGradient (fun x => u (x,y)) (fun i x => d i (x,y))) :
    HasHilbertWeakGradient U D := by
  intro φ sm hc v
  let t := fun x => fderiv ℝ φ x v
  have tcont : Continuous t := (sm.continuous_fderiv (by simp)).clm_apply continuous_const
  let r := fun p => ∑ i, v i • d i p
  let R := fun x => ∑ i, v i • D i x
  have mr : MemLp r 2 volP := memLp_finsetSum _ fun i _ => (md i).const_smul (v i)
  have mR : MemLp R 2 volY := memLp_finsetSum _ fun i _ => (mD i).const_smul (v i)
  have er : ∀ᵐ x ∂volY, ⇑(R x) =ᵐ[volY] fun y => r (x,y) := by
    filter_upwards [ae_all_iff.mpr der] with x e
    exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ =>
      (Lp.coeFn_smul (v i) (D i x)).trans ((e i).mono fun y h => congrArg (v i • ·) h))
  apply ext_inner_left ℂ
  intro b
  rw [inner_neg_right]
  change ⟪b,∫ x, t x • U x⟫_ℂ = -⟪b,∫ x, φ x • R x⟫_ℂ
  rw [pair_test mu mU rep b tcont (hc.fderiv_apply ℝ v),pair_test mr mR er b sm.continuous hc,←integral_neg]
  apply integral_congr_ae
  filter_upwards [weak] with y h
  change ⟪b y,∫ x, t x • u (x,y)⟫_ℂ = -⟪b y,∫ x, φ x • r (x,y)⟫_ℂ
  rw [show (∫ x, t x • u (x,y)) = -(∫ x, φ x • r (x,y)) from h φ sm hc v,inner_neg_right]

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
