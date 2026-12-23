module

public import ThermalCrystals.SpectatorHighTransferTail
public import ThermalCrystals.SpectatorLocalOrbitalHamiltonian

/-!
# The kinetic operator on smooth functions in a ball

A smooth function `φ` with compact support in a ball below the injectivity radius, inserted in
spin `s` by `chartMode`, is in the one-electron H² domain of the supercell, and the kinetic
operator maps it to the state of `-Δφ/2`. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped InnerProductSpace ContDiff Laplacian ComplexConjugate
namespace ThermalCrystals.Spectator
open Crowding Interacting

/-- If the Fourier coefficients of `G` are those of `U` times the kinetic symbol, then the kinetic
operator maps the state of `U` to the state of `G`. -/
theorem spinLift_kinetic_graph (S : Lattice) (U G : OrbitalProfile)
    (id : ∀ k, coeff G k = (S.kin 0 k : ℂ) * coeff U k) (s : Fin 2) :
    ∃ h : sectorMemH2 S (oneElectron S (orbitalSpinLift S s U)),
      kineticOrbital S (orbitalSpinLift S s U) h = orbitalSpinLift S s G := by
  have graph : ∃ h : sectorMemH2 S (oneElectron S (orbitalSpinLift S s U)),
      sectorKinOp S (oneElectron S (orbitalSpinLift S s U)) h = oneElectron S (orbitalSpinLift S s G) := by
    apply SmoothMultiplier.graph_of_coeff
    intro t n
    rw [oneElectron_spin_coeff, id, oneElectron_spin_coeff]
    simp only [sectorSymbol, Fin.sum_univ_one]
    ring
  obtain ⟨h, he⟩ := graph
  refine ⟨h, ?_⟩
  let T : SpinOrbital S →ₗᵢ[ℂ] SpaceSpinL2 S 1 :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_piUnique (fun _ : Fin 1 => spaceSpinMeasure S))
  apply T.injective
  exact (Spectator.oneElectron_kineticOrbital S _ h).trans he

private theorem axis_tsupport (f : Phys → ℝ) (j : Fin 3) :
    tsupport (cutoffPartial f j) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset (f:=f) ℝ _

/-- The second derivative of a real function in the direction of the axis `j`. -/
def axisSecond (f : Phys → ℝ) (j : Fin 3) : Phys → ℝ :=
  cutoffPartial (cutoffPartial f j) j

theorem second_smooth {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    ContDiff ℝ ∞ (axisSecond f j) := Spectator.jet_smooth (Spectator.jet_smooth hf j) j

theorem second_compact {f : Phys → ℝ} (hc : HasCompactSupport f) (j : Fin 3) :
    HasCompactSupport (axisSecond f j) := Spectator.jet_compact (Spectator.jet_compact hc j) j

private theorem second_tsupport (f : Phys → ℝ) (j : Fin 3) :
    tsupport (axisSecond f j) ⊆ tsupport f :=
  (axis_tsupport _ j).trans (axis_tsupport f j)

private theorem second_coeff (S : Lattice) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : Fin 3) (k : Fin 3 → ℤ) :
    coeff (compactProfile S (second_smooth hf j) (second_compact hc j)) k =
      (-(S.momentum 0 k j:ℂ)^2) * coeff (compactProfile S hf hc) k := by
  rw [show coeff (compactProfile S (second_smooth hf j) (second_compact hc j)) k = _ from
    derivative_coeff S (Spectator.jet_smooth hf j) (Spectator.jet_compact hc j) j k, derivative_coeff S hf hc]
  linear_combination (S.momentum 0 k j:ℂ)^2 * coeff (compactProfile S hf hc) k * Complex.I_sq

private theorem coeff_add (U V : OrbitalProfile) (k : Fin 3 → ℤ) :
    coeff (⇑(U + V)) k = coeff U k + coeff V k := by
  have hU : Integrable (fun θ => UnitAddTorus.mFourier (-k) θ * U θ) μcell :=
    ((UnitAddTorus.mFourier (-k)).continuous.mul U.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hV : Integrable (fun θ => UnitAddTorus.mFourier (-k) θ * V θ) μcell :=
    ((UnitAddTorus.mFourier (-k)).continuous.mul V.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold coeff
  rw [← integral_add hU hV]
  congr 1
  funext θ
  simp [mul_add]

private theorem coeff_smul (c : ℂ) (U : OrbitalProfile) (k : Fin 3 → ℤ) :
    coeff (⇑(c • U)) k = c * coeff U k := by
  unfold coeff
  rw [← integral_const_mul]
  congr 1
  funext θ
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem coeff_sum (U : Fin 3 → OrbitalProfile) (k : Fin 3 → ℤ) :
    coeff (⇑(∑ j, U j)) k = ∑ j, coeff (U j) k := by
  rw [Fin.sum_univ_three, coeff_add, coeff_add, Fin.sum_univ_three]

/-- The periodization of `-Δf/2` for a real smooth compactly supported `f`. -/
def realKineticProfile (S : Lattice) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    OrbitalProfile :=
  (-1/2:ℂ) • ∑ j, compactProfile S (second_smooth hf j) (second_compact hc j)

private theorem realKineticProfile_coeff (S : Lattice) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : Fin 3 → ℤ) :
    coeff (realKineticProfile S hf hc) k = (S.kin 0 k:ℂ) * coeff (compactProfile S hf hc) k := by
  rw [realKineticProfile, coeff_smul, coeff_sum]
  rw [Finset.sum_congr rfl (fun j _ => second_coeff S hf hc j k)]
  simp [Lattice.kin, Fin.sum_univ_three]
  ring

theorem re_smooth {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (fun x => (φ x).re) :=
  Complex.reCLM.contDiff.comp hφ

theorem im_smooth {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (fun x => (φ x).im) :=
  Complex.imCLM.contDiff.comp hφ

theorem re_compact {φ : Phys → ℂ} (hc : HasCompactSupport φ) : HasCompactSupport (fun x => (φ x).re) :=
  hc.comp_left Complex.zero_re

theorem im_compact {φ : Phys → ℂ} (hc : HasCompactSupport φ) : HasCompactSupport (fun x => (φ x).im) :=
  hc.comp_left Complex.zero_im

private theorem re_tsupport (φ : Phys → ℂ) : tsupport (fun x => (φ x).re) ⊆ tsupport φ :=
  tsupport_comp_subset Complex.zero_re φ

private theorem im_tsupport (φ : Phys → ℂ) : tsupport (fun x => (φ x).im) ⊆ tsupport φ :=
  tsupport_comp_subset Complex.zero_im φ

/-- The periodization of a complex smooth compactly supported function. -/
def chartProfile (S : Lattice) {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    OrbitalProfile :=
  compactProfile S (re_smooth hφ) (re_compact hc) + Complex.I • compactProfile S (im_smooth hφ) (im_compact hc)

/-- The periodization of `-Δφ/2`. -/
def chartKineticProfile (S : Lattice) {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    OrbitalProfile :=
  realKineticProfile S (re_smooth hφ) (re_compact hc) +
    Complex.I • realKineticProfile S (im_smooth hφ) (im_compact hc)

theorem chartKineticProfile_coeff (S : Lattice) {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (k : Fin 3 → ℤ) :
    coeff (chartKineticProfile S hφ hc) k = (S.kin 0 k:ℂ) * coeff (chartProfile S hφ hc) k := by
  rw [chartKineticProfile, chartProfile, coeff_add, coeff_add, coeff_smul, coeff_smul,
    realKineticProfile_coeff, realKineticProfile_coeff]
  ring

/-- The Euclidean Laplacian of a real smooth profile along the Cartesian axes. -/
theorem laplacian_axisSecond {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (y : Phys) :
    Δ f y = ∑ j, axisSecond f j y := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedFDeriv_two_apply]
  have hd : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have e : fderiv ℝ (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) y =
      (fderiv ℝ (fderiv ℝ f) y).flip (EuclideanSpace.single j 1) := by
    rw [fderiv_clm_apply (hd y) (differentiableAt_const _)]
    simp
  show _ = fderiv ℝ (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) y (EuclideanSpace.single j 1)
  rw [e]
  simp

theorem laplacian_complex_axis {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) (y : Phys) :
    Δ φ y = ∑ j, ((axisSecond (fun x => (φ x).re) j y : ℂ) +
      Complex.I * (axisSecond (fun x => (φ x).im) j y : ℂ)) := by
  have split : φ = (Complex.ofRealCLM ∘ fun x => (φ x).re) +
      Complex.I • (Complex.ofRealCLM ∘ fun x => (φ x).im) := by
    funext x
    simp only [Pi.add_apply, Function.comp_apply, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have h1 : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ fun x => (φ x).re) y :=
    ((Complex.ofRealCLM.contDiff.comp (re_smooth hφ)).of_le (by simp)).contDiffAt
  have h2 : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ fun x => (φ x).im) y :=
    ((Complex.ofRealCLM.contDiff.comp (im_smooth hφ)).of_le (by simp)).contDiffAt
  have h3 : ContDiffAt ℝ 2 (Complex.I • (Complex.ofRealCLM ∘ fun x => (φ x).im)) y :=
    h2.const_smul Complex.I
  conv_lhs => rw [split]
  rw [h1.laplacian_add h3, InnerProductSpace.laplacian_smul _ h2,
    ((re_smooth hφ).of_le (by simp)).contDiffAt.laplacian_CLM_comp_left,
    ((im_smooth hφ).of_le (by simp)).contDiffAt.laplacian_CLM_comp_left,
    Function.comp_apply, Function.comp_apply, laplacian_axisSecond (re_smooth hφ),
    laplacian_axisSecond (im_smooth hφ)]
  simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- The state of a function `g` on the ball is the state of any continuous periodic function that
agrees with it on the ball. -/
theorem chartMode_eq_spinLift (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) {g : Phys → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (supp : tsupport g ⊆ closedBall 0 A) (U : OrbitalProfile)
    (hU : ∀ θ, U θ = g (chartSection S A θ)) :
    chartMode S A s g = orbitalSpinLift S s U := by
  apply Lp.ext
  filter_upwards [chartMode_ae S hA fit s (Interacting.test_memLp hg hgc _),
    orbitalSpinLift_ae S s U] with t h1 h2
  rw [h1, h2]
  unfold chartFun
  split_ifs with hs
  · rw [one_mul, hU]
    by_cases hx : chartSection S A t.1 ∈ closedBall (0:Phys) A
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (supp h))]
  · exact (zero_mul _).symm

theorem chartProfile_value (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (supp : tsupport φ ⊆ closedBall 0 A) (θ : Cell) :
    chartProfile S hφ hc θ = φ (chartSection S A θ) := by
  obtain ⟨_, _, _, eval⟩ := chartSection_spec S hA fit
  change ((periodizedSmear S (fun x => (φ x).re) θ : ℝ) : ℂ) +
    Complex.I * ((periodizedSmear S (fun x => (φ x).im) θ : ℝ) : ℂ) = _
  rw [eval _ ((re_tsupport φ).trans supp), eval _ ((im_tsupport φ).trans supp), mul_comm]
  exact Complex.re_add_im _

theorem chartKineticProfile_value (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (supp : tsupport φ ⊆ closedBall 0 A) (θ : Cell) :
    chartKineticProfile S hφ hc θ = -(1/2:ℂ) * Δ φ (chartSection S A θ) := by
  obtain ⟨_, _, _, eval⟩ := chartSection_spec S hA fit
  rw [laplacian_complex_axis hφ]
  change (-1/2:ℂ) * (∑ j, ((periodizedSmear S (axisSecond (fun x => (φ x).re) j) θ : ℝ) : ℂ)) +
    Complex.I * ((-1/2:ℂ) * ∑ j, ((periodizedSmear S (axisSecond (fun x => (φ x).im) j) θ : ℝ) : ℂ)) = _
  simp only [eval _ ((second_tsupport _ _).trans ((re_tsupport φ).trans supp)),
    eval _ ((second_tsupport _ _).trans ((im_tsupport φ).trans supp))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A smooth function `φ` with compact support in the ball gives a one-electron state in the H²
domain, and the kinetic operator maps it to the state of `-Δφ/2`. -/
theorem chartMode_kinetic_graph (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (supp : tsupport φ ⊆ closedBall 0 A) :
    ∃ h : sectorMemH2 S (oneElectron S (chartMode S A s φ)),
      kineticOrbital S (chartMode S A s φ) h = chartMode S A s (fun x => -(1/2:ℂ) * Δ φ x) := by
  obtain ⟨hΔ, hΔc, hΔs⟩ := laplacian_complex_test hφ hc
  have e1 : chartMode S A s φ = orbitalSpinLift S s (chartProfile S hφ hc) :=
    chartMode_eq_spinLift S hA fit s hφ.continuous hc supp _ (chartProfile_value S hA fit hφ hc supp)
  have e2 : chartMode S A s (fun x => -(1/2:ℂ) * Δ φ x) = orbitalSpinLift S s (chartKineticProfile S hφ hc) := by
    apply chartMode_eq_spinLift S hA fit s (continuous_const.mul hΔ) hΔc.mul_left
    · exact (tsupport_mul_subset_right).trans (hΔs.trans supp)
    · exact chartKineticProfile_value S hA fit hφ hc supp
  rw [e1, e2]
  exact spinLift_kinetic_graph S _ _ (chartKineticProfile_coeff S hφ hc) s

end ThermalCrystals.Spectator
