module

public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SpectatorLocalOrbitalGraph
public import ThermalCrystals.SpectatorLocalOrbitalGeometry
public import ThermalCrystals.SpectatorLocalOrbital

/-!
# The kinetic operator on a periodized orbital

Its norm is bounded by the L² norms of the second derivatives in `ℝ³`, for every supercell,
translate and spin. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff ComplexConjugate
namespace ThermalCrystals.Spectator
open Crowding

/-- The periodization of a smooth compactly supported function. -/
def compactProfile (S : Lattice) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : OrbitalProfile :=
  ⟨fun x => (periodizedSmear S f x : ℂ),
   Complex.continuous_ofReal.comp (continuous_of_isSmoothCell (periodizedSmear_smooth S hf hc))⟩

/-- The partial derivative along the axis `j`. -/
def cutoffPartial (f : Phys → ℝ) (j : Fin 3) (x : Phys) := fderiv ℝ f x (EuclideanSpace.single j 1)

theorem jet_smooth {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) : ContDiff ℝ ∞ (cutoffPartial f j) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem jet_compact {f : Phys → ℝ} (hc : HasCompactSupport f) (j : Fin 3) : HasCompactSupport (cutoffPartial f j) :=
  hc.fderiv_apply ℝ _

theorem derivative_coeff (S : Lattice) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j : Fin 3)
    (k : Fin 3 → ℤ) : coeff (compactProfile S (jet_smooth hf j) (jet_compact hc j)) k =
    Complex.I * (S.momentum 0 k j:ℂ) * coeff (compactProfile S hf hc) k := by
  let U := periodizedSmear S f
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have smooth : ContDiff ℝ ∞ (S.lift U) := (periodizedSmear_smooth S hf hc).comp T.contDiff
  apply periodicGreen_direction_coeff
  · exact Complex.ofRealCLM.contDiff.comp smooth
  · intro x
    have hw := window_periodized_derivative S (hf.differentiable (by simp)) hc x (EuclideanSpace.single j 1)
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp x ((smooth.differentiable (by simp)) x).hasFDerivAt).fderiv
    change ((S.lift (periodizedSmear S (cutoffPartial f j)) x : ℝ):ℂ) =
      fderiv ℝ (Complex.ofRealCLM ∘ S.lift U) x _
    rw [hd]
    exact congrArg Complex.ofReal hw.symm

theorem norm_translated_compact (S : Lattice) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {a : ℝ} (small : a < greenInjectivityRadius S) (supp : Function.support f ⊆ closedBall 0 a)
    (s : Fin 2) (y : Cell) :
    ‖orbitalSpinLift S s (orbitalTranslate (compactProfile S hf hc) y)‖ = Real.sqrt (∫ x, f x^2) := by
  have : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  have : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  have h := orbitalSpinLift_norm S s (orbitalTranslate (compactProfile S hf hc) y)
  have world := orbital_periodized_squared S hf hc small supp
  rw [cellMeasure,integral_smul_measure] at world h
  change ‖_‖^2 = _ • (∫ θ, ‖(periodizedSmear S f (y-θ):ℂ)‖^2 ∂μcell) at h
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [integral_sub_left_eq_self (fun θ => (periodizedSmear S f θ)^2) μcell y,world] at h
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt h)

/-- The sum of the L² norms of the three second derivatives along the axes. -/
def localOrbitalGraphConst (f : Phys → ℝ) : ℝ :=
  ∑ j : Fin 3, Real.sqrt (∫ x, (cutoffPartial (cutoffPartial f j) j x)^2)

/-- The kinetic operator on every translate of the periodized orbital is bounded by
`localOrbitalGraphConst f`. -/
theorem exists_localOrbital_graph_bound {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {a : ℝ}
    (supp : Function.support f ⊆ closedBall 0 a) :
    ∀ (S : Lattice), a < greenInjectivityRadius S → ∀ (s : Fin 2) (y : Cell),
      let z := orbitalSpinLift S s (orbitalTranslate (compactProfile S hf hc) y)
      ∃ g : sectorMemH2 S (oneElectron S z), ‖kineticOrbital S z g‖ ≤ localOrbitalGraphConst f := by
  let d j := cutoffPartial (cutoffPartial f j) j
  have hd j := jet_smooth (jet_smooth hf j) j
  have cd j := jet_compact (jet_compact hc j) j
  let K := ∑ j : Fin 3, Real.sqrt (∫ x, d j x^2)
  intro S small s y
  let U := compactProfile S hf hc
  let D j := compactProfile S (hd j) (cd j)
  let G : OrbitalProfile := (-1/2:ℂ) • ∑ j, D j
  have freq j k : coeff (D j) k = (-(S.momentum 0 k j:ℂ)^2)*coeff U k := by
    rw [show coeff (D j) k = _ from derivative_coeff S (jet_smooth hf j) (jet_compact hc j) j k,
      derivative_coeff S hf hc]
    linear_combination (S.momentum 0 k j:ℂ)^2 * coeff U k * Complex.I_sq
  have multiplier k : coeff G k = (S.kin 0 k:ℂ)*coeff U k := by
    let χ := UnitAddTorus.mFourier (-k)
    have sum (θ : Cell) : χ θ * G θ = (-1/2:ℂ)*∑ j, (χ θ*D j θ) := by simp [G,Finset.mul_sum]; ring_nf
    change (∫ θ, χ θ * G θ ∂μcell) = _
    simp_rw [sum]
    have hi (j : Fin 3) : Integrable (fun θ => χ θ * D j θ) μcell := (χ.continuous.mul (D j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_const_mul,integral_finsetSum Finset.univ (fun j _ => hi j)]
    change (-1/2:ℂ)*(∑ j, coeff (D j) k) = (S.kin 0 k:ℂ)*coeff U k
    simp_rw [freq]
    simp [Lattice.kin,Fin.sum_univ_three]
    ring
  obtain ⟨g,form⟩ := translated_orbital_kinetic_graph S U G multiplier s y
  refine ⟨g,?_⟩
  rw [form]
  have apart j : Function.support (d j) ⊆ closedBall 0 a :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset (f:=cutoffPartial f j) ℝ _).trans
      ((tsupport_fderiv_apply_subset (f:=f) ℝ _).trans (closure_minimal supp isClosed_closedBall)))
  have each j := norm_translated_compact S (hd j) (cd j) small (apart j) s y
  have lin : orbitalTranslate G y = (-1/2:ℂ) • ∑ j, orbitalTranslate (D j) y := by
    ext x
    simp [orbitalTranslate,G]
  rw [lin,map_smul,map_sum,norm_smul]
  have cmp := norm_sum_le (Finset.univ : Finset (Fin 3)) (fun j => orbitalSpinLift S s (orbitalTranslate (D j) y))
  have hK : 0≤K := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have M : ‖(-1/2:ℂ)‖ ≤ 1 := by norm_num
  refine le_trans (mul_le_mul_of_nonneg_right M (norm_nonneg _)) ?_
  rw [one_mul]
  exact cmp.trans_eq (Finset.sum_congr rfl (fun j _ => each j))

end ThermalCrystals.Spectator
