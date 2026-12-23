module

public import ThermalCrystals.SpectatorLocalOrbitalHamiltonian
public import ThermalCrystals.CountChartProfile
public import ThermalCrystals.LocalBallLift

/-! # A smooth cutoff on a ball and its one-electron state -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff
namespace ThermalCrystals.Spectator
open Interacting Crowding

/-- A smooth function that equals one on the ball of radius `R` and is supported in the ball of
radius `2R`. -/
def collarBump {R : ℝ} (hR : 0<R) : ContDiffBump (0:Phys) := ⟨R,2*R,hR,by linarith⟩

theorem collarBump_support {R : ℝ} (hR : 0<R) : tsupport (collarBump hR : Phys → ℝ) ⊆ closedBall 0 (2*R) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra out
  exact hx ((collarBump hR).zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr out)).le)

/-- The periodization of the cutoff. -/
def collarField (S : Lattice) {R : ℝ} (hR : 0<R) : Cell → ℝ := periodizedSmear S (collarBump hR)

theorem collarField_smooth (S : Lattice) {R : ℝ} (hR : 0<R) : IsSmoothCell (collarField S hR) :=
  periodizedSmear_smooth S (collarBump hR).contDiff (collarBump hR).hasCompactSupport

/-- The periodized cutoff has values in `[0,1]`, agrees with the cutoff on the ball of radius
`2R`, and vanishes outside its image. -/
theorem collarField_spec (S : Lattice) {R : ℝ} (hR : 0<R) (fit : 2*R < greenInjectivityRadius S) :
    (∀ θ, 0 ≤ collarField S hR θ ∧ collarField S hR θ ≤ 1) ∧
    (∀ x∈closedBall 0 (2*R), collarField S hR (greenProjection S x) = collarBump hR x) ∧
    (∀ θ∉greenProjection S '' closedBall 0 (2*R), collarField S hR θ = 0) := by
  classical
  let D := closedBall (0:Phys) (2*R)
  obtain ⟨_,L,_,left,_⟩ := windowCutoff_lift S 0 (by positivity : 0 ≤ 2*R) fit
  have formula θ := chart_periodized S L left (collarBump_support hR) θ
  refine ⟨fun θ => ?_,fun x hx => ?_,fun θ ht => ?_⟩
  · change 0 ≤ periodizedSmear S _ θ ∧ periodizedSmear S _ θ ≤ 1
    rw [formula]
    by_cases inside : θ ∈ greenProjection S '' D
    · rw [indicator_of_mem inside]; exact ⟨(collarBump hR).nonneg,(collarBump hR).le_one⟩
    · rw [indicator_of_notMem inside]; norm_num
  · exact (formula _).trans (by rw [indicator_of_mem (mem_image_of_mem _ hx),left x hx])
  · exact (formula _).trans (indicator_of_notMem ht _)

theorem collarField_plateau (S : Lattice) {R : ℝ} (hR : 0<R) (fit : 2*R < greenInjectivityRadius S)
    {θ : Cell} (ht : θ∈greenProjection S '' closedBall 0 R) : collarField S hR θ=1 := by
  obtain ⟨x,hx,rfl⟩ := ht
  exact ((collarField_spec S hR fit).2.1 x (closedBall_subset_closedBall (by linarith) hx)).trans
    ((collarBump hR).one_of_mem_closedBall hx)

/-- The cutoff as a one-electron state of spin `s`. -/
def collarOrbital (S : Lattice) {R : ℝ} (hR : 0<R) (s : Fin 2) :=
  orbitalSpinLift S s (compactProfile S (collarBump hR).contDiff (collarBump hR).hasCompactSupport)

theorem collarOrbital_ae (S : Lattice) {R : ℝ} (hR : 0<R) (s : Fin 2) :
    ∀ᵐ q ∂spaceSpinMeasure S, collarOrbital S hR s q = if q.2=s then (collarField S hR q.1 : ℂ) else 0 := by
  filter_upwards [orbitalSpinLift_ae S s (compactProfile S (collarBump hR).contDiff (collarBump hR).hasCompactSupport)] with q h
  change orbitalSpinLift S s _ q = _
  rw [h]
  by_cases e : q.2=s <;> simp [e,compactProfile,collarField]

theorem collarOrbital_norm (S : Lattice) {R : ℝ} (hR : 0<R) (fit : 2*R < greenInjectivityRadius S) (s : Fin 2) :
    ‖collarOrbital S hR s‖ = Real.sqrt (∫ x, (collarBump hR x)^2) := by
  let b := collarBump hR
  have h := orbitalSpinLift_norm S s (compactProfile S b.contDiff b.hasCompactSupport)
  change ‖collarOrbital S hR s‖^2 = ∫ θ, ‖(periodizedSmear S b θ:ℂ)‖^2 ∂cellMeasure S at h
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  have per := orbital_periodized_squared S b.contDiff b.hasCompactSupport fit ((subset_tsupport _).trans (collarBump_support hR))
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (h.trans per))

end ThermalCrystals.Spectator
