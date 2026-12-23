module

public import ThermalCrystals.SpectatorLocalOrbitalCollar

/-! # A measurable lift from the torus to `ℝ³` that is the identity on a ball -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.Spectator
open Crowding Interacting

/-- There is a measurable lift from the torus to `ℝ³` that inverts the projection on the ball of
radius `A`. A periodized function with support in this ball is the function at the lifted point.
-/
theorem collar_lift (S : Lattice) {A : ℝ} (hA : 0≤A) (fit : A < greenInjectivityRadius S) :
    ∃ pos : Cell → Phys, Measurable pos ∧ (∀ θ, greenProjection S (pos θ)=θ) ∧
      (∀ y∈closedBall 0 A, pos (greenProjection S y)=y) ∧
      ∀ (f : Phys → ℝ), tsupport f ⊆ closedBall 0 A → ∀ θ,
        periodizedSmear S f θ = f (pos θ) := by
  classical
  let D := closedBall (0:Phys) A
  let W := greenProjection S '' D
  obtain ⟨wm,L,lm,left,right⟩ := windowCutoff_lift S 0 hA fit
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (0:ℝ))
  let other (θ : Cell) := fromCoord S (e θ).val
  have om : Measurable other := (continuous_fromCoord S).measurable.comp (measurable_subtype_coe.comp e.measurable)
  have ov (θ : Cell) : greenProjection S (other θ)=θ := by
    change toCell (toCoord S (fromCoord S (e θ).val))=θ
    rw [toCoord_fromCoord]
    exact e.symm_apply_apply θ
  let pos := W.piecewise L other
  have pl (y : Phys) (hy : y∈D) : pos (greenProjection S y)=y := by
    rw [show pos (greenProjection S y)=L _ from piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ hy),left y hy]
  have pr (θ : Cell) : greenProjection S (pos θ)=θ := by
    by_cases h : θ ∈ W
    · change greenProjection S (W.piecewise L other θ)=θ
      rw [piecewise_eq_of_mem _ _ _ h]; exact (right θ h).1
    · change greenProjection S (W.piecewise L other θ)=θ
      rw [piecewise_eq_of_notMem _ _ _ h]; exact ov θ
  refine ⟨pos,lm.piecewise wm om,pr,pl,fun f supp θ => ?_⟩
  have eqn := chart_periodized S pos pl supp θ
  by_cases h : θ∈W
  · exact eqn.trans (indicator_of_mem h _)
  · rw [eqn,indicator_of_notMem h]
    by_contra ne
    exact h ⟨pos θ,supp (subset_tsupport _ (Ne.symm ne)),pr θ⟩

/-- The cutoffs of radii `R` and `2R` both equal one on the ball of radius `R`. -/
theorem collarFields_eq_one (S : Lattice) {R : ℝ} (hR : 0<R) (fit : 4*R < greenInjectivityRadius S) :
    ∀ θ∈greenProjection S '' closedBall 0 R,
      collarField S hR θ=1 ∧ collarField S (by positivity : 0<2*R) θ=1 :=
  fun θ hx => ⟨collarField_plateau S hR (by linarith) hx,
    collarField_plateau S (by positivity) (by linarith)
      (image_mono (closedBall_subset_closedBall (by linarith)) hx)⟩

/-- There is a radius `R` such that the ball of radius `R` contains a given ball and the unit
balls about all points of a primitive cell, and the ball of radius `4R` fits in all large
supercells. -/
theorem exists_collar_radius (Λ : Lattice) (donorRadius : ℝ) :
    ∃ R>0, donorRadius ≤ R ∧
      (∀ x∈orbitalPrimitiveCentres Λ, ‖x‖+1≤R) ∧
      ∀ᶠ l : ℕ in atTop, ∀ hl : 1≤l, 4*R < greenInjectivityRadius (Λ.supercell l hl) := by
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0:Phys)).mp (orbitalPrimitiveCentres_compact Λ).isBounded
  let R := |B| + |donorRadius| + 2
  have hR : 0<R := by dsimp [R]; positivity
  refine ⟨R,hR,?_,?_,?_⟩
  · dsimp [R]
    linarith [le_abs_self donorRadius,abs_nonneg B]
  · intro x hx
    have h := mem_closedBall.mp (hB hx)
    rw [dist_zero_right] at h
    dsimp [R]
    linarith [le_abs_self B,abs_nonneg donorRadius]
  · have hr := (greenInjectivityRadius_spec Λ).1
    obtain ⟨N,hN⟩ := exists_nat_gt (4*R/greenInjectivityRadius Λ)
    filter_upwards [eventually_ge_atTop N] with l hl
    intro pos
    rw [window_supercell_injectivity]
    exact (div_lt_iff₀ hr).mp (hN.trans_le (Nat.cast_le.mpr hl))

end ThermalCrystals.Spectator
