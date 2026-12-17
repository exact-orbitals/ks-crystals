import ThermalCrystals.PhysicalSpectatorLocalDonorCollar

/-! One global measurable position map gives the actual periodized cutoffs
and recovers every physical location in the collar. The radius is fixed
before the supercell and also covers the primitive tile and all small
mollifier supports. -/
noncomputable section
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.PhysicalSpectator
open BlobBudget PhysicalBoundary

/-- The lift is a genuine section on the entire cell and a left inverse on
the chosen physical chart. It evaluates all supported profiles simultaneously. -/
theorem physical_collar_lift (S : Lattice) {A : ℝ} (hA : 0≤A) (fit : A < greenInjectivityRadius S) :
    ∃ pos : Cell → Phys, Measurable pos ∧ (∀ θ, greenProjection S (pos θ)=θ) ∧
      (∀ y∈closedBall 0 A, pos (greenProjection S y)=y) ∧
      ∀ (f : Phys → ℝ), tsupport f ⊆ closedBall 0 A → ∀ θ,
        periodizedSmear S f θ = f (pos θ) := by
  classical
  let D := closedBall (0:Phys) A
  let W := greenProjection S '' D
  obtain ⟨wm,L,lm,left,right⟩ := windowGate_lift S 0 hA fit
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

theorem physical_nested_collar (S : Lattice) {R : ℝ} (hR : 0<R) (fit : 4*R < greenInjectivityRadius S) :
    let outer := collarField S (by positivity : 0<2*R)
    let inner := collarField S hR
    (∀ θ∈greenProjection S '' closedBall 0 R, inner θ=1 ∧ outer θ=1) ∧
    (∀ θ, inner θ≠0 → outer θ=1) ∧
    (∀ θ∉greenProjection S '' closedBall 0 (4*R), outer θ=0) := by
  intro outer inner
  have h2 : 0<2*R := by positivity
  have fit1 : 2*R < greenInjectivityRadius S := by linarith
  have fit2 : 2*(2*R) < greenInjectivityRadius S := by linarith
  have p (θ : Cell) (h : θ∈greenProjection S '' closedBall 0 (2*R)) := collarField_plateau S h2 fit2 h
  refine ⟨fun θ hx => ⟨collarField_plateau S hR fit1 hx,
    p θ (image_mono (closedBall_subset_closedBall (by linarith)) hx)⟩,fun θ nz => ?_,fun θ out => ?_⟩
  · apply p
    by_contra absent
    exact nz ((collarField_spec S hR fit1).2.2 θ absent)
  · exact (collarField_spec S h2 fit2).2.2 θ (by rwa [show 2*(2*R)=4*R by ring])

/-- One radius contains the donor support and every unit mollifier collar
around the centered family's chosen primitive tile. -/
theorem exists_physical_collar_radius (Λ : Lattice) (donorRadius : ℝ) :
    ∃ R>0, donorRadius ≤ R ∧
      (∀ x∈donorPrimitiveCentres Λ, ‖x‖+1≤R) ∧
      (fromCoord Λ '' cellCube 0 ⊆ donorPrimitiveCentres Λ) ∧
      ∀ᶠ l : ℕ in atTop, ∀ hl : 1≤l, 4*R < greenInjectivityRadius (Λ.supercell l hl) := by
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0:Phys)).mp (donorPrimitiveCentres_compact Λ).isBounded
  let R := |B| + |donorRadius| + 2
  have hR : 0<R := by dsimp [R]; positivity
  refine ⟨R,hR,?_,?_,?_,?_⟩
  · dsimp [R]
    linarith [le_abs_self donorRadius,abs_nonneg B]
  · intro x hx
    have h := mem_closedBall.mp (hB hx)
    rw [dist_zero_right] at h
    dsimp [R]
    linarith [le_abs_self B,abs_nonneg donorRadius]
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨v,⟨fun i => ?_,fun i => ?_⟩,rfl⟩
    · simpa using (hv i).1.le
    · simpa using (hv i).2
  · have hr := (greenInjectivityRadius_spec Λ).1
    obtain ⟨N,hN⟩ := exists_nat_gt (4*R/greenInjectivityRadius Λ)
    filter_upwards [eventually_ge_atTop N] with l hl
    intro pos
    rw [window_supercell_injectivity]
    exact (div_lt_iff₀ hr).mp (hN.trans_le (Nat.cast_le.mpr hl))

end ThermalCrystals.PhysicalSpectator
