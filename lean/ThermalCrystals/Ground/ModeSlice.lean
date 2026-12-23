module

public import ThermalCrystals.Ground.ModeRegularity
public import ThermalCrystals.Ground.TwoTagTailSlice

/-! # The angular coefficients of the source of one degree -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

attribute [local instance] InnerProductSpace.complexToReal

section Sphere

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {k : SphIdx} {u v : Phys → H} {r : ℝ}

/-- The angular coefficient depends only on the values on the sphere. -/
theorem angCoeff_congr_sphere
    (h : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, u (r • (ω : Phys)) = v (r • (ω : Phys))) :
    angCoeff k u r = angCoeff k v r :=
  integral_congr_ae (h.mono fun ω h => congrArg (Yk k ω • ·) h)

theorem angCoeff_sub
    (hu : Integrable (fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys))) sphMeasure)
    (hv : Integrable (fun ω : sphere (0 : Phys) 1 => v (r • (ω : Phys))) sphMeasure) :
    angCoeff k (fun x => u x - v x) r = angCoeff k u r - angCoeff k v r := by
  simp only [angCoeff, smul_sub]
  exact integral_sub (integrable_Yk_smul k hu) (integrable_Yk_smul k hv)

/-- The angular coefficients commute with bounded operators. -/
theorem angCoeff_map (A : H →L[ℝ] V)
    (hu : Integrable (fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys))) sphMeasure) :
    angCoeff k (fun x => A (u x)) r = A (angCoeff k u r) := by
  simp only [angCoeff, ← map_smul]
  exact A.integral_comp_comm (integrable_Yk_smul k hu)

/-- A radial factor passes through the angular coefficients. -/
theorem angCoeff_radial (η : ℝ → ℝ) (hr : 0 ≤ r) :
    angCoeff k (fun x => η ‖x‖ • u x) r = η r • angCoeff k u r := by
  simp only [angCoeff, ← integral_smul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have : ‖r • (ω : Phys)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere ω, mul_one]
  simp only [this]
  exact smul_comm _ _ _

theorem integrable_sphere_apply {B : Phys → H →L[ℂ] H}
    (hB : Continuous fun ω : sphere (0 : Phys) 1 => B (r • (ω : Phys)))
    (hu : Integrable (fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys))) sphMeasure) :
    Integrable (fun ω : sphere (0 : Phys) 1 => B (r • (ω : Phys)) (u (r • (ω : Phys))))
      sphMeasure := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hB.continuousOn
  refine (hu.norm.const_mul C).mono' ((ContinuousLinearMap.id ℂ (H →L[ℂ] H)).aestronglyMeasurable_comp₂
    hB.aestronglyMeasurable hu.aestronglyMeasurable) (.of_forall fun ω => ?_)
  exact ((B _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC ω (mem_univ _)) (norm_nonneg _))

/-- The coefficient of a gauged and masked source `D` that has the coefficient of `E`, where the
mask takes `E` to minus the image of `b`. -/
theorem angCoeff_gauged_source (κ : ℝ) (T : H →L[ℝ] H) {D E b : Phys → H} (hr : 0 ≤ r)
    (hD : Integrable (fun ω : sphere (0 : Phys) 1 => D (r • (ω : Phys))) sphMeasure)
    (hE : Integrable (fun ω : sphere (0 : Phys) 1 => E (r • (ω : Phys))) sphMeasure)
    (hb : Integrable (fun ω : sphere (0 : Phys) 1 => b (r • (ω : Phys))) sphMeasure)
    (eq : angCoeff k D r = angCoeff k E r)
    (same : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      T (E (r • (ω : Phys))) = -T (b (r • (ω : Phys)))) :
    angCoeff k (fun x => Real.exp (κ * ‖x‖) • T (D x)) r =
      -Real.exp (κ * r) • T (angCoeff k b r) := by
  refine (angCoeff_radial (fun t => Real.exp (κ * t)) hr).trans ?_
  rw [angCoeff_map T hD, eq, ← angCoeff_map T hE,
    angCoeff_congr_sphere (v := fun x => (-T) (b x)) same, angCoeff_map (-T) hb,
    _root_.neg_apply, smul_neg, neg_smul]

end Sphere

section System

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ}
  {ρ c M κ ζ Z : ℝ} {w : energyGraph 6 I}

/-- A function of both tags with the second tag at `y`. -/
def tagSliceAt (f : Euclid 6 → H) (y : Phys) (x : Phys) : H := f (jointTagCoords.symm (x, y))

/-- The regular source without the potential on the axis of the first tag. -/
def TwoTagSystem.increment (S : TwoTagSystem I N K L R ρ ρ c M κ ζ Z w) (z : Euclid 6) : H :=
  S.regularField z (energyValue I w z) - S.regularField (axisPoint z) (energyValue I w z)

theorem TwoTagSystem.increment_eq (S : TwoTagSystem I N K L R ρ ρ c M κ ζ Z w)
    {P : Euclid 6 → H →L[ℝ] H} (field : ∀ z, S.regularField z = P z) {z : Euclid 6} {v : H}
    (value : energyValue I w z = v) : S.increment z = P z v - P (axisPoint z) v := by
  rw [TwoTagSystem.increment, field, field, value]

/-- The coefficient of `m - A h`, where `m` is the part of one degree of `f` and `h` that of the
column `u`. -/
private theorem coefficient_algebra {k : SphIdx} {r : ℝ} {m f u h : Phys → H} (A : H →L[ℝ] H)
    (hm : Integrable (fun ω : sphere (0 : Phys) 1 => m (r • (ω : Phys))) sphMeasure)
    (hh : Integrable (fun ω : sphere (0 : Phys) 1 => h (r • (ω : Phys))) sphMeasure)
    (hf : Integrable (fun ω : sphere (0 : Phys) 1 => f (r • (ω : Phys))) sphMeasure)
    (hu : Integrable (fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys))) sphMeasure)
    (eq : angCoeff k m r = angCoeff k f r) (eq' : angCoeff k h r = angCoeff k u r) :
    angCoeff k (fun x => m x - A (h x)) r = angCoeff k (fun x => f x - A (u x)) r := by
  rw [angCoeff_sub hm (A.integrable_comp hh), angCoeff_sub hf (A.integrable_comp hu),
    angCoeff_map A hh, angCoeff_map A hu, eq, eq']

/-- The points of a sphere of the first tag, with the second tag at `y`. -/
theorem sphere_punctured {r : ℝ} {y : Phys} (hr : 0 < r) (hr' : r < ρ) (hy : ‖y‖ < ρ)
    (ω : sphere (0 : Phys) 1) : jointTagCoords.symm (r • (ω : Phys), y) ∈ punctured ρ ρ := by
  have size : ‖r • (ω : Phys)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere ω, mul_one]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rwa [tagX_jointTagCoords_symm, size]
  · rwa [tagY_jointTagCoords_symm]
  · rw [mem_ofPred_eq, tagX_jointTagCoords_symm, ← norm_pos_iff, size]
    exact hr

theorem radius_pos : ∀ᵐ p ∂radiusMeasure, 0 < p.1 := by
  have := (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ))))
  exact Measure.quasiMeasurePreserving_fst.ae this

/-- The coefficients of the part of degree `d` of `f - A u`, for an operator `A` that depends only
on the second tag. -/
private theorem slice_core (d : ℕ) (a : Fin (2 * d + 1)) {u v : Column 6 H} {f h : Euclid 6 → H}
    (A : Phys → H →L[ℝ] H)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ ρ → v z = f z)
    (value : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      h z = twoTagTail d u z - twoTagTail (d + 1) u z) :
    ∀ᵐ p ∂radiusMeasure, p.1 < ρ → ‖p.2‖ < ρ →
      let F := fun x => twoTagTail d v (jointTagCoords.symm (x, p.2)) -
        twoTagTail (d + 1) v (jointTagCoords.symm (x, p.2)) -
          A p.2 (h (jointTagCoords.symm (x, p.2)))
      let G := fun x => f (jointTagCoords.symm (x, p.2)) - A p.2 (u (jointTagCoords.symm (x, p.2)))
      Integrable (fun ω : sphere (0 : Phys) 1 => F (p.1 • (ω : Phys))) sphMeasure ∧
      Integrable (fun ω : sphere (0 : Phys) 1 => G (p.1 • (ω : Phys))) sphMeasure ∧
      angCoeff ⟨d, a⟩ F p.1 = angCoeff ⟨d, a⟩ G p.1 := by
  filter_upwards [radius_pos, sphere_integrable (twoTagTail d v),
    sphere_integrable (twoTagTail (d + 1) v), sphere_integrable (twoTagTail d u),
    sphere_integrable (twoTagTail (d + 1) u), sphere_integrable u, sphere_integrable v,
    ae_spheres same, ae_spheres value, angCoeff_mode_slice d ⟨d, a⟩ u,
    angCoeff_mode_slice d ⟨d, a⟩ v] with p pos i₁ i₂ i₃ i₄ iu iv eq₁ eq₂ c₁ c₂ hr hy
  have eqf : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      v (jointTagCoords.symm (p.1 • (ω : Phys), p.2)) =
        f (jointTagCoords.symm (p.1 • (ω : Phys), p.2)) :=
    eq₁.mono fun ω h => h (sphere_punctured pos hr hy ω)
  have jf := iv.congr eqf
  have jh := (i₃.sub i₄).congr (eq₂.mono fun ω h => h.symm)
  refine ⟨(i₁.sub i₂).sub ((A p.2).integrable_comp jh), jf.sub ((A p.2).integrable_comp iu), ?_⟩
  refine coefficient_algebra (m := fun x => twoTagTail d v (jointTagCoords.symm (x, p.2)) -
    twoTagTail (d + 1) v (jointTagCoords.symm (x, p.2))) (A p.2) (i₁.sub i₂) jh jf iu ?_ ?_
  · rw [c₂, ite_eq_left rfl]
    exact angCoeff_congr_sphere eqf
  · refine (angCoeff_congr_sphere (v := fun x => twoTagTail d u (jointTagCoords.symm (x, p.2)) -
      twoTagTail (d + 1) u (jointTagCoords.symm (x, p.2))) eq₂).trans ?_
    rw [c₁, ite_eq_left rfl]

private theorem slice_eq (d : ℕ) (a : Fin (2 * d + 1)) {u v : Column 6 H} {f h P D : Euclid 6 → H}
    (A : Phys → H →L[ℝ] H)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ ρ → v z = f z)
    (value : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      h z = twoTagTail d u z - twoTagTail (d + 1) u z)
    (hP : ∀ z, P z = twoTagTail d v z - twoTagTail (d + 1) v z - A (tagY z) (h z))
    (hD : ∀ z, D z = f z - A (tagY z) (u z)) :
    ∀ᵐ p ∂radiusMeasure, p.1 < ρ → ‖p.2‖ < ρ →
      Integrable (fun ω : sphere (0 : Phys) 1 => tagSliceAt P p.2 (p.1 • (ω : Phys))) sphMeasure ∧
      Integrable (fun ω : sphere (0 : Phys) 1 => tagSliceAt D p.2 (p.1 • (ω : Phys))) sphMeasure ∧
      angCoeff ⟨d, a⟩ (tagSliceAt P p.2) p.1 = angCoeff ⟨d, a⟩ (tagSliceAt D p.2) p.1 := by
  have left (y : Phys) : tagSliceAt P y = fun x => twoTagTail d v (jointTagCoords.symm (x, y)) -
      twoTagTail (d + 1) v (jointTagCoords.symm (x, y)) - A y (h (jointTagCoords.symm (x, y))) :=
    funext fun x => by rw [tagSliceAt, hP, tagY_jointTagCoords_symm]
  have right (y : Phys) : tagSliceAt D y = fun x => f (jointTagCoords.symm (x, y)) -
      A y (u (jointTagCoords.symm (x, y))) :=
    funext fun x => by rw [tagSliceAt, hD, tagY_jointTagCoords_symm]
  filter_upwards [slice_core d a A same value] with p h hr hy
  rw [left, right]
  exact h hr hy

/-- **The coefficient of the source of one degree** is the coefficient of the increment of the
regular potential from the axis times the column. -/
theorem TwoTagSystem.forcing_coeff (S : TwoTagSystem I N K L R ρ ρ c M κ ζ Z w) (d : ℕ)
    (a : Fin (2 * d + 1)) : ∀ᵐ p ∂radiusMeasure, p.1 < ρ → ‖p.2‖ < ρ →
      Integrable (fun ω : sphere (0 : Phys) 1 => tagSliceAt (S.forcing d) p.2 (p.1 • (ω : Phys)))
        sphMeasure ∧
      Integrable (fun ω : sphere (0 : Phys) 1 => tagSliceAt S.increment p.2 (p.1 • (ω : Phys)))
        sphMeasure ∧
      angCoeff ⟨d, a⟩ (tagSliceAt (S.forcing d) p.2) p.1 =
        angCoeff ⟨d, a⟩ (tagSliceAt S.increment p.2) p.1 :=
  slice_eq d a (fun y => S.regularField (jointTagCoords.symm (0, y)))
    (columnOn_eq S.regular_squareBound (isOpen_punctured ρ ρ).measurableSet) (modeEnergy_ae d w)
    (fun _ => rfl) (fun _ => rfl)

/-- The coefficients of the gauged and masked source, when the mask `T` takes the increment of the
regular potential to minus the operator `B`. -/
theorem TwoTagSystem.gauged_forcing_coeff (S : TwoTagSystem I N K L R ρ ρ c M κ ζ Z w) (d : ℕ)
    (a : Fin (2 * d + 1)) (μ : ℝ) (T : H →L[ℝ] H) (B : Phys → Phys → H →L[ℂ] H)
    (h : Phys × Phys → H) (u : Column 6 H)
    (cont : ∀ y, ‖y‖ < ρ → ContinuousOn (fun x => B x y) (ball 0 ρ))
    (column : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ ρ → u z = h (jointTagCoords z))
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ ρ →
      T (S.increment z) = -T (B (tagX z) (tagY z) (h (jointTagCoords z)))) :
    ∀ᵐ p ∂radiusMeasure, p.1 < ρ → ‖p.2‖ < ρ →
      angCoeff ⟨d, a⟩ (tagSliceAt (fun z => gauge μ z • T (S.forcing d z)) p.2) p.1 =
        -Real.exp (μ * p.1) • T (angCoeff ⟨d, a⟩ (fun x => B x p.2 (h (x, p.2))) p.1) := by
  filter_upwards [S.forcing_coeff d a, radius_pos, ae_spheres same, ae_spheres column,
    sphere_integrable u] with p coeff pos inc col iu hr hy
  obtain ⟨iD, iE, eq⟩ := coeff hr hy
  have mem (ω : sphere (0 : Phys) 1) :
      jointTagCoords.symm (p.1 • (ω : Phys), p.2) ∈ tagBall ρ ρ :=
    (sphere_punctured pos hr hy ω).1
  have near (ω : sphere (0 : Phys) 1) : p.1 • (ω : Phys) ∈ ball (0 : Phys) ρ := by
    have h := (mem ω).1
    rwa [tagX_jointTagCoords_symm, ← mem_ball_zero_iff] at h
  have iu' : Integrable (fun ω : sphere (0 : Phys) 1 => h (p.1 • (ω : Phys), p.2)) sphMeasure :=
    iu.congr (col.mono fun ω h' => (h' (mem ω)).trans
      (congrArg _ (jointTagCoords.apply_symm_apply _)))
  have cont' : Continuous fun ω : sphere (0 : Phys) 1 => B (p.1 • (ω : Phys)) p.2 :=
    (cont p.2 hy).comp_continuous (by fun_prop) near
  have slice : tagSliceAt (fun z => gauge μ z • T (S.forcing d z)) p.2 =
      fun x => Real.exp (μ * ‖x‖) • T (tagSliceAt (S.forcing d) p.2 x) :=
    funext fun x => by
      rw [tagSliceAt, gauge, tagX_jointTagCoords_symm]
      rfl
  rw [slice]
  refine angCoeff_gauged_source μ T pos.le iD iE
    (integrable_sphere_apply (B := fun x => B x p.2) (u := fun x => h (x, p.2)) cont' iu') eq (inc.mono fun ω h' => ?_)
  have key := h' (mem ω)
  rw [tagX_jointTagCoords_symm, tagY_jointTagCoords_symm,
    jointTagCoords.apply_symm_apply] at key
  exact key

/-- The coefficients of the part of degree `d` of the masked column in the cusp gauge. -/
theorem modeColumn_coeff (T : H →L[ℝ] H) (d : ℕ) (a : Fin (2 * d + 1)) (Z : ℝ) (u : Column 6 H)
    {h : Phys × Phys → H}
    (column : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ ρ → u z = h (jointTagCoords z)) :
    ∀ᵐ p ∂radiusMeasure, p.1 < ρ → ‖p.2‖ < ρ →
      angCoeff ⟨d, a⟩ (tagSliceAt (modeColumn T d Z u) p.2) p.1 =
        Real.exp (Z / (d + 1) * p.1) • T (angCoeff ⟨d, a⟩ (fun x => h (x, p.2)) p.1) := by
  filter_upwards [radius_pos, sphere_integrable (twoTagTail d u),
    sphere_integrable (twoTagTail (d + 1) u), angCoeff_mode_slice d ⟨d, a⟩ u, ae_spheres column]
    with p pos i₁ i₂ coeff col hr hy
  have slice : tagSliceAt (modeColumn T d Z u) p.2 = fun x => Real.exp (Z / (d + 1) * ‖x‖) •
      T (twoTagTail d u (jointTagCoords.symm (x, p.2)) -
        twoTagTail (d + 1) u (jointTagCoords.symm (x, p.2))) :=
    funext fun x => by
      rw [tagSliceAt, modeColumn, gauge, tagX_jointTagCoords_symm, map_sub]
      rfl
  rw [slice]
  refine (angCoeff_radial (fun t => Real.exp (Z / (d + 1) * t)) pos.le).trans ?_
  rw [angCoeff_map (u := fun x => twoTagTail d u (jointTagCoords.symm (x, p.2)) -
    twoTagTail (d + 1) u (jointTagCoords.symm (x, p.2))) T (i₁.sub i₂), coeff, ite_eq_left rfl]
  refine congrArg _ (congrArg T (angCoeff_congr_sphere (col.mono fun ω h' => ?_)))
  exact (h' (sphere_punctured pos hr hy ω).1).trans
    (congrArg _ (jointTagCoords.apply_symm_apply _))

end System

end ThermalCrystals.Ground.LiftRegularity
