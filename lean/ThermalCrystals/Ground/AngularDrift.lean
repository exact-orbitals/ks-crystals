module

public import ThermalCrystals.Ground.TwoTagTailDerivative
public import ThermalCrystals.Ground.ConormalLinearModes
public import ThermalCrystals.Ground.RowSplitCoupling

/-! # The first-order radial operator on a fixed angular degree

Let `h` have angular degree `d`. The part of degree `d + 1` of the gradient of `h` determines
`∂_r h - (d / r) h`:

`∑ i, (x_i / |x|) T_{d+1} (∂_i h) = (d + 1) / (2 d + 1) (∂_r h - (d / r) h)`,

where `T_{d+1}` is the projection onto the degrees at least `d + 1` (`twoTagTail_drift`). On a
solid harmonic `H` of degree `e` this is the decomposition of `x_i H` into solid harmonics.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter MvPolynomial
namespace ThermalCrystals.Ground.ColumnRegularity

/-! ## Solid harmonics -/

theorem pderiv_mem_harmSpace_pred {d : ℕ} {p : Poly3} (hp : p ∈ harmSpace d) (i : Fin 3) :
    pderiv i p ∈ harmSpace (d - 1) := by
  obtain ⟨hh, hz⟩ := mem_harmSpace.mp hp
  exact mem_harmSpace.mpr ⟨hh.pderiv, by rw [polyLap_pderiv, hz, map_zero]⟩

/-- The part of degree `d + 1` of `X i * p`, for a solid harmonic `p` of degree `d`. -/
theorem raise_mem_harmSpace {d : ℕ} {p : Poly3} (hp : p ∈ harmSpace d) (i : Fin 3) :
    X i * p - normSqPoly * ((2 * (d : ℝ) + 1)⁻¹ • pderiv i p) ∈ harmSpace (d + 1) := by
  cases d with
  | zero =>
    rw [pderiv_eq_zero_of_isHomogeneous_zero (mem_harmSpace.mp hp).1, smul_zero, mul_zero, sub_zero]
    exact coordinate_harmonic_zero hp i
  | succ d =>
    obtain ⟨hh, hz⟩ := mem_harmSpace.mp hp
    have low : (2 * ((d + 1 : ℕ) : ℝ) + 1)⁻¹ • pderiv i p ∈ harmSpace d :=
      (harmSpace d).smul_mem _ (pderiv_mem_harmSpace_pred hp i)
    refine mem_harmSpace.mpr ⟨.sub ?_ ?_, ?_⟩
    · convert (isHomogeneous_X (R := ℝ) i).mul hh using 1
      omega
    · convert isHomogeneous_normSqPoly.mul (mem_harmSpace.mp low).1 using 1
      omega
    · rw [map_sub, polyLap_X, hz, mul_zero, zero_add, lap_radius_sq low,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have : ((4 * d + 6 : ℕ) : ℝ) * (2 * ((d + 1 : ℕ) : ℝ) + 1)⁻¹ = 2 := by
        push_cast
        field_simp
        ring
      rw [this, two_smul, two_mul, sub_self]

/-! ## One sphere -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Sphere" => sphere (0 : Phys) 1

private theorem coordinate_integrable (i : Fin 3) {W : Sphere → H} (hW : Integrable W sphMeasure) :
    Integrable (fun ω : Sphere => (ω : Phys) i • W ω) sphMeasure := by
  simpa only [peval_X] using integrable_peval_smul (X i) hW

/-- The Cartesian components of a gradient on the unit sphere. -/
private theorem gradient_split (p : Poly3) {e : ℕ} (hp : p.IsHomogeneous e) (ω : Sphere)
    (G : Fin 3 → H) :
    ∑ i, peval (pderiv i p) ω • G i = ((e : ℝ) * peval p ω) • ∑ i, (ω : Phys) i • G i +
      ∑ j, peval (angL j p) ω • ((ω : Phys) (angPairA j) • G (angPairB j) -
        (ω : Phys) (angPairB j) • G (angPairA j)) := by
  have unit : (ω : Phys) 0 ^ 2 + (ω : Phys) 1 ^ 2 + (ω : Phys) 2 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (ω : Phys)
    rw [norm_eq_of_mem_sphere ω, Fin.sum_univ_three] at this
    linarith
  have euler := congrArg (fun q => peval q (ω : Phys)) (euler_three hp)
  simp only [peval_add, peval_mul, peval_X, peval_natCast] at euler
  rw [← euler]
  simp only [Fin.sum_univ_three, angL, angMom, angPairA, angPairB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, peval_sub, peval_mul, peval_X]
  match_scalars
  · linear_combination -peval (pderiv 0 p) (ω : Phys) * unit
  · linear_combination -peval (pderiv 1 p) (ω : Phys) * unit
  · linear_combination -peval (pderiv 2 p) (ω : Phys) * unit

/-- The integrals of the gradient of a solid harmonic against the gradient of a function. -/
private theorem integral_gradient (k : SphIdx) {r : ℝ} (hr : 0 < r) {F : Sphere → H}
    {G : Fin 3 → Sphere → H} (hF : Integrable F sphMeasure) (hG : ∀ i, Integrable (G i) sphMeasure)
    (hR : Integrable (fun ω : Sphere => ∑ i, (ω : Phys) i • G i ω) sphMeasure)
    (hS : ∀ j, Integrable (fun ω : Sphere => (ω : Phys) (angPairA j) • G (angPairB j) ω -
      (ω : Phys) (angPairB j) • G (angPairA j) ω) sphMeasure)
    (rot : ∀ j, ∫ ω : Sphere, peval (angL j (angL j (Ypoly k))) ω • F ω ∂sphMeasure =
      -(r • ∫ ω : Sphere, peval (angL j (Ypoly k)) ω • ((ω : Phys) (angPairA j) • G (angPairB j) ω -
        (ω : Phys) (angPairB j) • G (angPairA j) ω) ∂sphMeasure)) :
    ∑ i, ∫ ω : Sphere, peval (pderiv i (Ypoly k)) ω • G i ω ∂sphMeasure =
      (k.1 : ℝ) • ∫ ω : Sphere, Yk k ω • ∑ i, (ω : Phys) i • G i ω ∂sphMeasure +
        (((k.1 : ℝ) * (k.1 + 1)) / r) • ∫ ω : Sphere, Yk k ω • F ω ∂sphMeasure := by
  have hP := (mem_harmSpace.mp (sphHarmPoly_mem k.1 k.2)).1
  rw [← sum_integral_angL_smul k hr hF rot, ← integral_smul,
    ← integral_finsetSum _ fun i _ => integrable_peval_smul _ (hG i),
    ← integral_finsetSum _ fun j _ => integrable_peval_smul _ (hS j)]
  refine (integral_congr_ae (.of_forall fun ω => ?_)).trans
    (integral_add (f := fun ω : Sphere => (k.1 : ℝ) • Yk k ω • ∑ i, (ω : Phys) i • G i ω)
      ((integrable_Yk_smul k hR).smul (k.1 : ℝ))
      (integrable_finsetSum _ fun j _ => integrable_peval_smul _ (hS j)))
  simp only [smul_smul]
  exact gradient_split (Ypoly k) hP ω fun i => G i ω

private theorem integral_smul_sub {u v : Sphere → H} (hu : Integrable u sphMeasure)
    (hv : Integrable v sphMeasure) (a b : ℝ) :
    a • ((∫ ω, u ω ∂sphMeasure) - b • ∫ ω, v ω ∂sphMeasure) =
      ∫ ω, a • (u ω - b • v ω) ∂sphMeasure := by
  rw [integral_smul, integral_sub (g := fun ω => b • v ω) hu (hv.smul b), integral_smul]

/-- The identity on one sphere, against one spherical harmonic. -/
private theorem sphere_drift (d : ℕ) (k : SphIdx) {r : ℝ} (hr : 0 < r) {F : Sphere → H}
    {G T : Fin 3 → Sphere → H} (hF : Integrable F sphMeasure)
    (hG : ∀ i, Integrable (G i) sphMeasure) (hT : ∀ i, Integrable (T i) sphMeasure)
    (rot : ∀ j, ∫ ω : Sphere, peval (angL j (angL j (Ypoly k))) ω • F ω ∂sphMeasure =
      -(r • ∫ ω : Sphere, peval (angL j (Ypoly k)) ω • ((ω : Phys) (angPairA j) • G (angPairB j) ω -
        (ω : Phys) (angPairB j) • G (angPairA j) ω) ∂sphMeasure))
    (tail : ∀ i (l : SphIdx), ∫ ω : Sphere, Yk l ω • T i ω ∂sphMeasure =
      (if l.1 < d + 1 then (0:ℝ) else 1) • ∫ ω : Sphere, Yk l ω • G i ω ∂sphMeasure)
    (radial : k.1 ≠ d → ∫ ω : Sphere, Yk k ω • ∑ i, (ω : Phys) i • G i ω ∂sphMeasure = 0)
    (value : k.1 ≠ d → ∫ ω : Sphere, Yk k ω • F ω ∂sphMeasure = 0) :
    ∫ ω : Sphere, Yk k ω • ∑ i, (ω : Phys) i • T i ω ∂sphMeasure =
      (((d : ℝ) + 1) / (2 * d + 1)) •
        ((∫ ω : Sphere, Yk k ω • ∑ i, (ω : Phys) i • G i ω ∂sphMeasure) -
          (d / r) • ∫ ω : Sphere, Yk k ω • F ω ∂sphMeasure) := by
  set A := ∫ ω : Sphere, Yk k ω • ∑ i, (ω : Phys) i • G i ω ∂sphMeasure with hA
  set B := ∫ ω : Sphere, Yk k ω • F ω ∂sphMeasure with hB
  have hP := sphHarmPoly_mem k.1 k.2
  set c : ℝ := (2 * (k.1 : ℝ) + 1)⁻¹ with hc
  let lo (i : Fin 3) : Poly3 := c • pderiv i (Ypoly k)
  let hi (i : Fin 3) : Poly3 := X i * Ypoly k - normSqPoly * lo i
  have low (i) : lo i ∈ harmSpace (k.1 - 1) :=
    (harmSpace _).smul_mem _ (pderiv_mem_harmSpace_pred hP i)
  have high (i) : hi i ∈ harmSpace (k.1 + 1) := raise_mem_harmSpace hP i
  -- a coordinate times a harmonic on the sphere
  have split (W : Fin 3 → Sphere → H) (hW : ∀ i, Integrable (W i) sphMeasure) :
      ∫ ω : Sphere, Yk k ω • ∑ i, (ω : Phys) i • W i ω ∂sphMeasure =
        (∑ i, ∫ ω : Sphere, peval (hi i) ω • W i ω ∂sphMeasure) +
          ∑ i, ∫ ω : Sphere, peval (lo i) ω • W i ω ∂sphMeasure := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∫ ω : Sphere, ∑ i, Yk k ω • (ω : Phys) i • W i ω ∂sphMeasure := by
          simp only [Finset.smul_sum]
      _ = ∑ i, ∫ ω : Sphere, Yk k ω • (ω : Phys) i • W i ω ∂sphMeasure :=
          integral_finsetSum _ fun i _ => integrable_Yk_smul k (coordinate_integrable i (hW i))
      _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [← integral_add (integrable_peval_smul _ (hW i)) (integrable_peval_smul _ (hW i))]
          refine integral_congr_ae (.of_forall fun ω => ?_)
          change Yk k ω • (ω : Phys) i • W i ω = peval (hi i) ω • W i ω + peval (lo i) ω • W i ω
          rw [← add_smul, peval_sub, peval_mul, peval_mul, peval_X, peval_normSqPoly_sphere, one_mul,
            sub_add_cancel, smul_smul, mul_comm]
          rfl
  have transfer {m : ℕ} {p : Fin 3 → Poly3} (hp : ∀ i, p i ∈ harmSpace m) :
      ∑ i, ∫ ω : Sphere, peval (p i) ω • T i ω ∂sphMeasure =
        (if m < d + 1 then (0:ℝ) else 1) •
          ∑ i, ∫ ω : Sphere, peval (p i) ω • G i ω ∂sphMeasure := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      harmonic_test_transfer (hp i) _ (hT i) (hG i) fun l => tail i ⟨m, l⟩
  set D := ∑ i, ∫ ω : Sphere, peval (lo i) ω • G i ω ∂sphMeasure with hD
  have eD : D = c • ((k.1 : ℝ) • A + (((k.1 : ℝ) * (k.1 + 1)) / r) • B) := by
    rw [hA, hB, ← integral_gradient k hr hF hG (integrable_finsetSum _ fun i _ =>
        coordinate_integrable i (hG i))
      (fun j => (coordinate_integrable _ (hG _)).sub (coordinate_integrable _ (hG _))) rot,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    change peval (c • _) _ • _ = c • _
    rw [peval_smul_poly, mul_smul]
  have eA := split G hG
  rw [← hA, ← hD] at eA
  rw [split T hT, transfer high, transfer low, ← hD, ← sub_eq_of_eq_add eA]
  by_cases h : k.1 = d
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), eD, hc, h]
    have : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
    match_scalars <;> field_simp <;> ring
  · rw [eD, radial h, value h]
    simp

/-! ## Columns in one tag -/

variable [TopologicalSpace.SeparableSpace H]

private theorem slices (u : LiftRegularity.Column 3 H) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0),
      Integrable (fun ω : Sphere => u (r • (ω : Phys))) sphMeasure :=
  (ae_memLp_sphereSlice (Lp.stronglyMeasurable u)
    ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))).mono
      fun _ h => integrable_of_memLp_sphere h

private theorem memLp_div_norm {h : LiftRegularity.Column 3 H}
    {g : Fin 3 → LiftRegularity.Column 3 H}
    (weak : HasHilbertWeakGradient h (fun j => g j)) :
    MemLp (fun x : Phys => ‖x‖⁻¹ • h x) 2 volume := by
  have := hardy_hilbert_integrable 0 (Lp.memLp h) (fun j => Lp.memLp (g j)) weak
  refine (memLp_two_iff_integrable_sq_norm (measurable_norm.inv.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable h))).mpr (this.congr (.of_forall fun x => ?_))
  change ‖h x‖ ^ 2 / ‖x - 0‖ ^ 2 = ‖‖x‖⁻¹ • h x‖ ^ 2
  rw [norm_smul, norm_inv, norm_norm, sub_zero, mul_pow, inv_pow, div_eq_inv_mul]

theorem angularProj_eq_self {d : ℕ} {u : LiftRegularity.Column 3 H} (low : angularTail d u = u)
    (high : angularTail (d + 1) u = 0) : angularProj d u = u := by
  have sum : angularTail (d + 1) u = angularTail d u - angularProj d u := by
    simp only [angularTail, Finset.sum_range_succ, sub_apply,
      add_apply]
    abel
  rw [high, low] at sum
  exact (sub_eq_zero.mp sum.symm).symm

/-- **The first-order radial operator on the degree `d`**, for a column in one tag. -/
theorem angularTail_drift (d : ℕ) {h : LiftRegularity.Column 3 H}
    {g : Fin 3 → LiftRegularity.Column 3 H} (weak : HasHilbertWeakGradient h (fun j => g j))
    (pure : angularProj d h = h) : ∀ᵐ x ∂(volume : Measure Phys),
      ∑ i, (x i / ‖x‖) • angularTail (d + 1) (g i) x = (((d : ℝ) + 1) / (2 * d + 1)) •
        ((∑ i, (x i / ‖x‖) • g i x) - (d / ‖x‖) • h x) := by
  have mh := memLp_div_norm weak
  have mL : MemLp (radialGradientField fun i => angularTail (d + 1) (g i)) 2 volume :=
    radialGradientField_memLp fun i => Lp.memLp _
  have mR : MemLp (fun x : Phys => (((d : ℝ) + 1) / (2 * d + 1)) •
      (radialGradientField (fun i => g i) x - (d : ℝ) • ‖x‖⁻¹ • h x)) 2 volume :=
    ((radialGradientField_memLp fun i => Lp.memLp (g i)).sub (mh.const_smul (d : ℝ))).const_smul _
  have same : mL.toLp _ = mR.toLp _ := by
    refine eq_of_angCoeff fun k => ?_
    have value : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0), k.1 ≠ d → angCoeff k h r = 0 := by
      have := angCoeff_angularProj k d h
      rw [pure] at this
      filter_upwards [this] with r hr hk
      exact hr.trans (smul_eq_zero_of_left (ite_eq_right hk) _)
    have radial : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0), k.1 ≠ d →
        angCoeff k (radialGradientField fun i => g i) r = 0 := by
      by_cases hk : k.1 = d
      · exact .of_forall fun r h => absurd hk h
      · have := radialCoefficient_transfer k 0 (Lp.memLp h) (Lp.memLp h) (fun j => Lp.memLp (g j))
          (fun j => Lp.memLp (g j)) weak weak
          (value.mono fun r hr => (hr hk).trans (zero_smul ℝ _).symm)
        exact this.mono fun r hr _ => hr.trans (zero_smul ℝ _)
    have hP := (mem_harmSpace.mp (sphHarmPoly_mem k.1 k.2)).1
    filter_upwards [angCoeff_congr k mL.coeFn_toLp, angCoeff_congr k mR.coeFn_toLp, value, radial,
      slices h, ae_all_iff.mpr fun i => slices (g i),
      ae_all_iff.mpr fun i => slices (angularTail (d + 1) (g i)),
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun l => angCoeff_angularTail l (d + 1) (g i),
      ae_all_iff.mpr fun j => rotationCoefficient_ibp (P := angL j (Ypoly k))
        (isHomogeneous_angMom _ _ hP) (Lp.memLp h) (fun i => Lp.memLp (g i)) weak j,
      ae_restrict_mem measurableSet_Ioi]
      with r eL eR value radial sh sg st tail rot (hr : 0 < r)
    have unit (ω : Sphere) : ‖r • (ω : Phys)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere ω, mul_one]
    have coordinate (i : Fin 3) (ω : Sphere) : (r • (ω : Phys)) i / ‖r • (ω : Phys)‖ =
        (ω : Phys) i := by
      rw [unit]
      exact mul_div_cancel_left₀ _ hr.ne'
    have field (W : Fin 3 → Phys → H) : angCoeff k (radialGradientField W) r =
        ∫ ω : Sphere, Yk k ω • ∑ i, (ω : Phys) i • W i (r • (ω : Phys)) ∂sphMeasure := by
      simp only [angCoeff, radialGradientField, coordinate]
    have main := sphere_drift d k hr sh sg st (fun j => ?_) (fun i l => tail i l)
      (fun hk => (field _).symm.trans (radial hk)) value
    · rw [eL, field, main, eR]
      have sum : Integrable (fun ω : Sphere => ∑ i, (ω : Phys) i • g i (r • (ω : Phys)))
          sphMeasure := integrable_finsetSum _ fun i _ => coordinate_integrable i (sg i)
      rw [integral_smul_sub (integrable_Yk_smul k sum) (integrable_Yk_smul k sh)]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [radialGradientField, coordinate]
      simp only [unit, smul_sub, div_eq_mul_inv (d : ℝ), mul_smul, smul_comm (Yk k ω)]
    · rw [rot j]
      simp only [rotationGradientField, coordinate]
  filter_upwards [mL.coeFn_toLp, mR.coeFn_toLp] with x h₁ h₂
  rw [same, h₂] at h₁
  rw [div_eq_mul_inv (d : ℝ), mul_smul]
  exact h₁.symm

end ThermalCrystals.Ground.ColumnRegularity

namespace ThermalCrystals.Ground.LiftRegularity
open ColumnRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- A combination of columns, read almost everywhere. -/
private theorem combination_ae {u v : Fin 3 → Column 3 H} {w : Column 3 H} (a : Fin 3 → ℝ) (b c : ℝ)
    (eq : ∑ i, a i • u i = c • ((∑ i, a i • v i) - b • w)) :
    ∀ᵐ y ∂(volume : Measure Phys), ∑ i, a i • u i y = c • ((∑ i, a i • v i y) - b • w y) := by
  have sum (u : Fin 3 → Column 3 H) : ∀ᵐ y ∂(volume : Measure Phys),
      (∑ i, a i • u i : Column 3 H) y = ∑ i, a i • u i y := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i => a i • u i,
      ae_all_iff.mpr fun i => Lp.coeFn_smul (a i) (u i)] with y h₁ h₂
    rw [h₁]
    exact Finset.sum_congr rfl fun i _ => h₂ i
  filter_upwards [sum u, sum v, Lp.coeFn_smul c ((∑ i, a i • v i) - b • w),
    Lp.coeFn_sub (∑ i, a i • v i) (b • w), Lp.coeFn_smul b w] with y h₁ h₂ h₃ h₄ h₅
  rw [← h₁, eq, h₃, Pi.smul_apply, h₄, Pi.sub_apply, h₂, h₅]
  rfl

/-- **The first-order radial operator on the degree `d` of the first tag.** -/
theorem twoTagTail_drift (d : ℕ) {h : Column 6 H} {g : Fin 3 → Column 6 H}
    (deriv : ∀ i, HasCoordinateDerivative (letterX i) h (g i)) (low : twoTagTail d h = h)
    (high : twoTagTail (d + 1) h = 0) : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      ∑ i, (tagX z i / ‖tagX z‖) • twoTagTail (d + 1) (g i) z = (((d : ℝ) + 1) / (2 * d + 1)) •
        ((∑ i, (tagX z i / ‖tagX z‖) • g i z) - (d / ‖tagX z‖) • h z) := by
  have weak (i) : HasCoordinateDerivative i (tagCurry H h) (tagCurry H (g i)) :=
    (((tagCurry H).continuous.tendsto _).comp (deriv i)).congr fun t =>
      tagCurry_coordinateDifference_letterX i t h
  have pure : angularProj d (tagCurry H h) = tagCurry H h :=
    angularProj_eq_self ((tagCurry_twoTagTail d h).symm.trans (congrArg _ low))
      ((tagCurry_twoTagTail (d + 1) h).symm.trans ((congrArg _ high).trans (map_zero _)))
  have key := angularTail_drift d (hasHilbertWeakGradientN_of_coordinateDerivative weak) pure
  have coordinate (i) (w : Column 6 H) : AEStronglyMeasurable
      (fun z : Euclid 6 => (tagX z i / ‖tagX z‖) • w z) volume :=
    ((((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).continuous.comp tagX.continuous).measurable.div
      tagX.continuous.norm.measurable).aestronglyMeasurable).smul (Lp.aestronglyMeasurable w)
  refine ae_eq_of_ae_slices (Finset.aestronglyMeasurable_fun_sum _ fun i _ => coordinate i _)
    (((Finset.aestronglyMeasurable_fun_sum _ fun i _ => coordinate i _).sub
      (((measurable_const.div tagX.continuous.norm.measurable).aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable h))).const_smul _) ?_
  filter_upwards [key, ae_all_iff.mpr fun i => tagCurry_ae_eq_slice (g i),
    ae_all_iff.mpr fun i => tagCurry_ae_eq_slice (twoTagTail (d + 1) (g i)),
    tagCurry_ae_eq_slice h] with x key sg st sh
  simp only [← tagCurry_twoTagTail] at key
  filter_upwards [combination_ae _ _ _ key, ae_all_iff.mpr sg, ae_all_iff.mpr st, sh]
    with y key sg st sh
  simp only [tagX_jointTagCoords_symm, ← sg, ← st, ← sh]
  exact key

end ThermalCrystals.Ground.LiftRegularity
