module

public import ThermalCrystals.Ground.AngularGradientProjection
public import ThermalCrystals.Ground.OneHoleJetLiftLocalTailLaw
public import ThermalCrystals.Ground.ConormalLinearCoefficients

/-! # Coordinate multiplication between successive angular tails

Multiplication by a coordinate changes the angular degree by at most one. The degrees at least
`k + 1` of the product `xᵢ u` therefore depend only on the degrees at least `k` of `u`, and the
product of `xᵢ` with a column of degrees at least `k + 1` has degrees at least `k`. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnRegularity
attribute [local instance] InnerProductSpace.complexToReal

/-- The cutoff multiplied by a coordinate. -/
def oneHoleCoordCut (χ : Cutoff 3) (j : Fin 3) : Cutoff 3 :=
  ⟨fun x => χ x * x j,
    χ.contDiff.mul (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).contDiff,
    χ.hasCompactSupport.mul_right,fun _ _ => trivial⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
local notation "rad" => (volume.restrict (Ioi (0:ℝ)))

omit [TopologicalSpace.SeparableSpace H] in
private theorem tail_keep_real (k d : ℕ) (hd : k ≤ d) (u : Column 3 H) :
    ∀ᵐ r ∂rad, ∀ a : Fin (2*d+1),
      realModeCoefficient ⟨d,a⟩ (angularTail k u) r = realModeCoefficient ⟨d,a⟩ u r := by
  apply ae_all_iff.mpr
  intro a
  filter_upwards [angCoeff_angularTail ⟨d,a⟩ k u] with r hr
  change angCoeff ⟨d,a⟩ (angularTail k u) r = angCoeff ⟨d,a⟩ u r
  simpa only [ite_eq_right (not_lt.mpr hd),one_smul] using hr

/-- Coordinate selection as an equality in the ambient L² space. -/
theorem oneHole_tail_coord_eq (k : ℕ) (i : Fin 3) (u v w : Column 3 H)
    (full : ∀ᵐ x : Phys, v x = x i • u x)
    (high : ∀ᵐ x : Phys, w x = x i • angularTail k u x) :
    angularTail (k+1) v = angularTail (k+1) w := by
  have slices (t : Column 3 H) := ae_memLp_sphereSlice (Lp.stronglyMeasurable t)
    ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable t)).mp (Lp.memLp t))
  apply eq_of_angCoeff
  rintro ⟨j,a⟩
  by_cases small : j < k+1
  · filter_upwards [angCoeff_angularTail ⟨j,a⟩ (k+1) v,
      angCoeff_angularTail ⟨j,a⟩ (k+1) w] with r hv hw
    rw [hv,hw,ite_eq_left small,zero_smul,zero_smul]
  cases j with
  | zero => omega
  | succ d =>
    have hd : k ≤ d := by omega
    obtain ⟨lo,hi,eq⟩ := realModeCoefficient_linear_term (H := H) d a i
    let e : SphIdx := ⟨d+1,a⟩
    filter_upwards [angCoeff_angularTail e (k+1) v,angCoeff_angularTail e (k+1) w,
      angCoeff_congr e full,angCoeff_congr e high,
      slices u,slices (angularTail k u),tail_keep_real k d hd u,
      tail_keep_real k (d+2) (by omega) u] with r fv fw c₁ c₂ su st low top
    rw [fv,fw,c₁,c₂]
    refine congrArg (fun z : H => (if e.1 < k+1 then (0:ℝ) else 1) • z) ?_
    change realModeCoefficient ⟨d+1,a⟩ (fun x => x i • u x) r =
      realModeCoefficient ⟨d+1,a⟩ (fun x => x i • angularTail k u x) r
    rw [eq u r (integrable_of_memLp_sphere su),
      eq (angularTail k u) r (integrable_of_memLp_sphere st)]
    simp only [low,top]

/-- Only the radial scalar cutoff is commuted through the projection. -/
theorem oneHole_tail_coord_cut (k : ℕ) (i : Fin 3) (χ : Cutoff 3)
    (radial : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖) (u : Column 3 H) :
    angularTail (k+1) (cutColumn (oneHoleCoordCut χ i) u) =
      angularTail (k+1) (cutColumn (oneHoleCoordCut χ i) (angularTail k u)) := by
  have read (t : Column 3 H) : ∀ᵐ x ∂volume,
      cutColumn (oneHoleCoordCut χ i) t x = x i • cutColumn χ t x := by
    filter_upwards [cutColumn_ae (oneHoleCoordCut χ i) t,cutColumn_ae χ t] with x h g
    rw [h,g,show oneHoleCoordCut χ i x = χ x * x i from rfl,mul_comm,mul_smul]
  apply oneHole_tail_coord_eq k i (cutColumn χ u) _ _ (read u)
  rw [angularTail_radial_cut k χ radial]
  exact read (angularTail k u)

theorem coord_dual (k : ℕ) (i : Fin 3) (χ : Cutoff 3)
    (radial : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖) (u : Column 3 H) :
    let φ := oneHoleCoordCut χ i
    angularTail k (cutColumn φ (angularTail (k+1) u)) =
      cutColumn φ (angularTail (k+1) u) := by
  intro φ
  -- Test coordinate selection in the real L² inner product.
  apply @ext_inner_right ℝ _ _ _ MeasureTheory.L2.innerProductSpace
  intro v
  rw [inner_angularTail,cutColumn_symmetric,cutColumn_symmetric,inner_angularTail,inner_angularTail]
  exact congrArg (inner ℝ u) (oneHole_tail_coord_cut k i χ radial v).symm

end ThermalCrystals.Ground.LiftRegularity
