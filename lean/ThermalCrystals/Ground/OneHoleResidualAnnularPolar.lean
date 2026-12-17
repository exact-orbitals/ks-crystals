import ThermalCrystals.Ground.OneHoleResidualAnnularAdjoint
import ThermalCrystals.Ground.LiftPhysicalModeTests
import ThermalCrystals.Ground.SlotPairingBound

/-! # Polar readout of a compactly tested physical column

Only the tested physical integrand needs to be integrable. In particular,
the two residual sources need no global chart extensions.
-/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.AnnularResidual

open CuspRadialTests LiftRegularity PhysicalBoundary
open private radial_integral from ThermalCrystals.Ground.LiftPhysicalModeTests

def test (k : ℕ) (a : Fin (2*k+1)) (Z : ℝ) (f : ℝ → ℝ) : Phys → ℝ :=
  radTest (gauge (oneHoleCuspRate Z k) f) (sphHarmPoly k a)

theorem test_good (k : ℕ) (a : Fin (2*k+1)) (Z : ℝ) {R : ℝ} {f : ℝ → ℝ} (hf : Good R f) :
    ContDiff ℝ ∞ (test k a Z f) ∧ HasCompactSupport (test k a Z f) ∧
      tsupport (test k a Z f) ⊆ ball 0 R ∧ (0 : Phys) ∉ tsupport (test k a Z f) := by
  have h := good_gauge (oneHoleCuspRate Z k) hf
  have pos := h.2.2.trans Ioo_subset_Ioi_self
  have scope (x : Phys) (hx : x ∈ tsupport (test k a Z f)) : ‖x‖ ∈ Ioo 0 R :=
    h.2.2 (tsupport_radTest_subset (sphHarmPoly k a) hx)
  refine ⟨contDiff_radTest h.1 pos h.2.1 _, hasCompactSupport_radTest pos h.2.1 _,
    fun x hx => mem_ball_zero_iff.mpr (scope x hx).2, ?_⟩
  intro h₀
  exact (lt_irrefl (0 : ℝ)) (by simpa only [norm_zero] using (scope 0 h₀).1)

-- Expand the gauged coefficient here because L and n need not arise
-- from a supercell. At a cell this is the defining source integral.
theorem polar {L : Lattice} {n : ℕ} (k : ℕ) (a : Fin (2*k+1)) (Z : ℝ)
    (f : ℝ → ℝ) (u : Phys → ColumnSpace L n)
    (hi : Integrable (fun x => test k a Z f x • u x) volume) :
    (∫ X : PartialWaveSpace k, f ‖X‖ • ((Real.exp (oneHoleCuspRate Z k * ‖X‖) * (‖X‖ ^ k)⁻¹) • angCoeff ⟨k, a⟩ u ‖X‖)) =
      (partialWaveArea k).toReal • ∫ x, test k a Z f x • u x := by
  let g := gauge (oneHoleCuspRate Z k) f
  let A := fun r : ℝ => f r • ((Real.exp (oneHoleCuspRate Z k * r) * (r ^ k)⁻¹) •
    angCoeff ⟨k, a⟩ u r)
  change (∫ X : PartialWaveSpace k, A ‖X‖) = _
  rw [radial_integral k A, integral_polar hi]
  apply congrArg ((partialWaveArea k).toReal • ·)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r (hr : 0 < r)
  have eq (θ : sphere (0 : Phys) 1) :
      test k a Z f (r • (θ : Phys)) • u (r • (θ : Phys)) =
        (g r * r^k) • (Yk ⟨k,a⟩ θ • u (r • (θ : Phys))) := by
    change (g ‖r • (θ : Phys)‖ * sphHarm k a (r • (θ : Phys))) • _ = _
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere θ,
      mul_one, sphHarm_smul, Yk, smul_smul, mul_assoc]
  dsimp only [A]
  simp_rw [eq]
  rw [integral_smul, angCoeff_eq_realModeCoefficient, realModeCoefficient, smul_smul, smul_smul, smul_smul]
  apply congrArg (fun t : ℝ => t • (∫ θ : sphere (0 : Phys) 1,
    Yk ⟨k,a⟩ θ • u (r • (θ : Phys)) ∂sphMeasure))
  rw [show r^(2*k+2) = r^(k+2) * r^k by rw [← pow_add]; congr 1; omega]
  dsimp only [g, gauge]
  field_simp <;> ring

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

theorem chart_integrable (c : Phys) {φ : Phys → ℝ} (hp : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable (fun x => φ x • E.chartColumn c x) volume := by
  have loc : LocallyIntegrable (E.chartColumn c) volume := by
    simpa only [one_smul] using locallyIntegrable_chartColumn_smul E c 1
  exact loc.integrable_smul_left_of_hasCompactSupport hp hc

private theorem chart_spheres (c : Phys) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r < R →
      Integrable (fun θ : sphere (0 : Phys) 1 => E.chartColumn c (r • (θ : Phys))) sphMeasure := by
  let u := (ball (0 : Phys) R).indicator (E.chartColumn c)
  have hm := E.chartColumn_stronglyMeasurable c
  have sq : IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2) (ball (0 : Phys) R) := by
    change IntegrableOn (fun x => E.rellichDensity (greenProjection S (c+x))) (ball (0 : Phys) R)
    simpa only [one_mul] using (ball_mass_le_gauss E c 1 R hR).1
  have m : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable.restrict).2 sq)
  have slices := ae_memLp_sphereSlice (hm.indicator measurableSet_ball)
    ((memLp_two_iff_lintegral m.aestronglyMeasurable).1 m)
  have pos : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), 0 < r := ae_restrict_mem measurableSet_Ioi
  refine (slices.and pos).mono fun r hr small => (integrable_of_memLp_sphere hr.1).congr ?_
  filter_upwards with θ
  have inside : r • (θ : Phys) ∈ ball (0 : Phys) R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.2.le, norm_eq_of_mem_sphere θ, mul_one]
    exact small
  exact indicator_of_mem inside (E.chartColumn c)

private theorem polar_map_coeff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H)
    (i : SphIdx) (u : Phys → H) (r : ℝ)
    (hu : Integrable (fun v : sphere (0 : Phys) 1 => u (r • (v : Phys))) sphMeasure) :
    angCoeff i (fun x => B (u x)) r = B (angCoeff i u r) := by
  unfold angCoeff
  rw [← B.integral_comp_comm (integrable_Yk_smul i hu)]
  apply integral_congr_ae
  filter_upwards with v
  rw [ContinuousLinearMap.map_smul_of_tower]

/-- Move the original mask through the actual angular coefficient on the tested radii. -/
theorem polar_chart (c : Phys) (Z δ : ℝ) (k : ℕ) (a : Fin (2*k+1))
    {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : Good R f) :
    let B := oneHoleSmoothMask S n (Transport.cellPoint S c) (δ / (l : ℝ))
    Integrable (fun x => test k a Z f x • B (E.chartColumn c x)) volume ∧
    (∫ X : PartialWaveSpace k, f ‖X‖ • oneHoleMaskedLiftedProfile E c Z δ k a X) =
      (partialWaveArea k).toReal • ∫ x, test k a Z f x • B (E.chartColumn c x) := by
  intro B
  let u := fun x => B (E.chartColumn c x)
  have h := test_good k a Z hf
  have hi : Integrable (fun x => test k a Z f x • u x) volume := by
    have ih := chart_integrable E c h.1.continuous h.2.1
    exact (B.integrable_comp ih).congr (ae_of_all _ fun x => B.map_smul_of_tower _ _)
  refine ⟨hi, Eq.trans ?_ (polar k a Z f u hi)⟩
  apply integral_congr_ae
  filter_upwards [ae_lifted_radius k (chart_spheres E c hR)] with X hx
  by_cases small : ‖X‖ < R
  · have eq : angCoeff ⟨k,a⟩ u ‖X‖ = B (oneHoleRadialMoment E c k a ‖X‖) := by
      exact polar_map_coeff B ⟨k,a⟩ (E.chartColumn c) ‖X‖ (hx small)
    change f ‖X‖ • B (oneHoleLiftedProfile E c Z k a X) = _
    rw [oneHoleLiftedProfile, B.map_smul_of_tower, eq]
  · have zero : f ‖X‖ = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hX => small (hf.2.2 hX).2)
    rw [zero, zero_smul, zero_smul]

end ThermalCrystals.Ground.AnnularResidual
