module

public import ThermalCrystals.Ground.OneHoleResidualAnnularTest
public import ThermalCrystals.Ground.LiftRadialEnergyTests
public import ThermalCrystals.Ground.RadialHarmonicTests

/-! The radial adjoint of the gauged annular test includes the inverse-radius contributions from the
gauge and the Coulomb equation. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Laplacian

namespace ThermalCrystals.Ground.AnnularResidual

open CuspRadialTests

theorem profile (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ f : ℝ → ℝ, IsRadialTest s f ∧
      ∀ X : MixedSobolev.PartialWaveSpace k, f ‖X‖ = oneHoleResidualAnnularTest k s X := by
  obtain ⟨smooth, _, bounds⟩ := oneHoleResidualAnnularTest_properties k hs
  have inside : tsupport (oneHoleResidualAnnularTest k s) ⊆ ball 0 s :=
    fun X hX => mem_ball_zero_iff.mpr ((bounds hX).2.trans_lt (by linarith))
  have compact : HasCompactSupport (oneHoleResidualAnnularTest k s) :=
    (isCompact_closedBall (0 : MixedSobolev.PartialWaveSpace k) s).of_isClosed_subset (isClosed_tsupport _)
      (inside.trans ball_subset_closedBall)
  have away : 0 ∉ tsupport (oneHoleResidualAnnularTest k s) := by
    intro h
    have h₀ := (bounds h).1
    rw [norm_zero] at h₀
    linarith
  have radial : ∀ X Y : MixedSobolev.PartialWaveSpace k, ‖X‖ = ‖Y‖ →
      oneHoleResidualAnnularTest k s X = oneHoleResidualAnnularTest k s Y := by
    intro X Y h
    simp only [oneHoleResidualAnnularTest, oneHoleResidualAnnularBump, norm_smul, h]
  obtain ⟨f, sm, cp, supp, eq⟩ :=
    LiftRegularity.positive_radial_profile (n := 2*k+3) (by omega) s _ smooth compact away inside radial
  exact ⟨f, ⟨sm, cp, supp⟩, eq⟩

/-- Radial exponential multiplication removing the cusp. -/
def gauge (κ : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (κ*r) * f r

/-- The divergence of a radial vector field in dimension n. -/
def divRad (n : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv f r + ((n : ℝ) - 1) * (f r / r)

/-- Adjoint of the gauged radial kinetic and drift operator in dimension 2k + 3. -/
def adjointRad (k : ℕ) (κ b : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  1 / 2 * divRad (2*k+3) (deriv f) r + κ * divRad (2*k+3) f r + b * f r

variable {R : ℝ} {f : ℝ → ℝ}

theorem isRadialTest_gauge (κ : ℝ) (hf : IsRadialTest R f) : IsRadialTest R (gauge κ f) :=
  ⟨((contDiff_const (c := κ)).mul contDiff_id).exp.mul hf.1,
    hf.2.1.mul_left (f := fun r => Real.exp (κ*r)),
    (tsupport_mul_subset_right (f := fun r => Real.exp (κ*r)) (g := f)).trans hf.2.2⟩

theorem isRadialTest_divRad (n : ℕ) (hf : IsRadialTest R f) : IsRadialTest R (divRad n f) :=
  hf.deriv.add (hf.div.const_mul ((n : ℝ) - 1))

theorem isRadialTest_adjointRad (k : ℕ) (κ b : ℝ) (hf : IsRadialTest R f) :
    IsRadialTest R (adjointRad k κ b f) :=
  (((isRadialTest_divRad (2*k+3) hf.deriv).const_mul (1/2)).add
    ((isRadialTest_divRad (2*k+3) hf).const_mul κ)).add (hf.const_mul b)

private theorem gauge_deriv (κ : ℝ) (hf : IsRadialTest R f) :
    deriv (gauge κ f) = gauge κ (fun r => κ * f r + deriv f r) := by
  funext r
  have he : HasDerivAt (fun t : ℝ => Real.exp (κ*t)) (Real.exp (κ*r)*κ) r := by
    simpa using ((hasDerivAt_id r).const_mul κ).exp
  have h : HasDerivAt (fun t => Real.exp (κ*t) * f t)
      (Real.exp (κ*r)*κ * f r + Real.exp (κ*r)*deriv f r) r :=
    he.mul (hf.1.differentiable (by simp) r).hasDerivAt
  change deriv (fun t => Real.exp (κ*t) * f t) r = _
  rw [h.deriv]
  unfold gauge
  ring

private theorem gauge_second (κ : ℝ) (hf : IsRadialTest R f) (r : ℝ) :
    deriv (deriv (gauge κ f)) r =
      Real.exp (κ*r) * (κ^2 * f r + 2*κ * deriv f r + deriv (deriv f) r) := by
  have h : HasDerivAt (fun t => κ * f t + deriv f t)
      (κ * deriv f r + deriv (deriv f) r) r :=
    ((hf.1.differentiable (by simp) r).hasDerivAt.const_mul κ).add
      (hf.deriv.1.differentiable (by simp) r).hasDerivAt
  have he : HasDerivAt (fun t : ℝ => Real.exp (κ*t)) (Real.exp (κ*r)*κ) r := by
    simpa using ((hasDerivAt_id r).const_mul κ).exp
  have hg : HasDerivAt (gauge κ (fun t => κ * f t + deriv f t))
      (Real.exp (κ*r)*κ * (κ * f r + deriv f r) +
        Real.exp (κ*r) * (κ * deriv f r + deriv (deriv f) r)) r := he.mul h
  rw [gauge_deriv κ hf]
  exact hg.deriv.trans (by ring)

/-- The solid harmonic is evaluated on the physical vector, including its
factor of radius to the power k. -/
theorem adjoint_test (k : ℕ) (a : Fin (2*k+1)) (Z N : ℝ) (hf : IsRadialTest R f)
    {x : Phys} (hx : x ≠ 0) :
    let κ := twoHoleKappa Z k
    let P := sphHarmPoly k a
    let Φ := radTest (gauge κ f) P
    radTest (gauge κ (adjointRad k κ (κ^2 / 2 + N) f)) P x =
      1 / 2 * Δ Φ x + (Z / ‖x‖ + N) * Φ x := by
  intro κ P Φ
  have h := isRadialTest_gauge κ hf
  have hd : Δ Φ x = (deriv (deriv (gauge κ f)) ‖x‖ +
      (2 + 2 * k : ℝ) * deriv (gauge κ f) ‖x‖ / ‖x‖) * peval P x :=
    lap_radTest (sphHarmPoly_mem k a) h.1 h.2.1 (h.2.2.trans Ioo_subset_Ioi_self) hx
  rw [hd, gauge_second κ hf, gauge_deriv κ hf]
  have rate : Z = κ * ((k : ℝ) + 1) := by
    dsimp only [κ, twoHoleKappa]
    exact (div_mul_cancel₀ _ (by positivity)).symm
  dsimp only [Φ, radTest, gauge, adjointRad, divRad]
  rw [rate]
  push_cast
  simp only [div_eq_mul_inv]
  ring

end ThermalCrystals.Ground.AnnularResidual
