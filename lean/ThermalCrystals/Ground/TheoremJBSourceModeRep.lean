import ThermalCrystals.Ground.TheoremJRadialPointValue
import ThermalCrystals.Ground.AngularProjection

/-!
# Theorem J (R-inst-B): continuous representatives of masked harmonic coefficients

`masked_harmonicCoeff_rep`: let `F : ℝ³ × ℝ³ → K` be strongly measurable, `J₀` a continuous
linear map, and `J` a mixed jet of orders `(e + 2, 2)` on `ℝ^{2e+3} × ℝ³` representing the
masked lifted mode `J₀ (exp(κ‖X‖ + ζ‖y‖) a_e^i(‖X‖, y))`, `a_e^i(r, y) = r^{−e} [F(·, y)]_e^i(r)`,
almost everywhere on a product of balls (this is the shape of the lifted-mode jet bound). Then there is a continuous
`w(r, y)`, bounded by the jet norm and `y`-Hölder of order `1/2`, such that on every chart
`ℝ^{m+1} × ℝ³`, for almost every `(X, y)` of the same product of balls,
`J₀ a_e^i(‖X‖, y) = exp(−(κ‖X‖ + ζ‖y‖)) w(‖X‖, y)`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Joint strong measurability of the angular coefficients of a two-variable field. -/
theorem stronglyMeasurable_angCoeff_prod (k : SphIdx) {u : Phys × Phys → H}
    (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun p : ℝ × Phys => angCoeff k (fun x => u (x, p.2)) p.1) := by
  have hm : Measurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      ((q.1.1 • (q.2 : Phys), q.1.2) : Phys × Phys) :=
    (measurable_fst.fst.smul (measurable_subtype_coe.comp measurable_snd)).prodMk
      measurable_fst.snd
  have hF : StronglyMeasurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      Yk k q.2 • u (q.1.1 • (q.2 : Phys), q.1.2) :=
    (((continuous_Yk k).comp (continuous_subtype_val.comp continuous_snd)).stronglyMeasurable).smul
      (hu.comp_measurable hm)
  exact hF.integral_prod_right'

end

/-- Joint strong measurability of the rescaled harmonic coefficients `r^{−e} [u(·, y)]_e^i(r)`. -/
theorem stronglyMeasurable_harmonicCoeff_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] (k : SphIdx) (e : ℕ) {u : Phys × Phys → H}
    (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun p : ℝ × Phys => (p.1⁻¹ ^ e) • angCoeff k (fun x => u (x, p.2)) p.1) :=
  ((measurable_fst.inv.pow_const e).stronglyMeasurable).smul (stronglyMeasurable_angCoeff_prod k hu)

/-- **Continuous representatives of masked harmonic coefficients.** -/
theorem masked_harmonicCoeff_rep (hLeaf : mixed_pointValue_holder_statement.{0}) (e : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (F : Phys × Phys → K), StronglyMeasurable F → ∀ (J₀ : K →L[ℂ] K) (i : Fin (2 * e + 1))
      (κ ζ a b : ℝ)
      (J : List (Fin (2 * e + 3)) → List (Fin 3) → PartialWaveSpace e × Phys → K),
      IsMixedSobolevJet (e + 2) 2 J →
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace e × Phys)), z.1 ∈ ball (0 : PartialWaveSpace e) a →
          z.2 ∈ ball (0 : Phys) b →
          J [] [] z = J₀ (Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) •
            ((‖z.1‖⁻¹ ^ e) • angCoeff ⟨e, i⟩ (fun x => F (x, z.2)) ‖z.1‖))) →
      ∃ w : ℝ × Phys → K, Continuous w ∧
        (∀ r y, ‖w (r, y)‖ ^ 2 ≤ C * mixedJetNormSq J (e + 2) 2) ∧
        (∀ r y y', ‖w (r, y) - w (r, y')‖ ^ 2 ≤ C * ‖y - y'‖ * mixedJetNormSq J (e + 2) 2) ∧
        (∀ r r' y y', ‖w (r, y) - w (r', y')‖ ^ 2 ≤
          C * (|r - r'| + ‖y - y'‖) * mixedJetNormSq J (e + 2) 2) ∧
        ∀ m : ℕ, ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)) × Phys)),
          ‖z.1‖ < a → ‖z.2‖ < b →
          J₀ ((‖z.1‖⁻¹ ^ e) • angCoeff ⟨e, i⟩ (fun x => F (x, z.2)) ‖z.1‖) =
            Real.exp (-(κ * ‖z.1‖ + ζ * ‖z.2‖)) • w (‖z.1‖, z.2) := by
  obtain ⟨C, hC, hrad⟩ := radial_pointValue_rep hLeaf e
  refine ⟨C, hC, ?_⟩
  intro K _ _ _ _ _ F hF J₀ i κ ζ a b J hJ hrep
  let A : ℝ × Phys → K := fun p => (p.1⁻¹ ^ e) • angCoeff ⟨e, i⟩ (fun x => F (x, p.2)) p.1
  have hA : StronglyMeasurable A := stronglyMeasurable_harmonicCoeff_prod ⟨e, i⟩ e hF
  let Φ : ℝ × Phys → K := fun p => J₀ (Real.exp (κ * p.1 + ζ * ‖p.2‖) • A p)
  have hΦ : StronglyMeasurable Φ := by
    have h1 : StronglyMeasurable fun p : ℝ × Phys => Real.exp (κ * p.1 + ζ * ‖p.2‖) • A p :=
      ((by fun_prop : Continuous fun p : ℝ × Phys => Real.exp (κ * p.1 + ζ * ‖p.2‖)).stronglyMeasurable).smul hA
    exact J₀.continuous.comp_stronglyMeasurable h1
  obtain ⟨w, hwc, hwb, hwh, hwj, hwae⟩ := hrad K J hJ Φ hΦ a b hrep
  refine ⟨w, hwc, hwb, hwh, hwj, fun m => ?_⟩
  filter_upwards [hwae m] with z hz ha hb
  have e1 := hz ha hb
  have hs : ∀ (t : ℝ) (v : K), J₀ (t • v) = t • J₀ v := by
    intro t v
    exact ContinuousLinearMap.map_smul_of_tower J₀ t v
  simp only [Φ, hs] at e1
  have hpos : Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) ≠ 0 := (Real.exp_pos _).ne'
  rw [← e1, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

end ThermalCrystals.Ground
