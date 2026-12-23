module

public import ThermalCrystals.Ground.DriftBound
public import ThermalCrystals.Ground.GaugedEquation
public import ThermalCrystals.Ground.TailSystem

/-!
# The equation of one angular degree in the cusp gauge

For a two-tag system the part `w_d` of degree `d` in the first tag solves the column equation with
the pole `Z / ‖x‖` as a source. In the gauge `h = e^(κ ‖x‖) w_d` with `κ (d + 1) = Z` the pole
becomes the first-order term `-κ (∂_r h - d h / r)`, which annihilates `‖x‖ ^ d` times a function
of the angle.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

section Difference

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I : F →L[ℝ] H} {N : H →L[ℝ] H} {U : Set (Euclid 6)} {κ ζ : ℝ} {g g' : Euclid 6 → H}
  {w w' : energyGraph 6 I}

private theorem difference_algebra (κ ζ : ℝ) (q : Fin 3 → ℝ) (a a' b b' : H) (v v' : Fin 3 → H) :
    a + κ • b - ζ • ∑ k, q k • v k - (a' + κ • b' - ζ • ∑ k, q k • v' k) =
      a - a' + κ • (b - b') - ζ • ∑ k, q k • (v k - v' k) := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

/-- The value of an element of the energy space is linear. -/
theorem energyValue_sub (w w' : energyGraph 6 I) :
    energyValue I (w - w') = energyValue I w - energyValue I w' := map_sub _ _ _

/-- The column equation is linear. -/
theorem ColumnEquation.sub (h : ColumnEquation I N U κ ζ g w) (h' : ColumnEquation I N U κ ζ g' w') :
    ColumnEquation I N U κ ζ (fun z => g z - g' z) (w - w') := by
  obtain ⟨G, source, law⟩ := h.source
  obtain ⟨G', source', law'⟩ := h'.source
  refine ⟨G - G', ?_, fun θ inside diff_eq => ?_⟩
  · have gradient (k : Fin 3) := Lp.coeFn_sub (energyGradient I (letterY k) w)
      (energyGradient I (letterY k) w')
    simp only [map_sub]
    filter_upwards [source, source', Lp.coeFn_sub G G', Lp.coeFn_sub (energyValue I w)
      (energyValue I w'), ae_all_iff.mpr gradient] with z h₁ h₂ h₃ h₄ h₅ hz
    simp only [h₃, h₄, h₅, Pi.sub_apply]
    rw [h₁ hz, h₂ hz]
    exact difference_algebra _ _ _ _ _ _ _ _ _
  · exact (inner_sub_left w w' θ).trans ((congrArg₂ (· - ·) (law θ inside diff_eq)
      (law' θ inside diff_eq)).trans (inner_sub_left G G' _).symm)

end Difference

attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
  {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R d : ℕ}
  {ρ σ c M κ ζ Z μ : ℝ} {w : energyGraph 6 I}

/-- The part of degree `d` in the first tag of a column of finite energy. -/
def modeEnergy (I : F →L[ℝ] H) (d : ℕ) (w : energyGraph 6 I) : energyGraph 6 I :=
  tailEnergy I d w - tailEnergy I (d + 1) w

theorem modeEnergy_value (d : ℕ) (w : energyGraph 6 I) : energyValue I (modeEnergy I d w) =
    twoTagTail d (energyValue I w) - twoTagTail (d + 1) (energyValue I w) := by
  rw [modeEnergy, energyValue_sub, tailEnergy_value, tailEnergy_value]

private theorem tail_difference (d : ℕ) (u : Column 6 H) :
    twoTagTail d (twoTagTail d u - twoTagTail (d + 1) u) = twoTagTail d u - twoTagTail (d + 1) u ∧
      twoTagTail (d + 1) (twoTagTail d u - twoTagTail (d + 1) u) = 0 := by
  constructor
  · rw [(twoTagTail d).map_sub, twoTagTail_idem, (twoTagTail_succ d u).2]
  · rw [(twoTagTail (d + 1)).map_sub, twoTagTail_idem, (twoTagTail_succ d u).1, sub_self]

/-- The part of degree `d` has no component of another degree. -/
theorem modeEnergy_tail (d : ℕ) (w : energyGraph 6 I) :
    twoTagTail d (energyValue I (modeEnergy I d w)) = energyValue I (modeEnergy I d w) ∧
      twoTagTail (d + 1) (energyValue I (modeEnergy I d w)) = 0 :=
  modeEnergy_value d w ▸ tail_difference d _

theorem modeEnergy_ae (d : ℕ) (w : energyGraph 6 I) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), energyValue I (modeEnergy I d w) z =
      twoTagTail d (energyValue I w) z - twoTagTail (d + 1) (energyValue I w) z :=
  modeEnergy_value d w ▸ Lp.coeFn_sub _ _

/-- The part of degree `d` in the cusp gauge. -/
def gaugedMode (I : F →L[ℝ] H) (d : ℕ) (Z : ℝ) (χ : Cutoff 6) (w : energyGraph 6 I) :
    energyGraph 6 I := gaugeEnergy I (Z / (d + 1)) χ (modeEnergy I d w)

/-- The gauged part of degree `d` where the cutoff is one. -/
theorem gaugedMode_ae {U : Set (Euclid 6)} {χ : Cutoff 6} (one : ∀ z ∈ U, χ z = 1) (d : ℕ) (Z : ℝ)
    (w : energyGraph 6 I) : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      energyValue I (gaugedMode I d Z χ w) z =
        gauge (Z / (d + 1)) z • energyValue I (modeEnergy I d w) z := by
  rw [gaugedMode, gaugeEnergy_value]
  filter_upwards [cutFunction_ae ((Lp.locallyL2 (energyValue I (modeEnergy I d w))).gauge
    isOpen_univ (Z / (d + 1))) (subset_univ (tsupport (⇑χ)))] with z h hz
  rw [h, one z hz, one_smul]

namespace TwoTagSystem

/-- The part of degree `d` of the regular potential times the column. -/
def regularMode (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (d : ℕ) (z : Euclid 6) : H :=
  regionTail (punctured ρ σ) d (fun z => S.regularField z (energyValue I w z)) z -
    regionTail (punctured ρ σ) (d + 1) (fun z => S.regularField z (energyValue I w z)) z

private theorem source_tail (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (d : ℕ) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ σ → regionTail (punctured ρ σ) d S.source z =
      (Z / ‖tagX z‖) • twoTagTail d (energyValue I w) z +
        regionTail (punctured ρ σ) d (fun z => S.regularField z (energyValue I w z)) z := by
  obtain ⟨B, hB⟩ := exists_pole_squareBound I w Z ρ σ
  filter_upwards [regionTail_add (d := d) hB S.regular_squareBound
    (isOpen_punctured ρ σ).measurableSet, regionTail_pole (d := d) Z (energyValue I w) hB,
    ae_ne_zero tagX_ne_zero] with z h₁ h₂ off hz
  rw [← h₂ ⟨hz, off⟩]
  exact h₁

private theorem mode_algebra {q : ℝ} {a a' b b' s s' v : H} (h : s = q • a + b)
    (h' : s' = q • a' + b') (value : v = a - a') : s - s' = q • v + (b - b') := by
  subst h h' value
  rw [smul_sub]
  abel

private theorem mode_source (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (d : ℕ) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ σ →
      regionTail (punctured ρ σ) d S.source z - regionTail (punctured ρ σ) (d + 1) S.source z =
        (Z / ‖tagX z‖) • energyValue I (modeEnergy I d w) z + S.regularMode d z := by
  filter_upwards [S.source_tail d, S.source_tail (d + 1), modeEnergy_ae d w] with z h₁ h₂ h₃ hz
  exact mode_algebra (h₁ hz) (h₂ hz) h₃

/-- The equation of one degree, with the pole as a source. -/
theorem mode_equation (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (d : ℕ) :
    ColumnEquation I N (tagBall ρ σ) κ ζ (fun z =>
      (Z / ‖tagX z‖) • energyValue I (modeEnergy I d w) z + S.regularMode d z)
        (modeEnergy I d w) :=
  ((S.tail_equation d).sub (S.tail_equation (d + 1))).mono subset_rfl (S.mode_source d)

/-- The source of the gauged equation of one degree, for the gauged part `h` and its gradient. -/
def gaugedModeSource (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (d : ℕ) (h : energyGraph 6 I)
    (z : Euclid 6) : H :=
  gauge (Z / (d + 1)) z • S.regularMode d z - (Z / (d + 1)) •
    radialDrift d (fun k => energyGradient I (letterX k) h) (energyValue I h) z +
      ((Z / (d + 1)) ^ 2 / 2) • energyValue I h z

private theorem pole_algebra {μ Z r : ℝ} (hr : r ≠ 0) (hμ : μ * (d + 1) = Z) (e : ℝ) (q b s h : H)
    (value : h = e • q) :
    e • ((Z / r) • q + b) - μ • (s + r⁻¹ • h) + (μ ^ 2 / 2) • h =
      e • b - μ • (s - ((d:ℝ) / r) • h) + (μ ^ 2 / 2) • h := by
  subst value
  have : Z / r = μ * ((d:ℝ) / r) + μ * r⁻¹ := by
    rw [← hμ]
    field_simp
  rw [this]
  module

/-- **The gauged equation of one degree.** -/
theorem gauged_mode_equation (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (d : ℕ)
    {U : Set (Euclid 6)} (openU : IsOpen U) (sub : U ⊆ tagBall ρ σ) {χ : Cutoff 6}
    (one : ∀ z ∈ U, χ z = 1) : ColumnEquation I N U κ ζ
      (S.gaugedModeSource d (gaugedMode I d Z χ w)) (gaugedMode I d Z χ w) := by
  have eq := ((S.mode_equation d).mono sub (.of_forall fun _ _ => rfl)).gauge openU one
    (Z / (d + 1))
  refine eq.mono subset_rfl ?_
  filter_upwards [gaugedMode_ae one d Z w, ae_ne_zero tagX_ne_zero] with z h off hz
  exact pole_algebra (norm_ne_zero_iff.mpr off) (div_mul_cancel₀ Z (by positivity)) _ _ _ _ _ (h hz)

end TwoTagSystem

end ThermalCrystals.Ground.LiftRegularity
