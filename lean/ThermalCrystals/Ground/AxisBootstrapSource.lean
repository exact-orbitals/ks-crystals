module

public import ThermalCrystals.Ground.AxisBootstrapLocalError
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The Coulomb right-hand side and its scaling exponents -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The residual W may have either transverse Coulomb pole. -/
def combinedSource {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z ζ : ℝ) (u g W : Chart d → E) (z : Chart d) :=
  (Z*pole (2*d+1) z.1 + ζ*pole 1 z.2) • u z + g z + W z

/-- A local almost-everywhere bound by regular and pole-weighted powers of the radius. -/
def SourceOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : Chart d → E) (q p h a b c r : ℝ) : Prop :=
  ∀ᵐ z ∂volume.restrict (ball 0 r),
    ‖f z‖ ≤ a*radius z^q*poles z + b*radius z^p + c*radius z^h*poles z

/-- The local source bound separates the two Coulomb terms, the regular source and the pole-weighted
remainder. -/
theorem combinedSource_on {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z ζ : ℝ) (u g W : Chart d → E) {q p h A B C r : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (ball 0 r), ‖u z‖≤A*radius z^q)
    (hg : ∀ᵐ z ∂volume.restrict (ball 0 r), ‖g z‖≤B*radius z^p)
    (hW : ∀ᵐ z ∂volume.restrict (ball 0 r), ‖W z‖≤C*radius z^h*poles z) :
    SourceOn (combinedSource Z ζ u g W) q p h ((|Z|+|ζ|)*A) B C r := by
  filter_upwards [hu,hg,hW] with z hz gz Wz
  have hX := pole_nonneg (2*d+1) z.1
  have hY := pole_nonneg 1 z.2
  have hv : |Z*pole (2*d+1) z.1 + ζ*pole 1 z.2| ≤ (|Z|+|ζ|)*poles z := by
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul,abs_of_nonneg hX,abs_of_nonneg hY,poles]
    nlinarith [mul_nonneg (abs_nonneg Z) hY, mul_nonneg (abs_nonneg ζ) hX]
  have hbil := mul_le_mul hv hz (norm_nonneg _) (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (poles_nonneg _))
  unfold combinedSource
  rw [show ((|Z|+|ζ|)*A)*radius z^q*poles z=((|Z|+|ζ|)*poles z)*(A*radius z^q) by ring]
  refine (norm_add_le ..).trans (add_le_add ?_ Wz)
  refine (norm_add_le ..).trans (add_le_add ?_ gz)
  simpa only [norm_smul,Real.norm_eq_abs] using hbil

/-- The total bound at observation radius t, using a source window of radius 2t. -/
def totalBound (d : ℕ) (q p h a b c t : ℝ) :=
  poleEnvelope d q h a c (2*t)*t + regularEnvelope d p b (2*t)*t^2

/-- The coefficients of the source vanish at small scales. -/
def VanishingSource {d : ℕ} {E : Type*} [NormedAddCommGroup E] (f : Chart d → E) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ q p h a b c R : ℝ,
    0≤q ∧ 0≤p ∧ 0≤h ∧ 0≤a ∧ 0≤b ∧ 0≤c ∧ 0<R ∧ SourceOn f q p h a b c R ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, totalBound d q p h a b c t ≤ ε*t^β

end ThermalCrystals.Ground.AxisBootstrap
