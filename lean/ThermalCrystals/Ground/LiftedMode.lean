module

public import ThermalCrystals.Ground.BallLift
public import ThermalCrystals.Ground.ModeSlice
public import ThermalCrystals.Ground.TestedMode
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The lift of one angular degree

`BallLift` names the radial lift of one angular coefficient from a ball about both tags. For the
part of one degree of a column it gives the jets of the lift, of its form-valued lift and of the
lifted source, and it takes the equation against a form vector (`ModeLaw`) to the equation of the
lifts (`BallLift.mode`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

attribute [local instance] InnerProductSpace.complexToReal

/-- `χ` is the cutoff and `C` are the constants of the radial lift of one angular coefficient from
the ball of radius `r₁`. On the ball of radius `r₀` the derivatives in the second tag, the radial
derivative and the Laplacian of the lift are lifts. -/
def BallLift (d : ℕ) (α : Fin (2 * d + 1)) (r₀ r₁ : ℝ) (χ : ℝ × Phys → ℝ) (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (f : Euclid 6 → H),
    ∃ L : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H,
      (∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), L [] [] z =
        χ (‖z.1‖, z.2) • (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ (tagSliceAt f z.2) ‖z.1‖) ∧
      (∀ p s B, JetBound (tagBall r₁ r₁) (tagOrder p s) B f →
        IsMixedSobolevJet p s L ∧ mixedJetNormSq L p s ≤ (C p s * B) ^ 2) ∧
      ∀ (B : ℝ) (g : Multiset (Fin 6) → Euclid 6 → H), JetBound (tagBall r₁ r₁) (tagOrder 2 2) B f →
        (∀ a ∈ tagOrder 2 2, HasWeakDerivative (tagBall r₁ r₁) a f (g a)) →
        (∀ a ∈ tagOrder 2 2, LocallyL2 (tagBall r₁ r₁) (g a)) →
        ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), z.1 ∈ ball 0 r₀ → z.2 ∈ ball 0 r₀ →
          let lift (u : Phys → H) : H := (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ u ‖z.1‖
          (∀ k, L [] [k, k] z = lift (tagSliceAt (g {letterY k, letterY k}) z.2)) ∧
          (∀ k, L [] [k] z = lift (tagSliceAt (g {letterY k}) z.2)) ∧
          (∑ j, (z.1 j / ‖z.1‖) • L [j] [] z = lift fun x =>
            ∑ k, (x k / ‖x‖) • tagSliceAt (g {letterX k}) z.2 x -
              (d / ‖x‖) • tagSliceAt f z.2 x) ∧
          ∑ j, L [j, j] [] z = lift fun x => ∑ k, tagSliceAt (g {letterX k, letterX k}) z.2 x

theorem exists_ballLift (d : ℕ) (α : Fin (2 * d + 1)) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) :
    ∃ χ : ℝ × Phys → ℝ, (∀ t y, 0 ≤ t → t < r₀ → y ∈ ball (0 : Phys) r₀ → χ (t, y) = 1) ∧
      ∃ C : ℕ → ℕ → ℝ, (∀ p s, 0 ≤ C p s) ∧ BallLift d α r₀ r₁ χ C := by
  obtain ⟨χ, one, C, pos, lift⟩ := exists_ball_lift.{0} d α hr₀ hr
  exact ⟨χ, one, C, pos, fun f => lift f⟩

section Lift

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

theorem JetBound.squareBound {U : Set (Euclid 6)} {s : Set (Multiset (Fin 6))} {B : ℝ}
    {f : Euclid 6 → H} (h : JetBound U s B f) (zero : (0 : Multiset (Fin 6)) ∈ s) :
    SquareBound U B f := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  exact bound 0 zero

/-- The coefficients of the image of a function that vanishes outside `U`. -/
theorem angCoeff_indicator_map {U : Set (Euclid 6)} (mU : MeasurableSet U) {I : F →L[ℝ] H}
    {v : Euclid 6 → F} {f : Euclid 6 → H} {B : ℝ} (hv : SquareBound U B v)
    (eq : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → I (v z) = f z) (k : SphIdx) :
    ∀ᵐ p ∂radiusMeasure, I (angCoeff k (tagSliceAt (U.indicator v) p.2) p.1) =
      angCoeff k (tagSliceAt (U.indicator f) p.2) p.1 := by
  have same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), I (U.indicator v z) = U.indicator f z := by
    filter_upwards [eq] with z h
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz, indicator_of_mem hz, h hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, map_zero]
  filter_upwards [sphere_integrable (columnOn U v), ae_spheres (columnOn_ae hv mU),
    ae_spheres same] with p int col same
  exact (angCoeff_map (u := tagSliceAt (U.indicator v) p.2) I (int.congr col)).symm.trans
    (angCoeff_congr_sphere same)

/-- The value of a lift, read from the coefficient of the function that is lifted. -/
theorem lift_eq (T : H →L[ℝ] H) {L v v' u t : H} {x s e c : ℝ} (value : L = x • s • v)
    (one : x = 1) (same : v = v') (coeff : v' = e • T u) (target : t = c • u) (eq : s * e = c) :
    L = T t := by
  rw [value, one, one_smul, same, coeff, target, map_smul, smul_smul, eq]

/-- On a sphere of the first tag inside `tagBall ρ ρ` the indicator does not matter. -/
theorem angCoeff_indicator {ρ r : ℝ} {y : Phys} (hr : 0 < r) (hr' : r < ρ) (hy : ‖y‖ < ρ)
    (f : Euclid 6 → H) (k : SphIdx) :
    angCoeff k (tagSliceAt ((tagBall ρ ρ).indicator f) y) r = angCoeff k (tagSliceAt f y) r :=
  angCoeff_congr_sphere (.of_forall fun ω => indicator_of_mem (sphere_punctured hr hr' hy ω).1 f)

/-- A mixed jet is a jet of each lower order. -/
theorem jet_lower {n m a b a' b' : ℕ}
    {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H}
    (h : IsMixedSobolevJet a b J) (ha : a' ≤ a) (hb : b' ≤ b) : IsMixedSobolevJet a' b' J where
  memLp w v hw hv := h.memLp w v (hw.trans ha) (hv.trans hb)
  weakX w v hw hv := h.weakX w v (hw.trans_le ha) (hv.trans hb)
  weakY w v hw hv := h.weakY w v (hw.trans ha) (hv.trans_le hb)

/-! ### Coefficients of the equation on one sphere -/

variable {k : SphIdx} {r : ℝ}

/-- `u` is integrable on the sphere of radius `r`. -/
abbrev SphereIntegrable (u : Phys → H) (r : ℝ) : Prop :=
  Integrable (fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys))) sphMeasure

theorem angCoeff_sum {ι : Type*} (s : Finset ι) {u : ι → Phys → H}
    (hu : ∀ i ∈ s, SphereIntegrable (u i) r) :
    angCoeff k (fun x => ∑ i ∈ s, u i x) r = ∑ i ∈ s, angCoeff k (u i) r := by
  simp only [angCoeff, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi => integrable_Yk_smul k (hu i hi)

theorem angCoeff_smul (c : ℝ) {u : Phys → H} (hu : SphereIntegrable u r) :
    angCoeff k (fun x => c • u x) r = c • angCoeff k u r :=
  angCoeff_map (c • ContinuousLinearMap.id ℝ H) hu

/-- The coefficient of the source of the equation of one degree. -/
theorem angCoeff_source (A : H →L[ℝ] H) (c ζ μ : ℝ) (e : Fin 3 → ℝ) {G f ρ : Phys → H}
    {g : Fin 3 → Phys → H} (hG : SphereIntegrable G r) (hf : SphereIntegrable f r)
    (hρ : SphereIntegrable ρ r) (hg : ∀ i, SphereIntegrable (g i) r) :
    SphereIntegrable (fun x => G x + A (f x) + c • f x - μ • ρ x - ζ • ∑ i, e i • g i x) r ∧
    angCoeff k (fun x => G x + A (f x) + c • f x - μ • ρ x - ζ • ∑ i, e i • g i x) r =
      angCoeff k G r + A (angCoeff k f r) + c • angCoeff k f r - μ • angCoeff k ρ r -
        ζ • ∑ i, e i • angCoeff k (g i) r := by
  have i₁ : SphereIntegrable (fun x => A (f x)) r := A.integrable_comp hf
  have i₂ : SphereIntegrable (fun x => c • f x) r := hf.smul c
  have i₃ : SphereIntegrable (fun x => μ • ρ x) r := hρ.smul μ
  have i₄ (i : Fin 3) : SphereIntegrable (fun x => e i • g i x) r := (hg i).smul (e i)
  have i₅ : SphereIntegrable (fun x => ∑ i, e i • g i x) r := integrable_finsetSum _ fun i _ => i₄ i
  have i₆ : SphereIntegrable (fun x => ζ • ∑ i, e i • g i x) r := i₅.smul ζ
  have s₁ : SphereIntegrable (fun x => G x + A (f x)) r := hG.add i₁
  have s₂ : SphereIntegrable (fun x => G x + A (f x) + c • f x) r := s₁.add i₂
  have s₃ : SphereIntegrable (fun x => G x + A (f x) + c • f x - μ • ρ x) r := s₂.sub i₃
  refine ⟨s₃.sub i₆, ?_⟩
  rw [angCoeff_sub s₃ i₆, angCoeff_sub s₂ i₃, angCoeff_add _ s₁ i₂, angCoeff_add _ hG i₁,
    angCoeff_map A hf, angCoeff_smul c hf, angCoeff_smul μ hρ, angCoeff_smul ζ i₅,
    angCoeff_sum _ fun i _ => i₄ i]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => angCoeff_smul (e i) (hg i)))

/-- The pairing of a coefficient with a vector. -/
theorem inner_angCoeff {u : Phys → H} (hu : SphereIntegrable u r) (θ : H) :
    inner ℝ (angCoeff k u r) θ =
      ∫ ω : sphere (0 : Phys) 1, Yk k ω * inner ℝ (u (r • (ω : Phys))) θ ∂sphMeasure := by
  refine ((innerSLFlip ℝ θ).integral_comp_comm (integrable_Yk_smul k hu)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  exact real_inner_smul_left (u (r • (ω : Phys))) θ (Yk k ω)

private theorem integrable_inner_sphere {u : Phys → H} (hu : SphereIntegrable u r) (θ : H) :
    Integrable (fun ω : sphere (0 : Phys) 1 => Yk k ω * inner ℝ (u (r • (ω : Phys))) θ)
      sphMeasure :=
  ((innerSLFlip ℝ θ).integrable_comp (integrable_Yk_smul k hu)).congr
    (.of_forall fun ω => real_inner_smul_left (u (r • (ω : Phys))) θ (Yk k ω))

/-- A linear equation on a sphere holds for the coefficients. -/
theorem angCoeff_law {v : Phys → F} {b : Fin 6 → Phys → H} {q : Phys → H} {Θ : F} {θ : H}
    (hv : SphereIntegrable v r) (hb : ∀ i, SphereIntegrable (b i) r) (hq : SphereIntegrable q r)
    (law : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, inner ℝ (v (r • (ω : Phys))) Θ -
      (1/2:ℝ) * ∑ i, inner ℝ (b i (r • (ω : Phys))) θ = inner ℝ (q (r • (ω : Phys))) θ) :
    inner ℝ (angCoeff k v r) Θ - (1/2:ℝ) * ∑ i, inner ℝ (angCoeff k (b i) r) θ =
      inner ℝ (angCoeff k q r) θ := by
  have total : Integrable (fun ω : sphere (0 : Phys) 1 =>
      ∑ i, Yk k ω * inner ℝ (b i (r • (ω : Phys))) θ) sphMeasure :=
    integrable_finsetSum _ fun i _ => integrable_inner_sphere (hb i) θ
  rw [inner_angCoeff hv, inner_angCoeff hq, Finset.sum_congr rfl fun i _ => inner_angCoeff (hb i) θ,
    ← integral_finsetSum _ fun i _ => integrable_inner_sphere (hb i) θ, ← integral_const_mul,
    ← integral_sub (integrable_inner_sphere hv Θ) (total.const_mul _)]
  refine integral_congr_ae (law.mono fun ω h => ?_)
  simp only [← h, mul_sub, ← Finset.mul_sum]
  ring

/-- A function that is square integrable near both tags is integrable on almost every sphere of the
first tag. -/
theorem sphereIntegrable_slice {ρ B : ℝ} {g : Euclid 6 → H} (hg : SquareBound (tagBall ρ ρ) B g) :
    ∀ᵐ p ∂radiusMeasure, p.1 < ρ → ‖p.2‖ < ρ → SphereIntegrable (tagSliceAt g p.2) p.1 := by
  filter_upwards [radius_pos, sphere_integrable (columnOn (tagBall ρ ρ) g),
    ae_spheres (columnOn_eq hg (isOpen_tagBall ρ ρ).measurableSet)] with p pos int same h₁ h₂
  exact int.congr (same.mono fun ω h => h (sphere_punctured pos h₁ h₂ ω).1)

/-- The radial derivative is integrable on a sphere with the gradient. -/
theorem sphereIntegrable_drift (hr : 0 < r) (d : ℕ) {g : Fin 3 → Phys → H} {f : Phys → H}
    (hg : ∀ i, SphereIntegrable (g i) r) (hf : SphereIntegrable f r) :
    SphereIntegrable (fun x => ∑ i, (x i / ‖x‖) • g i x - ((d:ℝ) / ‖x‖) • f x) r := by
  have size (ω : sphere (0 : Phys) 1) : ‖r • (ω : Phys)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere ω, mul_one]
  refine Integrable.sub (integrable_finsetSum _ fun i _ => ?_) ?_
  · refine Integrable.bdd_smul (𝕜 := ℝ) (φ := fun ω : sphere (0 : Phys) 1 =>
      (r • (ω : Phys)) i / ‖r • (ω : Phys)‖) (hg i) 1 ?_ (.of_forall fun ω => ?_)
    · simp only [size]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_subtype_val.const_smul r)).div_const r).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_div, abs_norm]
      exact div_le_one_of_le₀ (PiLp.norm_apply_le (r • (ω : Phys)) i) (norm_nonneg _)
  · simp only [size]
    exact hf.smul ((d:ℝ) / r)

variable {I : F →L[ℝ] H} {A : Phys → H →L[ℝ] H} {κ ζ μ : ℝ} {d : ℕ}

/-- The equation of one degree for the coefficients on almost every sphere of the first tag. -/
theorem sphere_law {ρ B B' : ℝ} {J : Multiset (Fin 6) → Euclid 6 → H} {v : Euclid 6 → F}
    {G : Euclid 6 → H} {Θ : F} (k : SphIdx)
    (hJ : ∀ a ∈ tagOrder 2 2, SquareBound (tagBall ρ ρ) B (J a))
    (hv : SquareBound (tagBall ρ ρ) B v) (hG : SquareBound (tagBall ρ ρ) B' G)
    (law : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ ρ →
      inner ℝ (v z) Θ - (1/2:ℝ) * ∑ i, inner ℝ (J (i ::ₘ {i}) z) (I Θ) =
        inner ℝ (modeSource A κ ζ μ d G J z) (I Θ)) :
    ∀ᵐ p ∂radiusMeasure, p.1 < ρ → ‖p.2‖ < ρ →
      let C := fun u : Euclid 6 → H => angCoeff k (tagSliceAt u p.2) p.1
      inner ℝ (angCoeff k (tagSliceAt v p.2) p.1) Θ -
          (1/2:ℝ) * ∑ i, inner ℝ (C (J (i ::ₘ {i}))) (I Θ) =
        inner ℝ (C G + A p.2 (C (J 0)) + (κ + μ ^ 2 / 2) • C (J 0) -
          μ • angCoeff k (fun x => ∑ i, (x i / ‖x‖) • tagSliceAt (J {letterX i}) p.2 x -
            ((d:ℝ) / ‖x‖) • tagSliceAt (J 0) p.2 x) p.1 -
          ζ • ∑ i, (p.2 i / ‖p.2‖) • C (J {letterY i})) (I Θ) := by
  have one (i : Fin 6) := sphereIntegrable_slice (hJ {i} (mem_tagOrder_two (by simp)))
  have two (i : Fin 6) := sphereIntegrable_slice (hJ (i ::ₘ {i}) (mem_tagOrder_two (by simp)))
  filter_upwards [radius_pos, sphereIntegrable_slice hv, sphereIntegrable_slice hG,
    sphereIntegrable_slice (hJ 0 (zero_mem_tagOrder _ _)), ae_all_iff.mpr one, ae_all_iff.mpr two,
    ae_spheres law] with p pos iv iG i₀ i₁ i₂ law h₁ h₂
  have drift := sphereIntegrable_drift pos d (fun i => i₁ (letterX i) h₁ h₂) (i₀ h₁ h₂)
  have source := angCoeff_source (k := k) (A p.2) (κ + μ ^ 2 / 2) ζ μ (fun i => p.2 i / ‖p.2‖)
    (iG h₁ h₂) (i₀ h₁ h₂) drift fun i => i₁ (letterY i) h₁ h₂
  refine (angCoeff_law (iv h₁ h₂) (fun i => i₂ i h₁ h₂) source.1 (law.mono fun ω h => ?_)).trans
    (congrArg (fun x => inner ℝ x (I Θ)) source.2)
  refine (h (sphere_punctured pos h₁ h₂ ω).1).trans (congrArg (fun x => inner ℝ x (I Θ)) ?_)
  simp only [modeSource, radialDrift, tagX_jointTagCoords_symm, tagY_jointTagCoords_symm]
  rfl

/-- The right side of the equation of the lifts: `L` is the lifted mode and `W` its source. -/
def liftedSource (A : Phys → H →L[ℝ] H) (κ ζ μ : ℝ)
    (L W : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H)
    (z : MixedSobolev.PartialWaveSpace d × Phys) : H :=
  W [] [] z + A z.2 (L [] [] z) + (κ + μ ^ 2 / 2) • L [] [] z -
    μ • ∑ j, (z.1 j / ‖z.1‖) • L [j] [] z - ζ • ∑ k, (z.2 k / ‖z.2‖) • L [] [k] z

/-- The equation of the lifted mode `L` with the form-valued lift `V` and the source `W`, against
the form vector `Θ`, at one point. -/
def LiftedLaw (I : F →L[ℝ] H) (A : Phys → H →L[ℝ] H) (κ ζ μ : ℝ) (Θ : F)
    (L W : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H)
    (V : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F)
    (z : MixedSobolev.PartialWaveSpace d × Phys) : Prop :=
  inner ℝ (V [] [] z) Θ - (1/2:ℝ) * inner ℝ (∑ j, L [j, j] [] z + ∑ k, L [] [k, k] z) (I Θ) =
    inner ℝ (liftedSource A κ ζ μ L W z) (I Θ)

private theorem scale_law {A : H →L[ℝ] H} {Θ : F} {θ : H} {s c ζ μ : ℝ} {e : Fin 3 → ℝ}
    {V v : F} {l f w g D D' E : H} {S P b b' q : Fin 3 → H} (hV : V = s • v) (hl : l = s • f)
    (hw : w = s • g) (hD : D = s • D') (hE : E = s • ∑ i, b i) (hS : ∀ i, S i = s • b' i)
    (hP : ∀ i, P i = s • q i)
    (law : inner ℝ v Θ - (1/2:ℝ) * (∑ i, inner ℝ (b i) θ + ∑ i, inner ℝ (b' i) θ) =
      inner ℝ (g + A f + c • f - μ • D' - ζ • ∑ i, e i • q i) θ) :
    inner ℝ V Θ - (1/2:ℝ) * inner ℝ (E + ∑ i, S i) θ =
      inner ℝ (w + A l + c • l - μ • D - ζ • ∑ i, e i • P i) θ := by
  have right : w + A l + c • l - μ • D - ζ • ∑ i, e i • P i =
      s • (g + A f + c • f - μ • D' - ζ • ∑ i, e i • q i) := by
    simp only [hl, hw, hD, hP, map_smul, smul_add, smul_sub, Finset.smul_sum, smul_comm s]
  have left : E + ∑ i, S i = s • (∑ i, b i + ∑ i, b' i) := by
    simp only [hE, hS, smul_add, Finset.smul_sum]
  rw [right, left, hV, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ← law,
    inner_add_left, sum_inner, sum_inner]
  ring

end Lift

/-- The equation of one degree for its lifts. -/
theorem lifted_law {d : ℕ} {α : Fin (2 * d + 1)} {r₀ r₁ B B' : ℝ} {χ : ℝ × Phys → ℝ}
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H}
    {A : Phys → H →L[ℝ] H} {κ ζ μ : ℝ} {Θ : F}
    (one : ∀ t y, 0 ≤ t → t < r₀ → y ∈ ball (0 : Phys) r₀ → χ (t, y) = 1) (hr : r₀ ≤ r₁)
    {L W : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H}
    {V : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F}
    {J : Multiset (Fin 6) → Euclid 6 → H} {v : Euclid 6 → F} {G : Euclid 6 → H}
    (hJ : ∀ a ∈ tagOrder 2 2, SquareBound (tagBall r₁ r₁) B (J a))
    (hv : SquareBound (tagBall r₁ r₁) B v) (hG : SquareBound (tagBall r₁ r₁) B' G)
    (law : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r₁ r₁ →
      inner ℝ (v z) Θ - (1/2:ℝ) * ∑ i, inner ℝ (J (i ::ₘ {i}) z) (I Θ) =
        inner ℝ (modeSource A κ ζ μ d G J z) (I Θ))
    (valueL : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), L [] [] z =
      χ (‖z.1‖, z.2) • (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ (tagSliceAt (J 0) z.2) ‖z.1‖)
    (valueV : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), V [] [] z =
      χ (‖z.1‖, z.2) • (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ (tagSliceAt v z.2) ‖z.1‖)
    (valueW : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), W [] [] z =
      χ (‖z.1‖, z.2) • (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ (tagSliceAt G z.2) ‖z.1‖)
    (derivatives : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r₀ → z.2 ∈ ball 0 r₀ →
      let lift (u : Phys → H) : H := (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ u ‖z.1‖
      (∀ k, L [] [k, k] z = lift (tagSliceAt (J {letterY k, letterY k}) z.2)) ∧
      (∀ k, L [] [k] z = lift (tagSliceAt (J {letterY k}) z.2)) ∧
      (∑ j, (z.1 j / ‖z.1‖) • L [j] [] z = lift fun x =>
        ∑ k, (x k / ‖x‖) • tagSliceAt (J {letterX k}) z.2 x - (d / ‖x‖) • tagSliceAt (J 0) z.2 x) ∧
      ∑ j, L [j, j] [] z = lift fun x => ∑ k, tagSliceAt (J {letterX k, letterX k}) z.2 x) :
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), z.1 ∈ ball 0 r₀ → z.2 ∈ ball 0 r₀ →
      LiftedLaw I A κ ζ μ Θ L W V z := by
  have two (i : Fin 3) := sphereIntegrable_slice (hJ (letterX i ::ₘ {letterX i})
    (mem_tagOrder_two (by simp)))
  filter_upwards [valueL, valueV, valueW, derivatives, ae_lift d radius_pos,
    ae_lift d (sphere_law ⟨d, α⟩ hJ hv hG law), ae_lift d (ae_all_iff.mpr two)]
    with z h₁ h₂ h₃ h₄ pos h₅ h₆ hX hy
  have hX' := (mem_ball_zero_iff.mp hX).trans_le hr
  have hy' := (mem_ball_zero_iff.mp hy).trans_le hr
  have cut := one _ _ pos.le (mem_ball_zero_iff.mp hX) hy
  rw [cut, one_smul] at h₁ h₂ h₃
  obtain ⟨yy, y, drift, laplace⟩ := h₄ hX hy
  have key := h₅ hX' hy'
  dsimp only at key
  rw [Fin.sum_univ_add (a := 3) (b := 3)] at key
  refine scale_law h₂ h₁ h₃ drift ?_ yy y key
  exact laplace.trans (congrArg _ (angCoeff_sum _ fun i _ => h₆ i hX' hy'))

/-- The lifts `L` of `f`, `V` of a form-valued function with the image `f`, and `W` of `G`, with
their bounds and, near both tags, the equation of the lifts. -/
structure ModeLifts {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (I : F →L[ℝ] H) {d : ℕ}
    (α : Fin (2 * d + 1)) (χ : ℝ × Phys → ℝ) (r₀ r₁ : ℝ) (q : ℕ) (C : ℝ) (f G : Euclid 6 → H)
    (L W : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H)
    (V : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F) : Prop where
  first : IsMixedSobolevJet (q + 2) 2 L
  first_bound : mixedJetNormSq L (q + 2) 2 ≤ C ^ 2
  second : IsMixedSobolevJet (q + 1) 3 L
  second_bound : mixedJetNormSq L (q + 1) 3 ≤ C ^ 2
  form : IsMixedSobolevJet (q + 1) 2 V
  form_bound : mixedJetNormSq V (q + 1) 2 ≤ C ^ 2
  image : ∀ u v, u.length ≤ q + 1 → v.length ≤ 2 → (fun z => I (V u v z)) =ᵐ[volume] L u v
  source : IsMixedSobolevJet q 2 W
  source_bound : mixedJetNormSq W q 2 ≤ C ^ 2
  value : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), L [] [] z =
    χ (‖z.1‖, z.2) • (‖z.1‖⁻¹ ^ d) •
      angCoeff ⟨d, α⟩ (tagSliceAt ((tagBall r₁ r₁).indicator f) z.2) ‖z.1‖
  source_value : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), W [] [] z =
    χ (‖z.1‖, z.2) • (‖z.1‖⁻¹ ^ d) •
      angCoeff ⟨d, α⟩ (tagSliceAt ((tagBall r₁ r₁).indicator G) z.2) ‖z.1‖
  law : ∀ {A : Phys → H →L[ℝ] H} {κ ζ μ : ℝ} {Θ : F},
    ModeLaw I (tagBall r₁ r₁) A κ ζ μ d f G Θ →
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), z.1 ∈ ball 0 r₀ → z.2 ∈ ball 0 r₀ →
      LiftedLaw I A κ ζ μ Θ L W V z

/-- The lifts of the part of one degree, of the form-valued function and of the source. -/
theorem BallLift.mode {d : ℕ} {α : Fin (2 * d + 1)} {r₀ r₁ : ℝ} {χ : ℝ × Phys → ℝ}
    {Cl : ℕ → ℕ → ℝ} (lift : BallLift d α r₀ r₁ χ Cl)
    (one : ∀ t y, 0 ≤ t → t < r₀ → y ∈ ball (0 : Phys) r₀ → χ (t, y) = 1) (hr : r₀ ≤ r₁)
    {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H} {f G : Euclid 6 → H}
    {q : ℕ} {B C : ℝ} (hB : 0 ≤ B) (h : EnergyJets I (tagBall r₁ r₁) (q + 1) B f)
    (hG : JetBound (tagBall r₁ r₁) (tagOrder q 2) B G)
    (h₀ : ∀ p s, 0 ≤ Cl p s) (h₁ : Cl (q + 2) 2 ≤ C) (h₂ : Cl (q + 1) 3 ≤ C)
    (h₃ : Cl (q + 1) 2 ≤ C) (h₄ : Cl q 2 ≤ C) :
    ∃ L W V, ModeLifts I α χ r₀ r₁ q (C * B) f G L W V := by
  have openU := isOpen_tagBall r₁ r₁
  have zero (p s) := zero_mem_tagOrder p s
  obtain ⟨v, hv, image⟩ := h.form
  obtain ⟨L, value, jets, derivatives⟩ := lift ((tagBall r₁ r₁).indicator f)
  obtain ⟨V, value', jets', -⟩ := lift ((tagBall r₁ r₁).indicator v)
  obtain ⟨W, valueW, jetsW, -⟩ := lift ((tagBall r₁ r₁).indicator G)
  have cut {E : Type} [NormedAddCommGroup E] (g : Euclid 6 → E) :
      ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r₁ r₁ →
        (tagBall r₁ r₁).indicator g z = g z := .of_forall fun z hz => indicator_of_mem hz g
  have hL := h.first.congr (zero _ _) openU (cut f)
  have hV := hv.congr (zero _ _) openU (cut v)
  have hW := hG.congr (zero _ _) openU (cut G)
  have first := jets _ _ _ hL
  have second := jets _ _ _ (h.second.congr (zero _ _) openU (cut f))
  have form := jets' _ _ _ hV
  have source := jetsW _ _ _ hW
  have le {x : ℝ} (hx : 0 ≤ x) (hxC : x ≤ C) : (x * B) ^ 2 ≤ (C * B) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hx hB) (mul_le_mul_of_nonneg_right hxC hB) 2
  refine ⟨L, W, V, ?_⟩
  exact
  { first := first.1
    first_bound := first.2.trans (le (h₀ _ _) h₁)
    second := second.1
    second_bound := second.2.trans (le (h₀ _ _) h₂)
    form := form.1
    form_bound := form.2.trans (le (h₀ _ _) h₃)
    image := by
      refine form.1.map_ae I (jet_lower first.1 (Nat.le_succ _) le_rfl) ?_
      filter_upwards [value, value', ae_lift d (angCoeff_indicator_map openU.measurableSet
        (hv.squareBound (zero _ _)) image ⟨d, α⟩)] with z h₁ h₂ h₃
      rw [h₁, h₂, map_smul, map_smul, h₃]
    source := source.1
    source_bound := source.2.trans (le (h₀ _ _) h₄)
    value := value
    source_value := valueW
    law := by
      intro A κ ζ μ Θ law
      obtain ⟨J, jet, same, bound⟩ := hL.mono subset_rfl (isLowerSet_tagOrder 2 2)
        (tagOrder_mono (Nat.le_add_left 2 q) le_rfl) le_rfl
      have eq := law J ((tagBall r₁ r₁).indicator v) jet (by rw [same]; exact cut f)
        ((hV.squareBound (zero _ _)).locallyL2 openU.measurableSet) (by
          filter_upwards [cut v, image] with z h h' hz
          rw [h hz, h' hz])
      refine lifted_law one hr bound (hV.squareBound (zero _ _)) (hW.squareBound (zero _ _)) ?_
        (by rw [same]; exact value) value' valueW ?_
      · filter_upwards [eq] with z h hz
        refine (h hz).trans ?_
        simp only [modeSource, indicator_of_mem hz]
      · have := derivatives B J (hL.mono subset_rfl (isLowerSet_tagOrder 2 2)
          (tagOrder_mono (Nat.le_add_left 2 q) le_rfl) le_rfl) (fun a ha => same ▸ jet.weak a ha)
          jet.mem
        rw [same]
        exact this }

end ThermalCrystals.Ground.LiftRegularity
