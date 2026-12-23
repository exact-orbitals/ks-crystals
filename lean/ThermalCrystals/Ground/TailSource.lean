module

public import ThermalCrystals.Ground.RegularPotentialTail

/-! # The source of the equation of an angular tail

The source of the column equation is the pole `(Z / ‖x‖) v` plus a regular potential `P v`. If the
tails of degree `e ≤ d` of the column vanish on the axis to the order `min J (e + 1)`, then the tail
of degree `d` of the source vanishes there to the order `min J (d + 1) - 1` (`exists_source_bound`).
The pole costs one order and the regular potential costs none. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {ρ σ B B' : ℝ} {d : ℕ} {f : Euclid 6 → H}

/-- The tail of degree `d` of the column `v` after the mask `K`. -/
def maskedTail (K : H →L[ℝ] H) (d : ℕ) (v : Column 6 H) (z : Euclid 6) : H := K (twoTagTail d v z)

/-- The tail of a masked function on a region. -/
theorem regionTail_fibre {U : Set (Euclid 6)} (mU : MeasurableSet U) (K : H →L[ℝ] H)
    (hf : SquareBound U B f) : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      regionTail U d (fun z => K (f z)) z = K (regionTail U d f z) := by
  have same : columnOn U (fun z => K (f z)) = K.compLpL 2 volume (columnOn U f) := by
    refine Lp.ext ?_
    filter_upwards [columnOn_ae hf mU, columnOn_ae (hf.fibre K (norm_nonneg K) le_rfl) mU,
      K.coeFn_compLpL (columnOn U f)] with z h₁ h₂ h₃
    rw [h₂, h₃, h₁]
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, map_zero]
  simp only [regionTail, same]
  exact twoTagTail_fibre K _

/-- On the region the tail of a masked column is the tail of its restriction. -/
theorem regionTail_masked {U : Set (Euclid 6)} (hU : TagProduct U) (K : H →L[ℝ] H) (v : Column 6 H) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      regionTail U d (fun z => K (v z)) z = maskedTail K d v z := by
  have hv := Lp.squareBound (U := U) v
  filter_upwards [regionTail_fibre (d := d) hU.measurableSet K hv,
    twoTagTail_local (d := d) hU (columnOn_eq hv hU.measurableSet)] with z h₁ h₂ hz
  rw [h₁, maskedTail, ← h₂ hz]
  rfl

/-- The tail commutes with the pole. -/
theorem regionTail_pole (Z : ℝ) (v : Column 6 H)
    (hp : SquareBound (punctured ρ σ) B fun z => (Z / ‖tagX z‖) • v z) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ σ →
      regionTail (punctured ρ σ) d (fun z => (Z / ‖tagX z‖) • v z) z =
        (Z / ‖tagX z‖) • twoTagTail d v z := by
  have mU := (isOpen_punctured ρ σ).measurableSet
  have hv := Lp.squareBound (U := punctured ρ σ) v
  have key := twoTagTail_radial d (η := fun r => Z / r) (measurable_const.div measurable_id)
    (u := columnOn (punctured ρ σ) v)
    (v := columnOn (punctured ρ σ) fun z => (Z / ‖tagX z‖) • v z) (by
      filter_upwards [columnOn_ae hv mU, columnOn_ae hp mU] with z h₁ h₂
      rw [h₁, h₂]
      by_cases hz : z ∈ punctured ρ σ
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero])
  filter_upwards [key, twoTagTail_local (d := d) (tagProduct_punctured ρ σ) (columnOn_eq hv mU)]
    with z h₁ h₂ hz
  rw [regionTail, h₁, h₂ hz]

/-- The masked tail of the pole. -/
private theorem exists_pole_bound.{u} (p s : ℕ) (c Z : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ρ σ B : ℝ} {q : ℤ} {A : H →L[ℝ] H} {f : Euclid 6 → H}, ‖A‖ ≤ c → Weighted ρ σ q p s B f →
        Weighted ρ σ (q - 1) p s (C * B) fun z => (Z / ‖tagX z‖) • A (f z) := by
  obtain ⟨C, hC, pole⟩ := exists_homogeneous_bound.{u} (g := fun x : Phys => Z / ‖x‖) (a := -1)
    (contDiffOn_const.div (contDiff_id.contDiffOn.norm ℝ fun _ hy => hy)
      fun _ hy => norm_ne_zero_iff.mpr hy)
    (fun t ht y _ => by
      rw [norm_smul, Real.norm_of_nonneg ht.le, zpow_neg_one]
      field_simp) p s
  refine ⟨C * c, mul_nonneg hC hc, ?_⟩
  intro H _ _ _ ρ σ B q A f hA h
  rw [mul_assoc]
  exact pole (h.fibre A hc hA)

/-- The masked tail of the source is the pole times the tail plus the tail of the regular part. -/
private theorem source_value {B₀ B₁ M : ℝ} {R : ℕ} {K K' A : H →L[ℝ] H} {P : Euclid 6 → H →L[ℝ] H}
    {m : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] H} {v : Column 6 H} {Z : ℝ} (hM : 0 ≤ M)
    (factor : ∀ f, K f = A (K' f)) (split : ∀ z ∈ tagBall ρ σ, ∀ f, K (P z f) = m 0 z (K' f))
    (hm : SmoothFamily (tagBall ρ σ) R M m)
    (hp : SquareBound (punctured ρ σ) B₀ fun z => (Z / ‖tagX z‖) • v z)
    (hP : SquareBound (punctured ρ σ) B₁ fun z => P z (v z)) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ σ →
      K (regionTail (punctured ρ σ) d (fun z => (Z / ‖tagX z‖) • v z + P z (v z)) z) =
        (Z / ‖tagX z‖) • A (maskedTail K' d v z) +
          regionTail (punctured ρ σ) d (fun z => m 0 z (K' (v z))) z := by
  have mU := (isOpen_punctured ρ σ).measurableSet
  have hv := Lp.squareBound (U := punctured ρ σ) v
  have same := regionTail_congr (d := d) (hP.fibre K (norm_nonneg _) le_rfl)
    ((hv.fibre K' (norm_nonneg _) le_rfl).smooth hm hM) mU
    (.of_forall fun z hz => split z hz.1 (v z))
  filter_upwards [regionTail_add (d := d) hp hP mU, regionTail_pole (d := d) Z v hp,
    regionTail_fibre (d := d) mU K hP] with z h₁ h₂ h₃ hz
  rw [h₁, map_add, h₂ hz, map_smul, factor, ← h₃, same]
  rfl

/-- **The source of a tail.** -/
theorem exists_source_bound.{u} (J p s d : ℕ) (c M Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {ρ σ B B₀ B₁ : ℝ} {R : ℕ} {K K' A : H →L[ℝ] H}
      {P : Euclid 6 → H →L[ℝ] H} {m : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] H} {v : Column 6 H},
      0 < ρ → ρ ≤ 1 → ‖A‖ ≤ c → (∀ f, K f = A (K' f)) →
      (∀ z ∈ tagBall ρ σ, ∀ f, K (P z f) = m 0 z (K' f)) → p + s + d ≤ R →
      SmoothFamily (tagBall ρ σ) R M m →
      SquareBound (punctured ρ σ) B₀ (fun z => (Z / ‖tagX z‖) • v z) →
      SquareBound (punctured ρ σ) B₁ (fun z => P z (v z)) →
      (∀ e ≤ d, Weighted ρ σ (min J (e + 1) : ℕ) p s B (maskedTail K' e v)) →
        Weighted ρ σ ((min J (d + 1) : ℕ) - 1) p s (C * B) fun z =>
          K (regionTail (punctured ρ σ) d (fun z => (Z / ‖tagX z‖) • v z + P z (v z)) z) := by
  obtain ⟨C₁, hC₁, pole⟩ := exists_pole_bound.{u} p s c Z hc
  obtain ⟨C₂, hC₂, regular⟩ := exists_regular_tail.{u} J p s d
  refine ⟨C₁ + C₂ * M, by positivity, ?_⟩
  intro H _ _ _ _ ρ σ B B₀ B₁ R K K' A P m v hρ hρ₁ hA factor split hR hm hp hP h
  have hv := Lp.squareBound (U := punctured ρ σ) v
  have one := pole hA (h d le_rfl)
  have two := regular hρ hρ₁ hM hR hm (hv.fibre K' (norm_nonneg _) le_rfl) fun e he =>
    (h e he).congr (regionTail_masked (tagProduct_punctured ρ σ) K' v)
  refine ((one.add (two.lower hρ₁ (sub_le_self _ zero_le_one))).congr
    (source_value hM factor split hm hp hP)).mono le_rfl le_rfl le_rfl le_rfl ?_
  linarith

end ThermalCrystals.Ground.LiftRegularity
