module

public import ThermalCrystals.Ground.HighDegreeTrace
public import ThermalCrystals.Ground.ModeSlice
public import ThermalCrystals.Ground.SecondTagCuspGaugeSobolev
public import ThermalCrystals.Ground.TwoTagLiftedForms
public import ThermalCrystals.Ground.TwoTagRegularity

/-! The high angular degrees of the two-tag column vanish at the first center to the order of the
lowest retained degree in H² of the second coordinate. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped InnerProductSpace
namespace ThermalCrystals.Ground

namespace LiftRegularity

attribute [local instance] InnerProductSpace.complexToReal

section Slices

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [TopologicalSpace.SeparableSpace H] in
/-- The partial waves of a multiple. -/
private theorem partialWave_const_smul (d : ℕ) (a : ℝ) (u : Phys → H) (x : Phys) :
    partialWave d (fun x => a • u x) x = a • partialWave d u x := by
  simp only [partialWave, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [angCoeff_radial (fun _ => a) (norm_nonneg x)]
  exact smul_comm _ _ _

/-- The tail of a column that is `exp (ζ ‖y‖) F(x, y)` near the two tags, read on the slices of the
first tag. -/
private theorem twoTagTail_gauged {v : Column 6 H} {F : Phys × Phys → H} {r ζ : ℝ} (d : ℕ)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
      v z = Real.exp (ζ * ‖tagY z‖) • F (jointTagCoords z)) :
    ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 r → ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r →
      Real.exp (-ζ * ‖y‖) • twoTagTail d v (jointTagCoords.symm (x, y)) =
        F (x, y) - ∑ e ∈ Finset.range d, partialWave e (fun x' => F (x', y)) x := by
  have waves := Measure.ae_ae_of_ae_prod (ae_lift 0 (ae_spheres same))
  have positive : ∀ᵐ x ∂(volume : Measure Phys), x ≠ 0 := Measure.ae_ne volume 0
  filter_upwards [ae_slices_of_ae (twoTagTail_slice d v), ae_slices_of_ae same, waves, positive]
    with x tail near waves x0 hx
  filter_upwards [tail, near, waves] with y tail near waves hy
  have hx' : ‖x‖ < r := mem_ball_zero_iff.mp hx
  have hy' : ‖y‖ < r := mem_ball_zero_iff.mp hy
  rw [tagX_jointTagCoords_symm, tagY_jointTagCoords_symm] at tail
  have value := near ⟨by rwa [tagX_jointTagCoords_symm], by rwa [tagY_jointTagCoords_symm]⟩
  rw [tagY_jointTagCoords_symm, jointTagCoords.apply_symm_apply] at value
  have wave (e : ℕ) : partialWave e (fun x' => v (jointTagCoords.symm (x', y))) x =
      Real.exp (ζ * ‖y‖) • partialWave e (fun x' => F (x', y)) x := by
    rw [← partialWave_const_smul]
    simp only [partialWave]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (angCoeff_congr_sphere ?_)
    refine waves.mono fun ω h => ?_
    have mem := (sphere_punctured (ρ := r) (norm_pos_iff.mpr x0) hx' hy' ω).1
    have := h mem
    rwa [tagY_jointTagCoords_symm, jointTagCoords.apply_symm_apply] at this
  rw [tail, value, Finset.sum_congr rfl fun e _ => wave e, ← Finset.smul_sum, ← smul_sub,
    smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

omit [TopologicalSpace.SeparableSpace H] in
/-- Without the weighted orders, the bounds of a tail are those of a jet across the axis. -/
theorem TailBound.jetBound {D : ℕ} {r B : ℝ} {f : Euclid 6 → H} (h : TailBound (D + 2) D r B f)
    (hf : LocallyL2 (tagBall r r) f) : JetBound (tagBall r r) (tagOrder (D + 2) 2) B f := by
  refine .of_each (isOpen_tagBall r r) (isLowerSet_tagOrder _ _) hf fun c hc => ?_
  obtain ⟨g, -, bound, weak⟩ := h c hc.1 hc.2
  have zero : orderX c - D - 2 = 0 := by have := hc.1; omega
  refine ⟨g, weak hc.1, .of_punctured ?_⟩
  simpa only [zero, pow_zero, one_smul] using bound

end Slices

/-- **The high degrees near the first tag.** If the part of degree at least `D` of the masked column
has the weighted Sobolev bounds, then it is at most `C ‖x‖ ^ D` in `H²_y`, also without the
gauge `exp (ζ ‖y‖)`. -/
theorem exists_tail_jets (D : ℕ) (ζ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (T : H →L[ℝ] H) (v : Column 6 H)
      (F : Phys × Phys → H) {B : ℝ}, TailBound (D + 2) D r B (maskedTail T D v) →
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
        v z = Real.exp (ζ * ‖tagY z‖) • F (jointTagCoords z)) →
      ∃ J : Phys → List (Fin 3) → Phys → H, ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 ρ →
        IsHilbertSobolevJetOn (ball (0 : Phys) ρ) 2 (J x) ∧
        (∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 ρ → J x [] y =
          T (F (x, y) - ∑ e ∈ Finset.range D, partialWave e (fun x' => F (x', y)) x)) ∧
        localJetNormSq (ball (0 : Phys) ρ) (J x) 2 ≤ (C * B * ‖x‖ ^ D) ^ 2 := by
  obtain ⟨r₁, hr₁, le, one⟩ : ∃ r₁ > (0:ℝ), r₁ ≤ r ∧ r₁ ≤ 1 :=
    ⟨min r 1, lt_min hr one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C₁, hC₁, slices⟩ := exists_tail_slices D (half_pos hr₁) (half_lt_self hr₁) one
  obtain ⟨C₂, hC₂, gauge, -⟩ :=
    logShellTrace_yCuspGauge_sobolevEquiv.{0} (-ζ) (r₁ / 2) (half_pos hr₁)
  refine ⟨r₁ / 2, half_pos hr₁, Real.sqrt C₂ * C₁, by positivity, ?_⟩
  intro H _ _ _ _ T v F B bound same
  have loc : LocallyL2 (tagBall r r) (maskedTail T D v) :=
    ((Lp.locallyL2 (twoTagTail D v)).fibre T).mono (subset_univ _)
  obtain ⟨K, jet, value, size⟩ := slices ((bound.jetBound loc).mono (tagBall_mono le le)
    (isLowerSet_tagOrder _ _) subset_rfl le_rfl) (maskedTail_fixed T v)
  choose J gauged jetJ sizeJ using fun x =>
    gauge H (K x) ⟨fun w hw => ((jet x).memLp w hw).restrict _,
      fun w hw φ hφ hc _ v => (jet x).weak w hw φ hφ hc v⟩
  have small : ball (0 : Phys) (r₁ / 2) ⊆ ball 0 r := ball_subset_ball (by linarith)
  refine ⟨J, ?_⟩
  filter_upwards [value, twoTagTail_gauged D same] with x value tail hx
  refine ⟨jetJ x, ?_, ?_⟩
  · filter_upwards [value hx, tail (small hx)] with y value tail hy
    rw [gauged x y hy, value hy, maskedTail, ← map_smul, tail (small hy)]
  · refine (sizeJ x).trans ((mul_le_mul_of_nonneg_left (size x) hC₂).trans_eq ?_)
    simp only [mul_pow, Real.sq_sqrt hC₂, mul_assoc]

end LiftRegularity

namespace GroundCell
open Interacting Transport LiftRegularity

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice}

/-- Uniform H² bounds of the high angular degrees, with scale, moment weights, smear, observation
radius and degree fixed before the cell size. -/
theorem exists_high_degree_bound (M : NeutralMotif Λ) {c R : Phys} (ne : c ≠ R) {δ : ℝ}
    (hδ : 0 < δ) (d₀ I₀ : ℕ) :
    ∃ a > (0:ℝ), ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ r_obs : ℝ, 0 < r_obs → r_obs < a →
    ∃ r > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q * l ^ 3), GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green →
      ∀ i ≤ I₀, ∀ p q : ℝ, |p| ≤ I₀ → |q| ≤ I₀ → Γ.HighDegreeBound hn c R
        (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ p q i)) (d₀ + 1) r C := by
  obtain ⟨a, ha, bounds⟩ := exists_two_tag_regularity M ne hδ d₀ I₀
  refine ⟨a, ha, fun η ρ hη hρ r_obs hro hroa => ?_⟩
  obtain ⟨r, hr, B, hB, L₀, bounds⟩ := bounds η hη hρ r_obs hro hroa
  obtain ⟨r', hr', C, hC, jets⟩ := exists_tail_jets (d₀ + 1) (centreCharge M R) hr
  refine ⟨r', hr', C * B, mul_nonneg hC hB, L₀, fun l hL hl Γ hn g i hi p q hp hq => ?_⟩
  obtain ⟨column, tails⟩ := bounds l hL hl Γ hn g
  refine jets _ _ (Γ.twoHoleChartColumn hn c R) (tails i hi p q hp hq (d₀ + 1) le_rfl) ?_
  rw [twoHoleSiteCharge_reducePosition] at column
  exact column

end GroundCell

end ThermalCrystals.Ground
