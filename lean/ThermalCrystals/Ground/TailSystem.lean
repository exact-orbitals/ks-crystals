module

public import ThermalCrystals.Ground.TailEquation
public import ThermalCrystals.Ground.TailSource
public import ThermalCrystals.Ground.TailGain
public import ThermalCrystals.Ground.LiftSecondTagForm

/-! # The two-tag column with its masks and potentials

`TwoTagSystem` collects the data of the column equation near a pair of tags: a chain of masks `K 0,
K 1, …`, the pole of the first tag, the regular potential and the drift of the second tag. For every
degree `d` the energy step gives one more derivative of the tail of degree `d` with one mask more,
on a ball (`exists_tail_ball_gain`) and with a weight (`exists_tail_annular_gain`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

section Column

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The pole of the first tag is square integrable on bounded sets. -/
theorem exists_pole_squareBound (I : F →L[ℝ] H) (w : energyGraph 6 I) (Z ρ σ : ℝ) :
    ∃ B : ℝ, SquareBound (punctured ρ σ) B fun z => (Z / ‖tagX z‖) • energyValue I w z := by
  obtain ⟨Λ, χ, ψ, -, one⟩ := exists_ball_cutoffs (lt_add_one ρ) (lt_add_one σ)
  have hardy := (hardy_tagX (U := univ) (Lp.locallyL2 (energyValue I w))
    (fun k => Lp.locallyL2 (energyGradient I (letterX k) w)) fun k =>
      hasWeakDerivative_single.mpr fun φ _ => (HasCoordinateDerivative.of_weakGradient
        (energyValue_gradient I w) (letterX k)).weak φ).1
  have := (SquareBound.of_cutFunction hardy (subset_univ (tsupport (⇑χ)))
    (isOpen_tagBall ρ σ).measurableSet one le_rfl).mono (Q' := punctured ρ σ) inter_subset_left
        le_rfl
  refine ⟨_, (this.fibre (Z • ContinuousLinearMap.id ℝ H) (norm_nonneg _) le_rfl).congr
    (.of_forall fun z => ?_)⟩
  rw [div_eq_mul_inv, mul_smul]
  rfl

end Column

/-- The column equation near two tags. -/
structure TwoTagSystem {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (I : F →L[ℝ] H)
    (N : H →L[ℝ] H) (K : ℕ → H →L[ℝ] H) (L R : ℕ) (ρ σ c M κ ζ Z : ℝ) (w : energyGraph 6 I) where
  /-- The regular potential. -/
  regularField : Euclid 6 → H →L[ℝ] H
  /-- The derivatives of the masked regular potentials. -/
  regularFamily : ℕ → Multiset (Fin 6) → Euclid 6 → H →L[ℝ] H
  /-- A bound for the regular potential before the masks. -/
  size : ℝ
  size_nonneg : 0 ≤ size
  injective : Function.Injective I
  contractive : ∀ f, ‖I f‖ ≤ ‖f‖
  mask : ∀ j < L, MaskStep I N (K (j + 1)) (K j) c
  regular : ∀ j < L, SmoothFamily (tagBall ρ σ) R M (regularFamily j)
  regular_mask : ∀ j < L, ∀ z ∈ tagBall ρ σ, ∀ f,
    K (j + 1) (regularField z f) = regularFamily j 0 z (K j f)
  regular_cont : ContinuousOn regularField (tagBall ρ σ)
  regular_bound : ∀ z ∈ tagBall ρ σ, ‖regularField z‖ ≤ size
  equation : ColumnEquation I N (tagBall ρ σ) κ ζ (fun z =>
    (Z / ‖tagX z‖) • energyValue I w z + regularField z (energyValue I w z)) w

namespace TwoTagSystem

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
  {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ}
  {ρ σ ρ' σ' c M κ ζ Z : ℝ} {w : energyGraph 6 I}

/-- The source of the column equation. -/
def source (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (z : Euclid 6) : H :=
  (Z / ‖tagX z‖) • energyValue I w z + S.regularField z (energyValue I w z)

/-- The system on a smaller ball. -/
def mono (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (hρ : ρ' ≤ ρ) (hσ : σ' ≤ σ) :
    TwoTagSystem I N K L R ρ' σ' c M κ ζ Z w :=
  have sub := tagBall_mono hρ hσ
  { S with
    regular := fun j hj => ⟨fun b hb => ((S.regular j hj).cont b hb).mono sub,
      fun b hb z hz => (S.regular j hj).bound b hb z (sub hz),
      fun i b hb z hz => (S.regular j hj).deriv i b hb z (sub hz)⟩
    regular_mask := fun j hj z hz => S.regular_mask j hj z (sub hz)
    regular_cont := S.regular_cont.mono sub
    regular_bound := fun z hz => S.regular_bound z (sub hz)
    equation := S.equation.mono sub (.of_forall fun _ _ => rfl) }

theorem regular_squareBound (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) :
    SquareBound (punctured ρ σ) (S.size * ‖energyValue I w‖) fun z =>
      S.regularField z (energyValue I w z) := by
  have openU := isOpen_punctured ρ σ
  refine (Lp.squareBound (energyValue I w)).of_norm_le S.size_nonneg ?_ ?_
  · exact ((Lp.locallyL2 _).field openU
      (S.regular_cont.mono inter_subset_left)).aestronglyMeasurable openU
  · filter_upwards [ae_restrict_mem openU.measurableSet] with z hz
    exact (S.regularField z).le_of_opNorm_le (S.regular_bound z hz.1) _

theorem tail_equation (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (d : ℕ) :
    ColumnEquation I N (tagBall ρ σ) κ ζ (regionTail (punctured ρ σ) d S.source)
      (tailEnergy I d w) := by
  obtain ⟨B, hB⟩ := exists_pole_squareBound I w Z ρ σ
  exact S.equation.tail (hB.add S.regular_squareBound)

end TwoTagSystem

/-- The masked source of the tail of degree `d`. -/
theorem exists_system_source.{u, v} (J p s d : ℕ) (c M Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {ρ σ κ ζ B : ℝ}
      {w : energyGraph 6 I} (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (j : ℕ), j < L →
      0 < ρ → ρ ≤ 1 → p + s + d ≤ R →
      (∀ e ≤ d, Weighted ρ σ (min J (e + 1) : ℕ) p s B (maskedTail (K j) e (energyValue I w))) →
        Weighted ρ σ ((min J (d + 1) : ℕ) - 1) p s (C * B) fun z =>
          K (j + 1) (regionTail (punctured ρ σ) d S.source z) := by
  obtain ⟨C, hC, bound⟩ := exists_source_bound.{u} J p s d c M Z hc hM
  refine ⟨C, hC, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R ρ σ κ ζ B w S j hj hρ hρ₁ hR h
  obtain ⟨B₀, hB₀⟩ := exists_pole_squareBound I w Z ρ σ
  have mask := S.mask j hj
  exact bound hρ hρ₁ mask.factor_norm mask.split (S.regular_mask j hj) hR (S.regular j hj) hB₀
    S.regular_squareBound h

/-- **The gain for a tail on a ball.** -/
theorem exists_tail_ball_gain.{u, v} (J p s d m t p' : ℕ) (ht : t ≤ 1) (hp : p' ≤ p)
    (hJ : (p' : ℤ) ≤ (min J (d + 1) : ℕ) - 1) {ρ₀ ρ₁ σ₀ σ₁ : ℝ} (hρ : ρ₀ < ρ₁) (hσ : σ₀ < σ₁)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₁ ≤ 1) (c M κ ζ Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ}
      {w : energyGraph 6 I} (_ : TwoTagSystem I N K L R ρ₁ σ₁ c M κ ζ Z w) (j : ℕ), j < L →
      p + s + d ≤ R →
      (∀ e ≤ d, Weighted ρ₁ σ₁ (min J (e + 1) : ℕ) p s B (maskedTail (K j) e (energyValue I w))) →
      JetBound (tagBall ρ₁ σ₁) (tagOrder m (t + 1)) B (maskedTail (K j) d (energyValue I w)) →
      ∀ a ∈ tagOrder m (t + 1), ∀ i b, a = i ::ₘ b → b ∈ tagOrder p' s → ∀ k, ∃ v,
        HasWeakDerivative (tagBall ρ₀ σ₀) (k ::ₘ a) (maskedTail (K (j + 1)) d (energyValue I w)) v ∧
          SquareBound (tagBall ρ₀ σ₀) (C * B) v := by
  obtain ⟨C₁, hC₁, source⟩ := exists_system_source.{u, v} J p s d c M Z hc hM
  obtain ⟨C₂, hC₂, gain⟩ := exists_ball_gain.{u, v} m t ht hρ hσ c κ ζ
  refine ⟨C₂ * (1 + C₁), by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S j hj hR h ball a ha i b split hb k
  have hB := (h d le_rfl).nonneg
  have hG := (source S j hj hρ₁ hρ₂ hR h).jetBound hρ₂ hp hJ
  have value (K : H →L[ℝ] H) : (fun z => K (energyValue I (tailEnergy I d w) z)) =
      maskedTail K d (energyValue I w) := by
    funext z
    rw [tailEnergy_value, maskedTail]
  have le₁ : B ≤ (1 + C₁) * B := le_mul_of_one_le_left hB (by linarith)
  have le₂ : C₁ * B ≤ (1 + C₁) * B := mul_le_mul_of_nonneg_right (by linarith) hB
  have key := gain (w := tailEnergy I d w) S.injective S.contractive (S.mask j hj)
    (S.tail_equation d)
    (by positivity : 0 ≤ (1 + C₁) * B)
    (by rw [value]; exact ball.mono subset_rfl (isLowerSet_tagOrder _ _) subset_rfl le₁)
    (hG.mono subset_rfl (isLowerSet_tagOrder _ _) subset_rfl le₂) a ha i b split hb k
  rw [value] at key
  obtain ⟨v, weak, bound⟩ := key
  exact ⟨v, weak, bound.mono subset_rfl (by rw [mul_assoc])⟩

/-- **The gain for a tail with a weight.** -/
theorem exists_tail_annular_gain.{u, v} (d p : ℕ) {ρ σ₀ σ₁ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hσ : σ₀ < σ₁) (c M κ ζ Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ}
      {w : energyGraph 6 I} (_ : TwoTagSystem I N K L R ρ σ₁ c M κ ζ Z w) (j : ℕ), j < L →
      d + p + 2 + 2 + d ≤ R →
      (∀ e ≤ d, Weighted ρ σ₁ (min (d + p + 2) (e + 1) : ℕ) (d + p + 2) 2 B
        (maskedTail (K j) e (energyValue I w))) →
      (∀ a, orderX a = d + p + 2 → orderY a ≤ 2 → ∃ f,
        HasWeakDerivative (punctured ρ σ₁) a (maskedTail (K j) d (energyValue I w)) f ∧
          SquareBound (punctured ρ σ₁) B fun z => ‖tagX z‖ ^ p • f z) →
      ∀ a, orderX a = d + p + 2 → orderY a ≤ 2 → ∀ k, ∃ v,
        HasWeakDerivative (punctured (ρ / 2) σ₀) (k ::ₘ a)
          (maskedTail (K (j + 1)) d (energyValue I w)) v ∧
          SquareBound (punctured (ρ / 2) σ₀) (C * B) fun z => ‖tagX z‖ ^ (p + 1) • v z := by
  obtain ⟨C₁, hC₁, source⟩ := exists_system_source.{u, v} (d + p + 2) (d + p + 2) 2 d c M Z hc hM
  obtain ⟨C₂, hC₂, gain⟩ := exists_annular_gain.{u, v} (d + p + 2) p (by omega) hρ hρ₁ hσ c κ ζ
  refine ⟨C₂ * (1 + C₁), by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S j hj hR h top a ha ha' k
  have hB := (h d le_rfl).nonneg
  have hG := source S j hj hρ hρ₁ hR h
  have value (K : H →L[ℝ] H) : (fun z => K (energyValue I (tailEnergy I d w) z)) =
      maskedTail K d (energyValue I w) := by
    funext z
    rw [tailEnergy_value, maskedTail]
  have le₁ : B ≤ (1 + C₁) * B := le_mul_of_one_le_left hB (by linarith)
  have le₂ : C₁ * B ≤ (1 + C₁) * B := mul_le_mul_of_nonneg_right (by linarith) hB
  have key := gain (w := tailEnergy I d w) (l := d + p + 2)
    (r := (min (d + p + 2) (d + 1) : ℕ) - 1) S.injective S.contractive (S.mask j hj)
    ((S.tail_equation d).mono inter_subset_left (.of_forall fun _ _ => rfl))
    (by rw [value]; exact (h d le_rfl).mono le_rfl le_rfl le_rfl le_rfl le₁)
    (fun b hb hb' => by
      rw [value]
      obtain ⟨f, hf, bound⟩ := top b hb hb'
      exact ⟨f, hf, bound.mono subset_rfl le₁⟩) (by omega) (by omega)
    (hG.mono le_rfl le_rfl le_rfl le_rfl le₂) a ha ha' k
  rw [value] at key
  obtain ⟨v, weak, bound⟩ := key
  exact ⟨v, weak, bound.mono subset_rfl (by rw [mul_assoc])⟩

end ThermalCrystals.Ground.LiftRegularity
