import ThermalCrystals.Ground.TwoHoleAmplitudeEwald
import ThermalCrystals.Ground.TwoHoleAmplitudeGradient

/-! # Physical field and amplitude gradient estimates on two observation patches -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff BigOperators
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private greenProjection_add greenProjection_sub from ThermalCrystals.GreenLocalRepresentative

/-- For every physical observation radius, the squared Hessian of the actual single-electron
field is bounded by the smooth periodic weight of that hole. The constant precedes the
supercell, Green representative, centre, observation and electron. -/
theorem twoHoleElectronKernel_on_patch (Λ : Lattice) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) (r : ℝ) :
    ∃ C ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) {H : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) H → ∀ (c t y : Phys), t ∈ closedBall c r →
      let S := Λ.supercell l hl
      ‖fderiv ℝ (twoHoleElectronKernel S H η) (t-y)‖^2 ≤
        C * twoHoleCountKernel l (greenProjection S c) (greenProjection S y) := by
  obtain ⟨B,hB,L,tail⟩ := twoHoleElectronKernel_uniform_tail Λ η hη
  let D := (1+2*(Real.pi*‖toCoordCLM Λ‖)^2*(1+r^2))^3
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨B*(8+D),by positivity,L,?_⟩
  intro l hLl hl H hH c t y ht
  let S := Λ.supercell l hl
  obtain ⟨v, hv, _, hb⟩ := tail l hLl hl hH (t-y)
  have move : greenProjection S (t+ -v) = greenProjection S y := by
    rw [← sub_eq_add_neg, greenProjection_sub, hv, greenProjection_sub]; abel
  have hpoint := twoHoleCountKernel_ge_on_patch Λ l hl c t (-v) ht
  change _ ≤ D*twoHoleCountKernel l (greenProjection S c) (greenProjection S (t+ -v)) at hpoint
  rw [norm_neg, move] at hpoint
  refine hb.trans ?_
  calc
    _ ≤ B * (8 * twoHoleCountKernel l (greenProjection S c) (greenProjection S y) +
              D * twoHoleCountKernel l (greenProjection S c) (greenProjection S y)) :=
      mul_le_mul_of_nonneg_left (add_le_add (twoHoleCountKernel_ge_supercell_background l hl _ _) hpoint) hB
    _ = _ := by ring

/-- **Spectator gradient bounds.** The same fixed constant bounds the sum
of squared spectator derivatives of the actual field at every point of either patch,
and the squared gradient of its two-patch amplitude after multiplying by twice
the total observation volume. Both bounds hold for every spectator configuration. -/
theorem twoHole_physical_field_gradients (Λ : Lattice) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) (r₁ r₂ : ℝ) :
    ∃ C ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) {H : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) H → ∀ (c R : Phys) {O V : Set Phys},
      IsCompact O → IsCompact V → O ⊆ closedBall c r₁ → V ⊆ closedBall R r₂ →
      ∀ {I J : Phys → Phys}, ContDiffOn ℝ 1 I O → ContDiffOn ℝ 1 J V → ∀ {n : ℕ} (q : Fin n → Phys),
      let S := Λ.supercell l hl
      let count := twoHoleCountMajorant l (greenProjection S c) (greenProjection S R) (fun i => greenProjection S (q i))
      let F := twoHoleFrozenField S H η I (n := n)
      let G := twoHoleFrozenField S H η J (n := n)
      let amplitude := twoHoleFieldAmplitude O V F G
      (∀ t ∈ O, ∑ i, ‖fderiv ℝ (fun z => F (Function.update q i z) t) (q i)‖^2 ≤ C * count) ∧
      (∀ t ∈ V, ∑ i, ‖fderiv ℝ (fun z => G (Function.update q i z) t) (q i)‖^2 ≤ C * count) ∧
      (∀ i, DifferentiableAt ℝ (fun z => amplitude (Function.update q i z)) (q i)) ∧
      (∑ i, ‖fderiv ℝ (fun z => amplitude (Function.update q i z)) (q i)‖^2) ≤
        2 * ((volume O).toReal + (volume V).toReal) * (C * count) := by
  let r := max r₁ r₂
  obtain ⟨C,hC,L,one⟩ := twoHoleElectronKernel_on_patch Λ η hη r
  refine ⟨C,hC,L,?_⟩
  intro l hlL hl H hH c R O V hO hV subO subV I J hI hJ n q
  let S := Λ.supercell l hl
  let W (z : Phys) (i : Fin n) := twoHoleCountKernel l (greenProjection S z) (greenProjection S (q i))
  have kernel (t : Phys) (ht : t ∈ O ∪ V) (i : Fin n) :
      ‖fderiv ℝ (twoHoleElectronKernel S H η) (t-q i)‖^2 ≤ C * (W c i + W R i) := by
    rcases ht with ho | hv
    · exact (one l hlL hl hH c t (q i) (closedBall_subset_closedBall (le_max_left r₁ r₂) (subO ho))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (twoHoleCountKernel_pos ..).le) hC)
    · exact (one l hlL hl hH R t (q i) (closedBall_subset_closedBall (le_max_right r₁ r₂) (subV hv))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (twoHoleCountKernel_pos ..).le) hC)
  refine ⟨fun t ht => twoHoleFrozenField_gradient_le_count Λ l hl hH η I c R t q hC (kernel t (Or.inl ht)),
    fun t ht => twoHoleFrozenField_gradient_le_count Λ l hl hH η J c R t q hC (kernel t (Or.inr ht)), ?_⟩
  exact twoHoleFrozenFieldAmplitude_gradient Λ l hl hH η hO hV hI hJ c R q hC kernel

end ThermalCrystals.Ground
