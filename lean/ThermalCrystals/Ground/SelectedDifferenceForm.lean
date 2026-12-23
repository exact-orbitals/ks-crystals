module

public import ThermalCrystals.Ground.SelectedSpectatorKinetic
public import ThermalCrystals.Ground.SelectedSecondDerivative
public import ThermalCrystals.WeightedTaggedHessianBound

/-! # The energy form of a first difference

Let a vector vanish near the hole, unless the first spectator is in a fixed ball, and be
antisymmetric in the other spectators. For a small displacement of the first spectator its
first difference has the same properties. The form of the difference is bounded below by half
of the squared gradient, up to the squared displacement times the gradient weighted by the
count of the other spectators.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator Transport SmoothMultiplier ForceBalance LocalEnergy RadialCountCutoff
  FieldWeightedJets

variable {S : Lattice} {n : ℕ}

theorem fermionPerm_tagTranslate {τ : Equiv.Perm (Fin n)} {i : Fin n} (hτ : τ i = i) (h : Phys)
    (v : SpaceSpinL2 S n) :
    fermionPerm S τ (tagTranslate S i h v) = tagTranslate S i h (fermionPerm S τ v) := by
  have comm (q : SectorConfig n) : sectorDisplace S (Pi.single i h) (q ∘ τ) =
      sectorDisplace S (Pi.single i h) q ∘ τ := by
    funext j
    have e : (Pi.single i h : Fin n → Phys) (τ j) = (Pi.single i h : Fin n → Phys) j := by
      by_cases hj : j = i
      · rw [hj, hτ]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne fun h' => hj (τ.injective (h'.trans hτ.symm))]
    simp only [sectorDisplace, Function.comp_apply, e]
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae τ (tagTranslate S i h v),
    (perm_preserving S τ).quasiMeasurePreserving.ae
      (sectorTranslate_apply_ae S (Pi.single i h) v),
    sectorTranslate_apply_ae S (Pi.single i h) (fermionPerm S τ v),
    (sectorDisplace_preserving S (Pi.single i h)).quasiMeasurePreserving.ae
      (fermionPerm_apply_ae τ v)] with q h₁ h₂ h₃ h₄
  refine h₁.trans (h₂.trans ?_)
  rw [comm]
  exact h₄.symm.trans h₃.symm

/-- A multiplier that does not depend on particle `i` commutes with its translations. -/
theorem mult_tagTranslate {g : Rep n} {i : Fin n} (hg : IndependentOf S i g) (h : Phys)
    (v : SpaceSpinL2 S n) : mult S g (tagTranslate S i h v) = tagTranslate S i h (mult S g v) := by
  apply Lp.ext
  filter_upwards [mult_ae S g (tagTranslate S i h v), sectorTranslate_apply_ae S (Pi.single i h) v,
    sectorTranslate_apply_ae S (Pi.single i h) (mult S g v),
    (sectorDisplace_preserving S (Pi.single i h)).quasiMeasurePreserving.ae
      (mult_ae S g v)] with q h₁ h₂ h₃ h₄
  refine h₁.trans ((congrArg _ h₂).trans (Eq.symm (h₃.trans (h₄.trans ?_))))
  rw [hg]

variable {P : WeightedDerivatives.Profile S} {A : ℝ}

theorem otherCount_independent (f : C(Cell, ℝ)) (i : Fin n) :
    IndependentOf S i (otherCount f i) := by
  intro h q
  rw [otherCount_apply, otherCount_apply]
  exact congrArg _ (Finset.sum_congr rfl fun j hj =>
    congrArg f (sectorDisplace_single_of_ne (Finset.ne_of_mem_erase hj) h q))

theorem otherCountJet_self (i : Fin n) (d : Fin 3) : (otherCountJet P i).d i d = 0 := by
  ext q
  simp only [otherCountJet, ContinuousMap.sum_apply, ContinuousMap.zero_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp [tagCutJet, Finset.ne_of_mem_erase hj]

/-- A count with one factor for the selected particle is at most twice the smooth count of
the others. -/
theorem one_add_electronCount_le (hP : ProfileBound P A) {B : Set Cell}
    (hB : ∀ θ ∈ B, P.val θ = 1) (i : Fin n) (q : SectorConfig n) :
    1 + electronCount B q ≤ 2 * otherCount P.val i q := by
  have h1 := hP.otherCount_ge_one i q
  have : electronCount B q ≤ otherCount P.val i q := by
    rw [electronCount_eq_sum, otherCount_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine add_le_add (indicator_le_self' (fun _ _ => zero_le_one) _)
      (Finset.sum_le_sum fun j _ => ?_)
    by_cases hj : (q j).1 ∈ B
    · rw [indicator_of_mem hj, hB _ hj]
    · rw [indicator_of_notMem hj]
      exact hP.nonneg _
  linarith

/-- The count weight of a first difference costs one gradient with the same weight. -/
theorem integral_count_difference_le (hP : ProfileBound P A) {B : Set Cell}
    (hBm : MeasurableSet B) (hB : ∀ θ ∈ B, P.val θ = 1) (i : Fin n) (h : Phys)
    {v : SpaceSpinL2 S n} (hv : sectorMemH2 S v) :
    ∫ q, (1 + electronCount B q) ^ 2 * ‖(v - tagTranslate S i h v) q‖ ^ 2 ∂fermionConfigMeasure S n ≤
      ‖h‖ ^ 2 * (4 * ∑ d, ‖mult S (otherCount P.val i) (hardySectorGradient S v i d)‖ ^ 2) := by
  let g := otherCount P.val i
  obtain ⟨hgv, -⟩ := graph_mult S (otherCountJet P i) v hv
  have deriv (d : Fin 3) : hardySectorGradient S (mult S g v) i d =
      mult S g (hardySectorGradient S v i d) := by
    have h := (directional_product S (otherCountJet P i) v hv i d).1
    rw [otherCountJet_self] at h
    refine h.trans ?_
    have z : mult S (0 : Rep n) v = 0 := by
      apply Lp.ext
      filter_upwards [mult_ae S (0 : Rep n) v, Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S n)]
        with q h₁ h₂
      rw [h₁, h₂]
      simp
    rw [z, zero_add]
    rfl
  have step := norm_sub_tagTranslate_sq_le i h
    (sectorCoeff_hardySectorGradient S (mult S g v) hgv.memH1 i)
  rw [← mult_tagTranslate (otherCount_independent P.val i), ← map_sub, norm_sq_mult] at step
  simp only [deriv] at step
  calc _ ≤ ∫ q, 4 * (g q ^ 2 * ‖(v - tagTranslate S i h v) q‖ ^ 2) ∂fermionConfigMeasure S n := by
        refine integral_mono (integrable_count_pow _ hBm 2 _)
          ((integrable_symbol_sq g _).const_mul 4) fun q => ?_
        have h₁ := one_add_electronCount_le hP hB i q
        have h₂ := pow_le_pow_left₀ (by have := electronCount_nonneg B q; linarith) h₁ 2
        calc _ ≤ (2 * g q) ^ 2 * ‖(v - tagTranslate S i h v) q‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
          _ = _ := by ring
    _ ≤ _ := by
        rw [integral_const_mul]
        linarith

end ThermalCrystals.Ground
