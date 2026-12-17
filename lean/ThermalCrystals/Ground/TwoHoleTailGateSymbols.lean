import ThermalCrystals.Ground.GenericTwoTagExteriorEnergy
import ThermalCrystals.Ground.TwoHoleTailWeights

/-!
# Pointwise symbol bounds for the nested two-hole masks

The smooth two-hole factor at scale `δ` vanishes within distance `2δ` of either hole and
equals one beyond `4δ`. So the factor at scale `δ/2` equals one wherever the factor at scale
`δ` or its derivative is nonzero. This gives, at every configuration,

* `mask_δ ≤ mask_{δ/2}`;
* `Σ |∂ mask_δ|² ≤ B · mask_{δ/2}²`, with `B` the uniform global bound of
  `twoHoleSmoothFirstDerivatives_bound`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private greenProjection_openQuotient greenProjection_zero from ThermalCrystals.GreenLocalRepresentative
open private factorDerivative from ThermalCrystals.Ground.GenericTwoTagExteriorMask

/-- The two-hole factor at scale `δ` vanishes near either hole. -/
theorem twoHoleFactor_eq_zero_of_near {c R θ : Cell} {δ : ℝ} (hδ : 0 < δ)
    (h : dist c θ < 2*δ ∨ dist R θ < 2*δ) : twoHoleFactor c R δ θ = 0 := by
  rcases h with h | h
  · rw [twoHoleFactor, holeFactor_eq_zero hδ h, zero_mul]
  · rw [twoHoleFactor, holeFactor_eq_zero hδ h, mul_zero]

/-- The two-hole factor at scale `δ/2` is one away from both `2δ`-holes. -/
theorem twoHoleFactor_half_eq_one {c R θ : Cell} {δ : ℝ} (hδ : 0 < δ)
    (hc : 2*δ ≤ dist c θ) (hR : 2*δ ≤ dist R θ) : twoHoleFactor c R (δ/2) θ = 1 := by
  rw [twoHoleFactor, holeFactor_eq_one (by positivity) (by linarith),
    holeFactor_eq_one (by positivity) (by linarith), mul_one]

/-- Where the half-scale factor is not one, a point lies inside a `2δ`-hole. -/
theorem near_of_half_ne_one {c R θ : Cell} {δ : ℝ} (hδ : 0 < δ)
    (h : twoHoleFactor c R (δ/2) θ ≠ 1) : dist c θ < 2*δ ∨ dist R θ < 2*δ := by
  by_contra k
  push Not at k
  exact h (twoHoleFactor_half_eq_one hδ k.1 k.2)

/-- The factor is pointwise below the half-scale factor. -/
theorem twoHoleFactor_le_half (c R θ : Cell) {δ : ℝ} (hδ : 0 < δ) :
    twoHoleFactor c R δ θ ≤ twoHoleFactor c R (δ/2) θ := by
  by_cases h : twoHoleFactor c R (δ/2) θ = 1
  · rw [h]; exact (twoHoleFactor_mem c R δ θ).2
  · rw [twoHoleFactor_eq_zero_of_near hδ (near_of_half_ne_one hδ h)]
    exact (twoHoleFactor_mem c R (δ/2) θ).1

/-- The mask is pointwise below the half-scale mask. -/
theorem twoHoleSmoothRep_le_half (n : ℕ) (c R : Cell) {δ : ℝ} (hδ : 0 < δ) (q : SectorConfig n) :
    twoHoleSmoothRep n c R δ q ≤ twoHoleSmoothRep n c R (δ/2) q :=
  show ∏ i, twoHoleFactor c R δ (q i).1 ≤ ∏ i, twoHoleFactor c R (δ/2) (q i).1 from
    Finset.prod_le_prod₀ (fun _ _ => (twoHoleFactor_mem c R δ _).1)
      (fun _ _ => twoHoleFactor_le_half c R _ hδ)

theorem twoHoleSmoothRep_nonneg (n : ℕ) (c R : Cell) (δ : ℝ) (q : SectorConfig n) :
    0 ≤ twoHoleSmoothRep n c R δ q :=
  show 0 ≤ ∏ i, twoHoleFactor c R δ (q i).1 from Finset.prod_nonneg fun _ _ => (twoHoleFactor_mem c R δ _).1

/-- The one-direction factor derivative vanishes inside either `2δ`-hole. -/
theorem factorDerivative_eq_zero_of_near (S : Lattice) {c R θ : Cell} {δ : ℝ} (hδ : 0 < δ) (j : Fin 3)
    (h : dist c θ < 2*δ ∨ dist R θ < 2*δ) : factorDerivative S c R δ j θ = 0 := by
  let γ : ℝ → Cell := fun t => greenProjection S (t • EuclideanSpace.single j 1) + θ
  have cont : Continuous γ :=
    ((greenProjection_openQuotient S).continuous.comp (continuous_id.smul continuous_const)).add continuous_const
  have γ0 : γ 0 = θ := by simp [γ, greenProjection_zero]
  have near : ∀ᶠ t in 𝓝 (0:ℝ), dist c (γ t) < 2*δ ∨ dist R (γ t) < 2*δ := by
    rcases h with h | h
    · have e : ∀ᶠ t in 𝓝 (0:ℝ), dist c (γ t) < 2*δ :=
        (continuous_const.dist cont).continuousAt.eventually_lt continuousAt_const (by rwa [γ0])
      exact e.mono fun t ht => Or.inl ht
    · have e : ∀ᶠ t in 𝓝 (0:ℝ), dist R (γ t) < 2*δ :=
        (continuous_const.dist cont).continuousAt.eventually_lt continuousAt_const (by rwa [γ0])
      exact e.mono fun t ht => Or.inr ht
  have zero : (fun t : ℝ => twoHoleFactor c R δ (γ t)) =ᶠ[𝓝 0] fun _ => (0:ℝ) :=
    near.mono fun t ht => twoHoleFactor_eq_zero_of_near hδ ht
  change deriv (fun t : ℝ => twoHoleFactor c R δ (γ t)) 0 = 0
  rw [zero.deriv_eq]
  exact deriv_const 0 0

/-- **Mask derivative domination.** At every configuration the squared spectator gradient of
the mask at scale `δ` is at most the uniform global bound times the squared half-scale mask. -/
theorem twoHoleSmoothFirst_dom (S : Lattice) (n : ℕ) (c R : Cell) {δ : ℝ} (hδ : 0 < δ) {B : ℝ}
    (hB : 0 ≤ B) (global : ∀ q : SectorConfig n,
      (∑ i, ∑ j, ((twoHoleSmoothFirstDerivatives S n c R δ).d i j q)^2) ≤ B)
    (q : SectorConfig n) :
    (∑ i, ∑ j, ((twoHoleSmoothFirstDerivatives S n c R δ).d i j q)^2) ≤
      B * (twoHoleSmoothRep n c R (δ/2) q)^2 := by
  by_cases all : ∀ k, twoHoleFactor c R (δ/2) (q k).1 = 1
  · have one : twoHoleSmoothRep n c R (δ/2) q = 1 :=
      show ∏ k, twoHoleFactor c R (δ/2) (q k).1 = 1 from Finset.prod_eq_one fun k _ => all k
    rw [one, one_pow, mul_one]
    exact global q
  · push Not at all
    obtain ⟨k, hk⟩ := all
    have nk := near_of_half_ne_one hδ hk
    have zero : ∀ i j, (twoHoleSmoothFirstDerivatives S n c R δ).d i j q = 0 := by
      intro i j
      change (∏ m ∈ Finset.univ.erase i, twoHoleFactor c R δ (q m).1) *
        factorDerivative S c R δ j (q i).1 = 0
      by_cases e : i = k
      · subst e
        rw [factorDerivative_eq_zero_of_near S hδ j nk, mul_zero]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm e, Finset.mem_univ k⟩)
          (twoHoleFactor_eq_zero_of_near hδ nk), zero_mul]
    simp only [zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity

end ThermalCrystals.Ground
