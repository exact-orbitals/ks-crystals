import ThermalCrystals.SmoothGateKinetic

/-!
# Smooth symmetric spectator gates and the IMS localization formula

The empty-shell bound localizes the spectator
form with a finite squared partition of unity `∑ᵢ χᵢ² = 1` of smooth gates of the spectator
configuration and pays the IMS error `½ ∑ᵢ ‖|∇_Y χᵢ| v‖²`.

This file proves the localization formula on the physical spectator sector, for every finite
family of real continuous gates with continuous first and diagonal second physical derivatives
(`GateKinetic.Derivatives`, which includes the periodic cell seams):

* `ims_kinetic`: `∑ᵢ Re ⟪χᵢ u, K(χᵢ u)⟫ = Re ⟪u, K u⟫ + ½ ∑ᵢ ∑_{j,a} ‖(∂_{j,a} χᵢ) u‖²` for every
  `u` in the physical `H²` graph domain; each `χᵢ u` is again in the graph domain.
* `ims_weight`: `∑ᵢ ∫ W |χᵢ u|² = ∫ W |u|²` for every weight with `W |u|²` integrable; with
  `W = 1` this is `∑ᵢ ‖χᵢ u‖² = ‖u‖²` (`ims_mass`).

The kinetic identity uses only the exact graph-domain commutator of `GateKinetic.graph_mult`
and the pairing `GateKinetic.correction_pair`; the first-order cross term cancels because
`∑ᵢ χᵢ ∇χᵢ = ½ ∇ ∑ᵢ χᵢ² = 0` is built into the pairing identity.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

open GateKinetic

variable {S : Lattice} {n : ℕ}

/-- A squared partition of unity reassembles the vector. -/
theorem sum_mult_mult {ι : Type*} [Fintype ι] (χ : ι → Rep n)
    (hsum : ∀ q, ∑ i, χ i q ^ 2 = 1) (u : SpaceSpinL2 S n) :
    ∑ i, mult S (χ i) (mult S (χ i) u) = u := by
  apply Lp.ext
  have hall : ∀ᵐ q ∂fermionConfigMeasure S n, ∀ i,
      (mult S (χ i) (mult S (χ i) u)) q = (χ i q : ℂ) * (mult S (χ i) u) q ∧
        (mult S (χ i) u) q = (χ i q : ℂ) * u q := by
    rw [ae_all_iff]
    intro i
    filter_upwards [mult_ae S (χ i) (mult S (χ i) u), mult_ae S (χ i) u] with q h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => mult S (χ i) (mult S (χ i) u), hall]
    with q h1 h2
  rw [h1, Finset.sum_apply]
  simp only [fun i => (h2 i).1, fun i => (h2 i).2]
  rw [show (∑ i, (χ i q : ℂ) * ((χ i q : ℂ) * u q)) = ((∑ i, χ i q ^ 2 : ℝ) : ℂ) * u q by
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring, hsum q]
  simp

/-- **IMS localization of the kinetic form.** -/
theorem ims_kinetic {ι : Type*} [Fintype ι] (χ : ι → Rep n) (D : ∀ i, Derivatives S (χ i))
    (hsum : ∀ q, ∑ i, χ i q ^ 2 = 1) (u : SpaceSpinL2 S n) (hu : sectorMemH2 S u) :
    ∃ h : ∀ i, sectorMemH2 S (mult S (χ i) u),
      ∑ i, (inner ℂ (mult S (χ i) u) (sectorKinOp S _ (h i))).re =
        (inner ℂ u (sectorKinOp S u hu)).re +
          (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ a, ‖mult S ((D i).d j a) u‖ ^ 2 := by
  choose h hK using fun i => graph_mult S (D i) u hu
  refine ⟨h, ?_⟩
  have each : ∀ i, (inner ℂ (mult S (χ i) u) (sectorKinOp S _ (h i))).re =
      (inner ℂ (mult S (χ i) (mult S (χ i) u)) (sectorKinOp S u hu)).re +
        (1 / 2 : ℝ) * ∑ j, ∑ a, ‖mult S ((D i).d j a) u‖ ^ 2 := by
    intro i
    rw [hK i, inner_add_right, Complex.add_re, correction_pair S (D i) u hu]
    congr 1
    exact congrArg Complex.re (mult_symm S (χ i) (mult S (χ i) u) _).symm
  simp only [each, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [← Complex.re_sum, ← sum_inner, sum_mult_mult χ hsum u]

/-- **IMS for a weight.** A squared partition of unity preserves every weighted mass. -/
theorem ims_weight {ι : Type*} [Fintype ι] (χ : ι → Rep n) (hsum : ∀ q, ∑ i, χ i q ^ 2 = 1)
    (u : SpaceSpinL2 S n) (W : (Fin n → Cell × Fin 2) → ℝ)
    (hW : Integrable (fun q => W q * ‖u q‖ ^ 2) (fermionConfigMeasure S n)) :
    ∑ i, ∫ q, W q * ‖(mult S (χ i) u) q‖ ^ 2 ∂fermionConfigMeasure S n =
      ∫ q, W q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n := by
  have hpt : ∀ i, (fun q => W q * ‖(mult S (χ i) u) q‖ ^ 2) =ᵐ[fermionConfigMeasure S n]
      fun q => χ i q ^ 2 * (W q * ‖u q‖ ^ 2) := by
    intro i
    filter_upwards [mult_ae S (χ i) u] with q hq
    rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hint : ∀ i, Integrable (fun q => χ i q ^ 2 * (W q * ‖u q‖ ^ 2))
      (fermionConfigMeasure S n) := by
    intro i
    refine hW.bdd_mul (c := 1) ((χ i).continuous.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    have h1 : χ i q ^ 2 ≤ 1 :=
      calc χ i q ^ 2 ≤ ∑ j, χ j q ^ 2 :=
            Finset.single_le_sum (f := fun j => χ j q ^ 2) (fun j _ => sq_nonneg _)
              (Finset.mem_univ i)
        _ = 1 := hsum q
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h1
  rw [Finset.sum_congr rfl fun i _ => integral_congr_ae (hpt i),
    ← integral_finsetSum _ fun i _ => hint i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only
  rw [← Finset.sum_mul, hsum q, one_mul]

/-- **IMS for the mass.** -/
theorem ims_mass {ι : Type*} [Fintype ι] (χ : ι → Rep n) (hsum : ∀ q, ∑ i, χ i q ^ 2 = 1)
    (u : SpaceSpinL2 S n) :
    ∑ i, ‖mult S (χ i) u‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := sum_mult_mult χ hsum u
  have e : ∀ i, ‖mult S (χ i) u‖ ^ 2 = (inner ℂ (mult S (χ i) (mult S (χ i) u)) u).re := by
    intro i
    rw [mult_symm]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  simp only [e]
  rw [← Complex.re_sum, ← sum_inner, h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

end ThermalCrystals.Ground
