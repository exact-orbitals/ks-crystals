module

public import ThermalCrystals.Ground.ColumnPeriodic
public import ThermalCrystals.GibbsPrimitiveTranslation
public import ThermalCrystals.HilbertBasisSums
public import ThermalCrystals.L2Norm

/-!
# Invariance of the law of the electrons under primitive translations

The law of the positions and spins of the electrons in a ground state is invariant under every
primitive translation. The ground state may be a mixture of several states of the ground level
with unequal weights `w_k`. For a bounded symmetric operator `B` and a primitive translation `T`,
`∑ w_k ‖B T ψ_k‖² = ∑ w_k ‖B ψ_k‖²`, by expansion in an orthonormal basis and the invariance of
the mixture. With `B` the multiplication by the indicator of a set of configurations this is the
equality of the law on the set and on its translate.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting

section Indicator

variable (S : Lattice) {N : ℕ}

theorem setWeight_memLp {A : Set (SectorConfig N)} (hA : MeasurableSet A) :
    MemLp (A.indicator fun _ : SectorConfig N => (1 : ℂ)) ∞ (fermionConfigMeasure S N) :=
  MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
    (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx])

/-- Multiplication by the indicator of a measurable set of configurations. -/
def setMult {A : Set (SectorConfig N)} (hA : MeasurableSet A) :
    SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (fermionConfigMeasure S N) ∞ 2 2
    ((setWeight_memLp S hA).toLp _)

theorem setMult_ae {A : Set (SectorConfig N)} (hA : MeasurableSet A)
    (f : SpaceSpinL2 S N) :
    ⇑(setMult S hA f) =ᵐ[fermionConfigMeasure S N]
      fun x => A.indicator (fun _ => (1 : ℂ)) x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
      ((setWeight_memLp S hA).toLp _) f, (setWeight_memLp S hA).coeFn_toLp] with x h₁ h₂
  exact h₁.trans (congrArg (fun z : ℂ => z * f x) h₂)

private theorem setMult_inner {A : Set (SectorConfig N)} (hA : MeasurableSet A)
    (f g : SpaceSpinL2 S N) :
    inner ℂ f (setMult S hA g) = inner ℂ (setMult S hA f) g := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [setMult_ae S hA f, setMult_ae S hA g] with x hf hg
  by_cases hx : x ∈ A <;> simp [hf, hg, hx]

theorem setMult_lintegral {A : Set (SectorConfig N)} (hA : MeasurableSet A)
    (f : SpaceSpinL2 S N) :
    (∫⁻ x in A, ENNReal.ofReal (‖f x‖ ^ 2) ∂fermionConfigMeasure S N) =
      ENNReal.ofReal (‖setMult S hA f‖ ^ 2) := by
  rw [← lintegral_ofReal_norm_sq_Lp, ← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [setMult_ae S hA f] with x hx
  rw [hx]
  by_cases hxA : x ∈ A <;> simp [hxA]

end Indicator

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The law of a measurable set of configurations as a weighted sum over the eigenstates. -/
theorem configurationLaw_apply (E : GroundCell M l hl) {A : Set (SectorConfig (M.q * l ^ 3))}
    (hA : MeasurableSet A) :
    E.configurationLaw A = ∑' k, ENNReal.ofReal (E.weight k) *
      ∫⁻ x in A, ENNReal.ofReal (‖E.cell.ψ k x‖ ^ 2)
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3) := by
  simp only [StateMixture.configurationLaw, Measure.sum_apply _ hA, smul_apply, smul_eq_mul,
    withDensity_apply _ hA]

/-- The law of the electrons in a ground state is invariant under every primitive translation,
also for mixtures with unequal weights. -/
theorem configurationLaw_primitive (E : GroundCell M l hl) (t : Cell) (ht : l • t = 0) :
    Measure.map (translateConfig t) E.configurationLaw = E.configurationLaw := by
  let S := Λ.supercell l hl
  let N := M.q * l ^ 3
  let μ := fermionConfigMeasure S N
  have hT := translateConfig_preserving (N := N) S t
  have hR := translateConfig_preserving (N := N) S (-t)
  have inv (x : SectorConfig N) : translateConfig (-t) (translateConfig t x) = x := by
    funext i
    simp [translateConfig]
  ext A hA
  let B := setMult S hA
  have hB : ∀ f g, inner ℂ f (B g) = inner ℂ (B f) g := setMult_inner S hA
  have hs : Summable (fun k => E.weight k * ‖E.cell.ψ k‖ ^ 2) := by
    simpa only [E.cell.ortho.norm_eq_one, one_pow, mul_one] using E.weight_sum.summable
  have hnorm (k : ℕ) : ‖spatialTranslate S (-t) (E.cell.ψ k)‖ = 1 :=
    ((spatialTranslate S (-t)).norm_map _).trans (E.cell.ortho.norm_eq_one k)
  have hst : Summable (fun k => E.weight k * ‖spatialTranslate S (-t) (E.cell.ψ k)‖ ^ 2) := by
    simpa only [hnorm, one_pow, mul_one] using E.weight_sum.summable
  have right : ENNReal.ofReal (∑' k, E.weight k * ‖B (E.cell.ψ k)‖ ^ 2) =
      E.configurationLaw A := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (E.weight_nonneg k) (sq_nonneg _))
      (summable_weighted_norm_sq E.weight E.cell.ψ E.weight_nonneg hs B),
      E.configurationLaw_apply hA]
    apply tsum_congr
    intro k
    rw [ENNReal.ofReal_mul (E.weight_nonneg k), setMult_lintegral S hA]
  have moved (k : ℕ) : (∫⁻ x in translateConfig t ⁻¹' A, ENNReal.ofReal (‖E.cell.ψ k x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (‖B (spatialTranslate S (-t) (E.cell.ψ k))‖ ^ 2) := by
    have hD : Measurable (fun x : SectorConfig N =>
        ENNReal.ofReal (‖E.cell.ψ k (translateConfig (-t) x)‖ ^ 2)) :=
      (((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.comp hR.measurable).norm.pow_const
        2).ennreal_ofReal
    have shifted := hT.setLIntegral_comp_preimage hA hD
    simp only [inv] at shifted
    rw [shifted, ← setMult_lintegral S hA]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (spatialTranslate_config_ae S (-t) (E.cell.ψ k))] with x hx
    rw [hx]
  have left : ENNReal.ofReal (∑' k, E.weight k *
      ‖B (spatialTranslate S (-t) (E.cell.ψ k))‖ ^ 2) =
      E.configurationLaw (translateConfig t ⁻¹' A) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (E.weight_nonneg k) (sq_nonneg _))
      (summable_weighted_norm_sq E.weight (fun k => spatialTranslate S (-t) (E.cell.ψ k))
        E.weight_nonneg hst B),
      E.configurationLaw_apply (hT.measurable hA)]
    apply tsum_congr
    intro k
    rw [ENNReal.ofReal_mul (E.weight_nonneg k), moved k]
  rw [Measure.map_apply hT.measurable hA, ← left, ← right,
    E.weighted_operator_translate t ht B hB]

end GroundCell

end ThermalCrystals.Ground
