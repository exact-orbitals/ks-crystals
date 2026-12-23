module

public import ThermalCrystals.Ground.BallCover
public import ThermalCrystals.Ground.ColumnGraph
public import ThermalCrystals.L2Norm

/-!
# The kinetic energy of the electrons in a set

The kinetic energy `T_U(ψ)` of the electrons in a set `U` is the sum over the electrons and the
coordinate directions of the integral of the squared derivative over the configurations with that
electron in `U`. It is subadditive in `U`. For a ground state with weights `w_n` the sum `∑ w_n
T_U(ψ_n)` does not change when `U` is moved by a primitive translation.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting Transport LocalEnergy ClampedCopies

/-! ### Bounded operators on the sector space -/

section Operators

variable (S : Lattice) {N : ℕ}

/-- The Fourier series of the gradient restricted to a finite set `J` of frequencies. It is a
bounded operator. -/
private def truncGrad (J : Finset (SectorFreq N)) (i : Fin N) (k : Fin 3) :
    SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N :=
  ∑ s : SectorSpin N, ∑ n ∈ J,
    sectorGradFactor S i k n • (innerSL ℂ (sectorMode S s n)).smulRight (sectorMode S s n)

private theorem truncGrad_apply (J : Finset (SectorFreq N)) (i : Fin N) (k : Fin 3)
    (f : SpaceSpinL2 S N) :
    truncGrad S J i k f = ∑ s : SectorSpin N, ∑ n ∈ J,
      (sectorGradFactor S i k n * sectorCoeff S f s n) • sectorMode S s n := by
  simp [truncGrad, sectorCoeff, smul_smul]

/-- On `H¹` the truncated gradients converge to the Fourier gradient. -/
private theorem truncGrad_tendsto (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f) (i : Fin N)
    (k : Fin 3) :
    Tendsto (fun J => truncGrad S J i k f) atTop (𝓝 (hardySectorGradient S f i k)) := by
  rw [hardySectorGradient_eq]
  simp only [truncGrad_apply]
  exact tendsto_finsetSum _ fun s _ => (hardySectorGradient_summable S f hf i k s).hasSum

end Operators

/-! ### The local kinetic energy as a sum of integrals -/

section Budget

variable (S : Lattice) {N : ℕ}

private theorem measurable_gradient_sq (w : SpaceSpinL2 S N) (i : Fin N) (k : Fin 3) :
    Measurable fun q : SectorConfig N =>
      ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) :=
  ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal

private theorem measurableSet_tag {U : Set Cell} (hU : MeasurableSet U) (i : Fin N) :
    MeasurableSet {q : SectorConfig N | (q i).1 ∈ U} :=
  (measurable_fst.comp (measurable_pi_apply i)) hU

private theorem measurable_localKinetic_integrand {U : Set Cell} (hU : MeasurableSet U)
    (w : SpaceSpinL2 S N) :
    Measurable fun q : SectorConfig N => ∑ i, U.indicator (fun _ => (1 : ℝ≥0∞)) (q i).1 *
      ∑ k, ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) :=
  Finset.measurable_sum _ fun i _ =>
    ((measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))).mul
      (Finset.measurable_sum _ fun k _ => measurable_gradient_sq S w i k)

/-- The kinetic energy in a measurable set is the sum over electrons and directions of the
integrals of the squared derivatives over the configurations with the electron in the set. -/
theorem localKinetic_eq_sum {U : Set Cell} (hU : MeasurableSet U) (w : SpaceSpinL2 S N) :
    localKinetic S U w = ∑ i, ∑ k, ∫⁻ q in {q : SectorConfig N | (q i).1 ∈ U},
      ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) ∂fermionConfigMeasure S N := by
  have hterm (i : Fin N) : Measurable fun q : SectorConfig N =>
      U.indicator (fun _ => (1 : ℝ≥0∞)) (q i).1 *
        ∑ k, ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) :=
    ((measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))).mul
      (Finset.measurable_sum _ fun k _ => measurable_gradient_sq S w i k)
  unfold localKinetic
  rw [lintegral_finsetSum _ fun i _ => hterm i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_finsetSum _ fun k _ => measurable_gradient_sq S w i k,
    ← lintegral_indicator (measurableSet_tag hU i)]
  refine lintegral_congr fun q => ?_
  by_cases hq : (q i).1 ∈ U
  · rw [indicator_of_mem hq, one_mul, indicator_of_mem (show q ∈ {q | (q i).1 ∈ U} from hq)]
  · rw [indicator_of_notMem hq, zero_mul,
      indicator_of_notMem (show q ∉ {q : SectorConfig N | (q i).1 ∈ U} from hq)]

/-- The kinetic energy in a set is subadditive over a finite cover. -/
theorem localKinetic_le_sum {ι : Type*} [Fintype ι] (U : ι → Set Cell)
    (hU : ∀ j, MeasurableSet (U j)) {V : Set Cell} (hV : V ⊆ ⋃ j, U j) (w : SpaceSpinL2 S N) :
    localKinetic S V w ≤ ∑ j, localKinetic S (U j) w := by
  unfold localKinetic
  rw [← lintegral_finsetSum _ fun j _ => measurable_localKinetic_integrand S (hU j) w]
  refine lintegral_mono fun q => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  exact (indicator_le_indicator_of_subset hV (fun _ => zero_le_one) _).trans
    (indicator_iUnion_le_sum U zero_le_one _)

end Budget

/-! ### Invariance under primitive translations -/

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem weight_eq_zero (E : GroundCell M l hl) {k : ℕ}
    (hk : k ∉ E.weight_support_finite.toFinset) : E.weight k = 0 := by
  by_contra h
  exact hk (E.weight_support_finite.mem_toFinset.mpr h)

/-- A weighted sum over the levels of a ground state is a finite sum. -/
private theorem tsum_weight_mul (E : GroundCell M l hl) (g : ℕ → ℝ) :
    ∑' k, E.weight k * g k = ∑ k ∈ E.weight_support_finite.toFinset, E.weight k * g k :=
  tsum_eq_sum fun k hk => by rw [weight_eq_zero E hk, zero_mul]

private theorem summable_weight_mul (E : GroundCell M l hl) (g : ℕ → ℝ) :
    Summable fun k => E.weight k * g k :=
  summable_of_ne_finset_zero (s := E.weight_support_finite.toFinset)
    fun k hk => by rw [weight_eq_zero E hk, zero_mul]

/-- **Invariance for bounded operators.** For every bounded operator `A` and primitive translation
`T`, `∑ w_k ‖A T ψ_k‖² = ∑ w_k ‖A ψ_k‖²`. This follows from the symmetric case by polarization
with the symmetric operators `A† A` and `A† A + 1`. -/
private theorem general_operator_translate (E : GroundCell M l hl) (t : Cell) (ht : l • t = 0)
    (A : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3) →L[ℂ]
      SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3)) :
    ∑' k, E.weight k * ‖A (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k))‖ ^ 2 =
      ∑' k, E.weight k * ‖A (E.cell.ψ k)‖ ^ 2 := by
  let S := Λ.supercell l hl
  let C := (ContinuousLinearMap.adjoint A).comp A
  let C₁ := C + ContinuousLinearMap.id ℂ (SpaceSpinL2 S (M.q * l ^ 3))
  have hC : ∀ f g, inner ℂ f (C g) = inner ℂ (C f) g := fun f g => by
    change inner ℂ f ((ContinuousLinearMap.adjoint A) (A g)) =
      inner ℂ ((ContinuousLinearMap.adjoint A) (A f)) g
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  have hC₁ : ∀ f g, inner ℂ f (C₁ g) = inner ℂ (C₁ f) g := fun f g => by
    change inner ℂ f (C g + g) = inner ℂ (C f + f) g
    rw [inner_add_right, inner_add_left, hC]
  have polar (v : SpaceSpinL2 S (M.q * l ^ 3)) :
      ‖A v‖ ^ 2 = (‖C₁ v‖ ^ 2 - ‖C v‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
    have h1 : ‖C₁ v‖ ^ 2 = ‖C v‖ ^ 2 + 2 * (inner ℂ (C v) v).re + ‖v‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) (C v) v
    have h2 : (inner ℂ (C v) v).re = ‖A v‖ ^ 2 := by
      change (inner ℂ ((ContinuousLinearMap.adjoint A) (A v)) v).re = _
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (A v)
    linarith
  have expand (v : ℕ → SpaceSpinL2 S (M.q * l ^ 3)) :
      ∑' k, E.weight k * ‖A (v k)‖ ^ 2 =
        (∑' k, E.weight k * ‖C₁ (v k)‖ ^ 2 - ∑' k, E.weight k * ‖C (v k)‖ ^ 2 -
          ∑' k, E.weight k * ‖v k‖ ^ 2) / 2 := by
    simp only [tsum_weight_mul E]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [polar]; ring
  have unit (k : ℕ) : ‖spatialTranslate S (-t) (E.cell.ψ k)‖ = ‖E.cell.ψ k‖ :=
    (spatialTranslate S (-t)).norm_map _
  rw [expand fun k => spatialTranslate S (-t) (E.cell.ψ k), expand fun k => E.cell.ψ k,
    E.weighted_operator_translate t ht C₁ hC₁, E.weighted_operator_translate t ht C hC]
  simp only [unit]

/-- The weighted squared gradients restricted to a measurable set of configurations are
invariant under a primitive translation of the states. -/
private theorem gradient_set_translate (E : GroundCell M l hl) (t : Cell) (ht : l • t = 0)
    (i : Fin (M.q * l ^ 3)) (k : Fin 3) {A : Set (SectorConfig (M.q * l ^ 3))}
    (hA : MeasurableSet A) :
    ∑' n, E.weight n * ‖setMult (Λ.supercell l hl) hA (hardySectorGradient (Λ.supercell l hl)
        (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ n)) i k)‖ ^ 2 =
      ∑' n, E.weight n * ‖setMult (Λ.supercell l hl) hA
        (hardySectorGradient (Λ.supercell l hl) (E.cell.ψ n) i k)‖ ^ 2 := by
  let S := Λ.supercell l hl
  have h1 (n : ℕ) : sectorMemH1 S (E.cell.ψ n) := (E.cell.graph n).memH1
  have v1 (n : ℕ) : sectorMemH1 S (spatialTranslate S (-t) (E.cell.ψ n)) :=
    (spatialTranslate_memH2 S (-t) _ (E.cell.graph n)).memH1
  have lim (f : ℕ → SpaceSpinL2 S (M.q * l ^ 3)) (hf : ∀ n, sectorMemH1 S (f n)) :
      Tendsto (fun J => ∑' n, E.weight n *
          ‖((setMult S hA).comp (truncGrad S J i k)) (f n)‖ ^ 2) atTop
        (𝓝 (∑' n, E.weight n * ‖setMult S hA (hardySectorGradient S (f n) i k)‖ ^ 2)) := by
    simp only [tsum_weight_mul E]
    refine tendsto_finsetSum _ fun n _ => ?_
    exact ((((setMult S hA).continuous.tendsto _).comp
      (truncGrad_tendsto S (f n) (hf n) i k)).norm.pow 2).const_mul _
  have same (J : Finset (SectorFreq (M.q * l ^ 3))) :=
    general_operator_translate E t ht ((setMult S hA).comp (truncGrad S J i k))
  exact tendsto_nhds_unique ((lim _ v1).congr same) (lim _ h1)

/-- The same invariance for the set integrals of the squared gradients. -/
theorem gradient_lintegral_translate (E : GroundCell M l hl) (t : Cell)
    (ht : l • t = 0) (i : Fin (M.q * l ^ 3)) (k : Fin 3)
    {A : Set (SectorConfig (M.q * l ^ 3))} (hA : MeasurableSet A) :
    ∑' n, ENNReal.ofReal (E.weight n) * ∫⁻ x in translateConfig t ⁻¹' A,
        ENNReal.ofReal (‖hardySectorGradient (Λ.supercell l hl) (E.cell.ψ n) i k x‖ ^ 2)
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3) =
      ∑' n, ENNReal.ofReal (E.weight n) * ∫⁻ x in A,
        ENNReal.ofReal (‖hardySectorGradient (Λ.supercell l hl) (E.cell.ψ n) i k x‖ ^ 2)
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3) := by
  let S := Λ.supercell l hl
  let N := M.q * l ^ 3
  let μ := fermionConfigMeasure S N
  let g (n : ℕ) : SpaceSpinL2 S N := hardySectorGradient S (E.cell.ψ n) i k
  have hT := translateConfig_preserving (N := N) S t
  have hR := translateConfig_preserving (N := N) S (-t)
  have inv (x : SectorConfig N) : translateConfig (-t) (translateConfig t x) = x := by
    funext j
    simp [translateConfig]
  have moved (n : ℕ) : (∫⁻ x in translateConfig t ⁻¹' A, ENNReal.ofReal (‖g n x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (‖setMult S hA (hardySectorGradient S
        (spatialTranslate S (-t) (E.cell.ψ n)) i k)‖ ^ 2) := by
    rw [hardySectorGradient_translate S (-t) _ (E.cell.graph n).memH1]
    have hD : Measurable (fun x : SectorConfig N =>
        ENNReal.ofReal (‖g n (translateConfig (-t) x)‖ ^ 2)) :=
      (((Lp.stronglyMeasurable (g n)).measurable.comp hR.measurable).norm.pow_const
        2).ennreal_ofReal
    have shifted := hT.setLIntegral_comp_preimage hA hD
    simp only [inv] at shifted
    rw [shifted, ← setMult_lintegral S hA]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (spatialTranslate_config_ae S (-t) (g n))] with x hx
    rw [hx]
  have right (n : ℕ) : (∫⁻ x in A, ENNReal.ofReal (‖g n x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (‖setMult S hA (g n)‖ ^ 2) := setMult_lintegral S hA (g n)
  change ∑' n, ENNReal.ofReal (E.weight n) *
      ∫⁻ x in translateConfig t ⁻¹' A, ENNReal.ofReal (‖g n x‖ ^ 2) ∂μ =
    ∑' n, ENNReal.ofReal (E.weight n) * ∫⁻ x in A, ENNReal.ofReal (‖g n x‖ ^ 2) ∂μ
  simp_rw [moved, right, ← ENNReal.ofReal_mul (E.weight_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (E.weight_nonneg n) (sq_nonneg _)) (summable_weight_mul E _),
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (E.weight_nonneg n) (sq_nonneg _)) (summable_weight_mul E _),
    gradient_set_translate E t ht i k hA]

end ThermalCrystals.Ground
