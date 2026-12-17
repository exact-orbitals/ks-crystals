import ThermalCrystals.Ground.GroundLocalBudgetCover
import ThermalCrystals.Ground.ColumnGraph

/-!
# Local budgets on a ground cell: the kinetic budget

The ground-weighted kinetic budget `∑ w_n T_U(ψ_n)` of a window `U` on the supercell torus is
invariant under the primitive translations of the window, and is therefore at most a fixed
multiple of the kinetic energy per primitive cell on a fixed patch.

* `kineticBudget_eq_sum`: the budget as a sum of set integrals of the squared Fourier
  gradients.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport LocalBudget ClampedCopies

/-! ### Bounded operators on the sector space -/

section Operators

variable (S : Lattice) {N : ℕ}

private theorem kin_lintegral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : (∫⁻ q, ENNReal.ofReal (‖f q‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
    (ae_of_all _ fun _ => by positivity)]
  congr 1
  let : InnerProductSpace ℝ ℂ := InnerProductSpace.complexToReal
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Multiplication by the indicator of a measurable set of configurations. -/
private def kinMult {A : Set (SectorConfig N)} (hA : MeasurableSet A) :
    SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (fermionConfigMeasure S N) ∞ 2 2
    ((Ground.setWeight_memLp S hA).toLp _)

private theorem kinMult_ae {A : Set (SectorConfig N)} (hA : MeasurableSet A)
    (f : SpaceSpinL2 S N) :
    ⇑(kinMult S hA f) =ᵐ[fermionConfigMeasure S N]
      fun x => A.indicator (fun _ => (1 : ℂ)) x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
      ((Ground.setWeight_memLp S hA).toLp _) f, (Ground.setWeight_memLp S hA).coeFn_toLp] with x h₁ h₂
  exact h₁.trans (congrArg (fun z : ℂ => z * f x) h₂)

private theorem kinMult_lintegral {A : Set (SectorConfig N)} (hA : MeasurableSet A)
    (f : SpaceSpinL2 S N) :
    (∫⁻ x in A, ENNReal.ofReal (‖f x‖ ^ 2) ∂fermionConfigMeasure S N) =
      ENNReal.ofReal (‖kinMult S hA f‖ ^ 2) := by
  rw [← kin_lintegral_norm_sq, ← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [kinMult_ae S hA f] with x hx
  rw [hx]
  by_cases hxA : x ∈ A <;> simp [hxA]

/-- The Fourier gradient cut to a finite set `J` of frequencies. It is a bounded operator. -/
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

/-! ### The kinetic budget as set integrals -/

section Budget

variable (S : Lattice) {N : ℕ}

private theorem measurable_gradient_sq (w : SpaceSpinL2 S N) (i : Fin N) (k : Fin 3) :
    Measurable fun q : SectorConfig N =>
      ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) :=
  ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal

private theorem measurableSet_tag {U : Set Cell} (hU : MeasurableSet U) (i : Fin N) :
    MeasurableSet {q : SectorConfig N | (q i).1 ∈ U} :=
  (measurable_fst.comp (measurable_pi_apply i)) hU

private theorem measurable_budget_term {U : Set Cell} (hU : MeasurableSet U)
    (w : SpaceSpinL2 S N) :
    Measurable fun q : SectorConfig N => ∑ i, U.indicator (fun _ => (1 : ℝ≥0∞)) (q i).1 *
      ∑ k, ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) :=
  Finset.measurable_sum _ fun i _ =>
    ((measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))).mul
      (Finset.measurable_sum _ fun k _ => measurable_gradient_sq S w i k)

/-- The kinetic budget of a measurable window is the sum over particles and directions of the
integrals of the squared Fourier gradients over the configurations whose particle lies in the
window. -/
theorem kineticBudget_eq_sum {U : Set Cell} (hU : MeasurableSet U) (w : SpaceSpinL2 S N) :
    kineticBudget S U w = ∑ i, ∑ k, ∫⁻ q in {q : SectorConfig N | (q i).1 ∈ U},
      ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) ∂fermionConfigMeasure S N := by
  have hterm (i : Fin N) : Measurable fun q : SectorConfig N =>
      U.indicator (fun _ => (1 : ℝ≥0∞)) (q i).1 *
        ∑ k, ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) :=
    ((measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))).mul
      (Finset.measurable_sum _ fun k _ => measurable_gradient_sq S w i k)
  unfold kineticBudget
  rw [lintegral_finsetSum _ fun i _ => hterm i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_finsetSum _ fun k _ => measurable_gradient_sq S w i k,
    ← lintegral_indicator (measurableSet_tag hU i)]
  refine lintegral_congr fun q => ?_
  by_cases hq : (q i).1 ∈ U
  · rw [indicator_of_mem hq, one_mul, indicator_of_mem (show q ∈ {q | (q i).1 ∈ U} from hq)]
  · rw [indicator_of_notMem hq, zero_mul,
      indicator_of_notMem (show q ∉ {q : SectorConfig N | (q i).1 ∈ U} from hq)]

/-- The kinetic budget is subadditive over a finite cover of the window. -/
theorem kineticBudget_le_sum {ι : Type*} [Fintype ι] (U : ι → Set Cell)
    (hU : ∀ j, MeasurableSet (U j)) {V : Set Cell} (hV : V ⊆ ⋃ j, U j) (w : SpaceSpinL2 S N) :
    kineticBudget S V w ≤ ∑ j, kineticBudget S (U j) w := by
  unfold kineticBudget
  rw [← lintegral_finsetSum _ fun j _ => measurable_budget_term S (hU j) w]
  refine lintegral_mono fun q => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  exact (indicator_le_indicator_of_subset hV (fun _ => zero_le_one) _).trans
    (indicator_iUnion_le_sum U zero_le_one _)

end Budget

/-! ### Primitive-translation invariance -/

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem weight_eq_zero (E : GroundCell M l hl) {k : ℕ}
    (hk : k ∉ E.weighted_finite.toFinset) : E.weight k = 0 := by
  by_contra h
  exact hk (E.weighted_finite.mem_toFinset.mpr h)

/-- A weighted sum over the levels is a finite sum. -/
private theorem tsum_weight_mul (E : GroundCell M l hl) (g : ℕ → ℝ) :
    ∑' k, E.weight k * g k = ∑ k ∈ E.weighted_finite.toFinset, E.weight k * g k :=
  tsum_eq_sum fun k hk => by rw [weight_eq_zero E hk, zero_mul]

private theorem summable_weight_mul (E : GroundCell M l hl) (g : ℕ → ℝ) :
    Summable fun k => E.weight k * g k :=
  summable_of_ne_finset_zero (s := E.weighted_finite.toFinset)
    fun k hk => by rw [weight_eq_zero E hk, zero_mul]

/-- **Trace invariance for bounded operators.** The symmetric case
`GroundCell.weighted_operator_translate` extends to every bounded operator `A`, by polarization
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
    ∑' n, E.weight n * ‖kinMult (Λ.supercell l hl) hA (hardySectorGradient (Λ.supercell l hl)
        (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ n)) i k)‖ ^ 2 =
      ∑' n, E.weight n * ‖kinMult (Λ.supercell l hl) hA
        (hardySectorGradient (Λ.supercell l hl) (E.cell.ψ n) i k)‖ ^ 2 := by
  let S := Λ.supercell l hl
  have h1 (n : ℕ) : sectorMemH1 S (E.cell.ψ n) := (E.cell.graph n).memH1
  have v1 (n : ℕ) : sectorMemH1 S (spatialTranslate S (-t) (E.cell.ψ n)) :=
    (spatialTranslate_memH2 S (-t) _ (E.cell.graph n)).memH1
  have lim (f : ℕ → SpaceSpinL2 S (M.q * l ^ 3)) (hf : ∀ n, sectorMemH1 S (f n)) :
      Tendsto (fun J => ∑' n, E.weight n *
          ‖((kinMult S hA).comp (truncGrad S J i k)) (f n)‖ ^ 2) atTop
        (𝓝 (∑' n, E.weight n * ‖kinMult S hA (hardySectorGradient S (f n) i k)‖ ^ 2)) := by
    simp only [tsum_weight_mul E]
    refine tendsto_finsetSum _ fun n _ => ?_
    exact ((((kinMult S hA).continuous.tendsto _).comp
      (truncGrad_tendsto S (f n) (hf n) i k)).norm.pow 2).const_mul _
  have same (J : Finset (SectorFreq (M.q * l ^ 3))) :=
    general_operator_translate E t ht ((kinMult S hA).comp (truncGrad S J i k))
  exact tendsto_nhds_unique ((lim _ v1).congr same) (lim _ h1)

/-- The same invariance for the set integrals of the squared gradients. -/
private theorem gradient_lintegral_translate (E : GroundCell M l hl) (t : Cell)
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
      ENNReal.ofReal (‖kinMult S hA (hardySectorGradient S
        (spatialTranslate S (-t) (E.cell.ψ n)) i k)‖ ^ 2) := by
    rw [hardySectorGradient_translate S (-t) _ (E.cell.graph n).memH1]
    have hD : Measurable (fun x : SectorConfig N =>
        ENNReal.ofReal (‖g n (translateConfig (-t) x)‖ ^ 2)) :=
      (((Lp.stronglyMeasurable (g n)).measurable.comp hR.measurable).norm.pow_const
        2).ennreal_ofReal
    have shifted := hT.setLIntegral_comp_preimage hA hD
    simp only [inv] at shifted
    rw [shifted, ← kinMult_lintegral S hA]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (spatialTranslate_config_ae S (-t) (g n))] with x hx
    rw [hx]
  have right (n : ℕ) : (∫⁻ x in A, ENNReal.ofReal (‖g n x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (‖kinMult S hA (g n)‖ ^ 2) := kinMult_lintegral S hA (g n)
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
