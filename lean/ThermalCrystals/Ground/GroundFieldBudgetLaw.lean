import ThermalCrystals.Ground.PhysicalGround
import ThermalCrystals.GibbsPrimitiveTranslation

/-!
# Primitive-translation invariance of the ground configuration law

The warm library proves that the canonical configuration law is invariant under every
primitive translation (`GibbsCell.configurationLaw_primitive`). Its proof uses that the
Boltzmann weight is constant on each finite energy block. Ground weights are not constant
on the ground block, so that argument does not port.

Here the same statement is proved for every `GroundCell` from the invariance of the ensemble
quadratic form (`GroundCell.invariant`). For a symmetric bounded operator `B` the two traces
`∑ w_k ‖B (T ψ_k)‖²` and `∑ w_k ‖B ψ_k‖²` agree (`GroundCell.weighted_operator_translate`):
expand both in a Hilbert basis and apply the invariance to each basis vector. With `B` the
multiplication by the indicator of a measurable set of configurations this is the equality
of the law on that set and on its translate.

* `GroundCell.weighted_operator_translate`: trace invariance for symmetric bounded operators.
* `GroundCell.configurationLaw_apply`: the law of a measurable set as a weighted sum.
* `GroundCell.configurationLaw_primitive`: the ground configuration law is invariant under
  every primitive translation.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

private theorem budget_tsum_inner_sq {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (f : H) :
    (∑' i, ‖inner ℂ (b i) f‖ ^ 2) = ‖f‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr f)
  have h' : ‖b.repr f‖ ^ 2 = ∑' i, ‖b.repr f i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  rw [b.repr.norm_map] at h'
  simpa only [HilbertBasis.repr_apply_apply] using h'.symm

private theorem budget_weighted_summable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (w : ℕ → ℝ) (v : ℕ → H) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable (fun i => w i * ‖v i‖ ^ 2)) (B : H →L[ℂ] H) :
    Summable (fun i => w i * ‖B (v i)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _))
    (fun i => ?_) (hs.mul_left (‖B‖ ^ 2))
  have hp := pow_le_pow_left₀ (norm_nonneg (B (v i))) (B.le_opNorm (v i)) 2
  have hm := mul_le_mul_of_nonneg_left hp (hw i)
  simpa only [mul_pow, mul_left_comm] using hm

/-- The weighted trace of `B²` in the family `v`, computed in a Hilbert basis. -/
private theorem budget_trace {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (w : ℕ → ℝ) (v : ℕ → H) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable (fun i => w i * ‖v i‖ ^ 2)) (B : H →L[ℂ] H)
    (hB : ∀ f g, inner ℂ f (B g) = inner ℂ (B f) g) :
    (∑' j, ∑' i, w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) =
      ∑' i, w i * ‖B (v i)‖ ^ 2 := by
  have hrow (i : ℕ) : Summable (fun j => w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) := by
    simpa only [hB, norm_inner_symm] using
      (b.orthonormal.inner_products_summable (B (v i))).mul_left (w i)
  have heq (i : ℕ) : (∑' j, w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) =
      w i * ‖B (v i)‖ ^ 2 := by
    rw [tsum_mul_left]
    congr 1
    calc
      _ = ∑' j, ‖inner ℂ (b j) (B (v i))‖ ^ 2 := by
        apply tsum_congr
        intro j
        rw [hB, norm_inner_symm]
      _ = _ := budget_tsum_inner_sq b (B (v i))
  have hsum := budget_weighted_summable w v hw hs B
  have hprod : Summable (fun x : ℕ × ι => w x.1 * ‖inner ℂ (v x.1) (B (b x.2))‖ ^ 2) :=
    (summable_prod_of_nonneg (fun x => mul_nonneg (hw x.1) (sq_nonneg _))).mpr
      ⟨hrow, by simpa only [heq] using hsum⟩
  have hcomm := Summable.tsum_comm
    (f := fun (i : ℕ) (j : ι) => w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) hprod
  exact hcomm.trans (tsum_congr heq)

private theorem budget_lintegral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : (∫⁻ q, ENNReal.ofReal (‖f q‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
    (ae_of_all _ fun _ => by positivity)]
  congr 1
  let : InnerProductSpace ℝ ℂ := InnerProductSpace.complexToReal
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

section Indicator

variable (S : Lattice) {N : ℕ}

theorem setWeight_memLp {A : Set (SectorConfig N)} (hA : MeasurableSet A) :
    MemLp (A.indicator fun _ : SectorConfig N => (1 : ℂ)) ∞ (fermionConfigMeasure S N) :=
  MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
    (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx])

/-- Multiplication by the indicator of a measurable set of configurations. -/
private def setMult {A : Set (SectorConfig N)} (hA : MeasurableSet A) :
    SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (fermionConfigMeasure S N) ∞ 2 2
    ((setWeight_memLp S hA).toLp _)

private theorem setMult_ae {A : Set (SectorConfig N)} (hA : MeasurableSet A)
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

private theorem setMult_lintegral {A : Set (SectorConfig N)} (hA : MeasurableSet A)
    (f : SpaceSpinL2 S N) :
    (∫⁻ x in A, ENNReal.ofReal (‖f x‖ ^ 2) ∂fermionConfigMeasure S N) =
      ENNReal.ofReal (‖setMult S hA f‖ ^ 2) := by
  rw [← budget_lintegral_norm_sq, ← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [setMult_ae S hA f] with x hx
  rw [hx]
  by_cases hxA : x ∈ A <;> simp [hxA]

end Indicator

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **Trace invariance of the ground ensemble.** For every symmetric bounded operator `B` and
every primitive translation, `∑ w_k ‖B (T ψ_k)‖² = ∑ w_k ‖B ψ_k‖²`. -/
theorem weighted_operator_translate (E : GroundCell M l hl) (t : Cell) (ht : l • t = 0)
    (B : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3) →L[ℂ]
      SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3))
    (hB : ∀ f g, inner ℂ f (B g) = inner ℂ (B f) g) :
    ∑' k, E.weight k * ‖B (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k))‖ ^ 2 =
      ∑' k, E.weight k * ‖B (E.cell.ψ k)‖ ^ 2 := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ
    (SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3))
  have hs : Summable (fun k => E.weight k * ‖E.cell.ψ k‖ ^ 2) := by
    simpa only [E.cell.ortho.norm_eq_one, one_pow, mul_one] using E.weight_sum.summable
  have hnorm (k : ℕ) : ‖spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)‖ = 1 :=
    ((spatialTranslate (Λ.supercell l hl) (-t)).norm_map _).trans (E.cell.ortho.norm_eq_one k)
  have hst : Summable (fun k => E.weight k *
      ‖spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)‖ ^ 2) := by
    simpa only [hnorm, one_pow, mul_one] using E.weight_sum.summable
  have hinv (j : ι) :
      (∑' k, E.weight k * ‖inner ℂ (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k))
        (B (b j))‖ ^ 2) =
      ∑' k, E.weight k * ‖inner ℂ (E.cell.ψ k) (B (b j))‖ ^ 2 := by
    rw [← E.invariant t ht (B (b j))]
    apply tsum_congr
    intro k
    apply congrArg (fun z : ℂ => E.weight k * ‖z‖ ^ 2)
    calc
      inner ℂ (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)) (B (b j)) =
          inner ℂ (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k))
            (spatialTranslate (Λ.supercell l hl) (-t)
              (spatialTranslate (Λ.supercell l hl) t (B (b j)))) := by
        rw [← spatialTranslate_add, neg_add_cancel, spatialTranslate_zero]
      _ = inner ℂ (E.cell.ψ k) (spatialTranslate (Λ.supercell l hl) t (B (b j))) :=
        (spatialTranslate (Λ.supercell l hl) (-t)).inner_map_map _ _
  calc
    _ = ∑' j, ∑' k, E.weight k * ‖inner ℂ
        (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)) (B (b j))‖ ^ 2 :=
      (budget_trace b E.weight
        (fun k => spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k))
        E.weight_nonneg hst B hB).symm
    _ = ∑' j, ∑' k, E.weight k * ‖inner ℂ (E.cell.ψ k) (B (b j))‖ ^ 2 :=
      tsum_congr hinv
    _ = _ := budget_trace b E.weight E.cell.ψ E.weight_nonneg hs B hB

/-- The ground law of a measurable set of configurations, level by level. -/
theorem configurationLaw_apply (E : GroundCell M l hl) {A : Set (SectorConfig (M.q * l ^ 3))}
    (hA : MeasurableSet A) :
    E.configurationLaw A = ∑' k, ENNReal.ofReal (E.weight k) *
      ∫⁻ x in A, ENNReal.ofReal (‖E.cell.ψ k x‖ ^ 2)
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3) := by
  simp only [configurationLaw, Measure.sum_apply _ hA, smul_apply, smul_eq_mul,
    withDensity_apply _ hA]

/-- The ground configuration law is invariant under every primitive translation, for every
admissible ground ensemble including degenerate ground levels with unequal weights. -/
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
      (budget_weighted_summable E.weight E.cell.ψ E.weight_nonneg hs B),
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
      (budget_weighted_summable E.weight (fun k => spatialTranslate S (-t) (E.cell.ψ k))
        E.weight_nonneg hst B),
      E.configurationLaw_apply (hT.measurable hA)]
    apply tsum_congr
    intro k
    rw [ENNReal.ofReal_mul (E.weight_nonneg k), moved k]
  rw [Measure.map_apply hT.measurable hA, ← left, ← right,
    E.weighted_operator_translate t ht B hB]

end GroundCell

end ThermalCrystals.Ground
