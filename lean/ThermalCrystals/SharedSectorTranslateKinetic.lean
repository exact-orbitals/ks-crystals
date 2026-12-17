import ThermalCrystals.SharedWedgeWeighted

/-!
# Kinetic energy from translation derivatives

If every axis translation `t ↦ τ_{t e_{ij}} f` of a physical vector has a
derivative `D_{ij}` at `t = 0` in `L²`, then the Fourier coefficients of
`D_{ij}` are `i k_{ij}` times those of `f` (`sectorCoeff_of_hasDerivAt`), and
the kinetic energy in `[0, ∞]` is `½ Σ_{ij} ‖D_{ij}‖²`
(`sectorKinENN_of_hasDerivAt`). Only differentiability at the origin is
used, not smoothness of the translation action: this is the form needed for
cut-and-pasted vectors such as the prepared chamber kets.

Multiplication by a bounded weight is a continuous linear map
(`weightCLM`). If the weight is locally invariant under the translation
wherever the translated vector is nonzero (for instance the indicator of a
chamber, when the vector vanishes on a shell around the chamber wall), the
translation derivative of the product is the weight times the translation
derivative (`hasDerivAt_translate_weight`).
-/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.PhysicalBoundary
variable {N : ℕ}

/-- The Fourier coefficients of an axis translation derivative. -/
theorem sectorCoeff_of_hasDerivAt (S : Lattice) (f D : SpaceSpinL2 S N) (i : Fin N) (j : Fin 3)
    (hD : HasDerivAt (fun t => sectorTranslate S (sectorAxis i j t) f) D 0)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S D s n = (I * (S.momentum 0 (n i) j : ℂ)) * sectorCoeff S f s n := by
  let l := (innerSL ℂ (sectorMode S s n)).restrictScalars ℝ
  have hcoef := l.hasFDerivAt.comp_hasDerivAt 0 hD
  change HasDerivAt (fun t => sectorCoeff S (sectorTranslate S (sectorAxis i j t) f) s n)
    (sectorCoeff S D s n) 0 at hcoef
  simp_rw [sectorCoeff_translate] at hcoef
  exact hcoef.unique ((sectorPhase_axis_deriv S n i j).mul_const _)

/-- **Kinetic energy from axis translation derivatives**, in `[0, ∞]`. -/
theorem sectorKinENN_of_hasDerivAt (S : Lattice) (f : SpaceSpinL2 S N) (D : Fin N → Fin 3 → SpaceSpinL2 S N)
    (hD : ∀ i j, HasDerivAt (fun t => sectorTranslate S (sectorAxis i j t) f) (D i j) 0) :
    TraceForm.sectorKinENN S f = ENNReal.ofReal ((1/2) * ∑ i, ∑ j, ‖D i j‖^2) := by
  classical
  -- each squared derivative norm as a Fourier sum
  have each (i : Fin N) (j : Fin 3) : ENNReal.ofReal (‖D i j‖^2) =
      ∑ s, ∑' n, ENNReal.ofReal ((S.momentum 0 (n i) j)^2 * ‖sectorCoeff S f s n‖^2) := by
    have h := TraceForm.sector_parseval_norm S (D i j)
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable,
      tsum_prod (f := fun s n => ENNReal.ofReal (‖inner ℂ (sectorMode S s n) (D i j)‖^2)), tsum_fintype]
    refine Finset.sum_congr rfl fun s _ => tsum_congr fun n => ?_
    change ENNReal.ofReal (‖sectorCoeff S (D i j) s n‖^2) = _
    rw [sectorCoeff_of_hasDerivAt S f (D i j) i j (hD i j), norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have term (s : SectorSpin N) (n : SectorFreq N) :
      ENNReal.ofReal (sectorSymbol S n * ‖sectorCoeff S f s n‖^2) =
        ENNReal.ofReal (1/2) * ∑ i, ∑ j, ENNReal.ofReal ((S.momentum 0 (n i) j)^2 * ‖sectorCoeff S f s n‖^2) := by
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    simp only [sectorSymbol, Lattice.kin, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), each]
  unfold TraceForm.sectorKinENN
  simp_rw [term, ENNReal.tsum_mul_left, ← Finset.mul_sum]
  congr 1
  simp_rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun n => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-! ### Multiplication by a locally invariant weight -/

/-- Multiplication by a bounded real weight, as a continuous linear map. -/
def weightCLM (S : Lattice) (a : SectorConfig N → ℝ) (ma : Measurable a) (C : ℝ)
    (ha : ∀ x, |a x| ≤ C) : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N :=
  LinearMap.mkContinuous
    { toFun := weightMul S a ma C ha
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [weightMul_ae S a ma C ha (u+v), weightMul_ae S a ma C ha u, weightMul_ae S a ma C ha v,
          Lp.coeFn_add u v, Lp.coeFn_add (weightMul S a ma C ha u) (weightMul S a ma C ha v)]
          with x h1 h2 h3 h4 h5
        rw [h5, h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [weightMul_ae S a ma C ha (c • u), weightMul_ae S a ma C ha u,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (weightMul S a ma C ha u)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h4, h1, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    C (fun u => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [weightMul_ae S a ma C ha u] with x hx
      change ‖(weightMul S a ma C ha u) x‖ ≤ C * ‖u x‖
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))

/-- **Translation derivative of a product with a locally invariant weight.**
If near `t = 0` the weight is unchanged by the axis displacement wherever the
displaced vector is nonzero, the axis translation derivative of `a f` is
`a D`. -/
theorem hasDerivAt_translate_weight (S : Lattice) (f D : SpaceSpinL2 S N) (i : Fin N) (j : Fin 3)
    (hD : HasDerivAt (fun t => sectorTranslate S (sectorAxis i j t) f) D 0)
    (a : SectorConfig N → ℝ) (ma : Measurable a) (C : ℝ) (ha : ∀ x, |a x| ≤ C)
    (loc : ∀ᶠ t in nhds (0:ℝ), ∀ᵐ x ∂fermionConfigMeasure S N,
      f (sectorDisplace S (sectorAxis i j t) x) ≠ 0 → a (sectorDisplace S (sectorAxis i j t) x) = a x) :
    HasDerivAt (fun t => sectorTranslate S (sectorAxis i j t) (weightMul S a ma C ha f))
      (weightMul S a ma C ha D) 0 := by
  have base := ((weightCLM S a ma C ha).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hD
  refine base.congr_of_eventuallyEq ?_
  filter_upwards [loc] with t ht
  change sectorTranslate S (sectorAxis i j t) (weightMul S a ma C ha f) =
    weightMul S a ma C ha (sectorTranslate S (sectorAxis i j t) f)
  have pres := sectorDisplace_preserving (N := N) S (sectorAxis i j t)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (weightMul S a ma C ha f) pres,
    pres.quasiMeasurePreserving.ae (weightMul_ae S a ma C ha f),
    weightMul_ae S a ma C ha (sectorTranslate S (sectorAxis i j t) f),
    Lp.coeFn_compMeasurePreserving f pres, ht] with x h1 h2 h3 h4 h5
  change (Lp.compMeasurePreserving _ _ _ : SpaceSpinL2 S N) x = _
  rw [h1, Function.comp_apply, h2, h3]
  change _ = (a x : ℂ) * (Lp.compMeasurePreserving _ _ _ : SpaceSpinL2 S N) x
  rw [h4, Function.comp_apply]
  by_cases hf : f (sectorDisplace S (sectorAxis i j t) x) = 0
  · rw [hf, mul_zero, mul_zero]
  · rw [h5 hf]

/-! ### Relabelling -/

private lemma displace_perm (S : Lattice) (σ : Equiv.Perm (Fin N)) (i : Fin N) (j : Fin 3) (t : ℝ)
    (x : SectorConfig N) :
    sectorDisplace S (sectorAxis (σ.symm i) j t) (x ∘ σ) = (sectorDisplace S (sectorAxis i j t) x) ∘ σ := by
  classical
  funext k
  simp only [sectorDisplace, sectorAxis, Function.comp_apply]
  congr 3
  by_cases hk : σ k = i
  · subst hk
    simp
  · have hk' : k ≠ σ.symm i := fun h => hk (by rw [h, Equiv.apply_symm_apply])
    rw [Pi.single_eq_of_ne hk', Pi.single_eq_of_ne hk]

/-- Relabelling commutes with the axis translations: the translation of
electron `i` of `f ∘ σ` is the relabelled translation of electron `σ⁻¹ i`. -/
theorem translate_fermionPerm (S : Lattice) (σ : Equiv.Perm (Fin N)) (i : Fin N) (j : Fin 3) (t : ℝ)
    (f : SpaceSpinL2 S N) :
    sectorTranslate S (sectorAxis i j t) (fermionPerm S σ f) =
      fermionPerm S σ (sectorTranslate S (sectorAxis (σ.symm i) j t) f) := by
  have pres := sectorDisplace_preserving (N := N) S (sectorAxis i j t)
  have pres' := sectorDisplace_preserving (N := N) S (sectorAxis (σ.symm i) j t)
  have perm : MeasurePreserving (fun x : SectorConfig N => x ∘ σ) (fermionConfigMeasure S N)
      (fermionConfigMeasure S N) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (fermionPerm S σ f) pres,
    pres.quasiMeasurePreserving.ae (fermionPerm_apply_ae σ f),
    fermionPerm_apply_ae σ (sectorTranslate S (sectorAxis (σ.symm i) j t) f),
    perm.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f pres')] with x h1 h2 h3 h4
  change (Lp.compMeasurePreserving _ _ _ : SpaceSpinL2 S N) x = _
  rw [h1, Function.comp_apply, h2, h3]
  change _ = (Lp.compMeasurePreserving _ _ _ : SpaceSpinL2 S N) (x ∘ σ)
  rw [h4, Function.comp_apply, displace_perm]

/-- **Translation derivative of a relabelled vector.** -/
theorem hasDerivAt_translate_perm (S : Lattice) (σ : Equiv.Perm (Fin N)) (i : Fin N) (j : Fin 3)
    (f D : SpaceSpinL2 S N)
    (hD : HasDerivAt (fun t => sectorTranslate S (sectorAxis (σ.symm i) j t) f) D 0) :
    HasDerivAt (fun t => sectorTranslate S (sectorAxis i j t) (fermionPerm S σ f)) (fermionPerm S σ D) 0 := by
  have base := (((fermionPerm S σ).toContinuousLinearEquiv : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hD
  refine base.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact translate_fermionPerm S σ i j t f

end ThermalCrystals.PhysicalBoundary
