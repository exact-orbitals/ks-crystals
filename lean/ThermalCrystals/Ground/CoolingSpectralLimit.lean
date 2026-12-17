import ThermalCrystals.Ground.FourierFieldOperator
import ThermalCrystals.Ground.CoolingOccupation

/-!
# The spectral rule passes to the limit occupation field

Let occupation fields `γ j` have Fourier matrices converging weakly in `L²` of the zone to a
field `Γ` that is cap-two with summable diagonal on almost every fibre. Let `T κ` be a bounded,
measurable family of operators such that, on almost every fibre, `(γ j κ − q) T κ → 0` in
operator norm. Then on almost every fibre the limit operator satisfies `(Γ κ − q) T κ = 0`.

* `fourierField_cutoff_limit`: the matrix form, `Σ_c Γ a c κ ⟨e_c, T κ e_b⟩ = q ⟨e_a, T κ e_b⟩`.
* `fourierField_cutoff_operator`: the operator form, `(Γop κ − q) ∘ T κ = 0`.

The proof compresses to finitely many Fourier modes; the omitted part is controlled by
`‖T κ e_b − P_S T κ e_b‖`, which tends to zero in `L¹` of the zone by dominated convergence,
uniformly along the sequence because every occupation has operator norm at most two.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section
namespace ThermalCrystals.Ground

local instance spectralLimitOperatorNormedGroup : NormedAddCommGroup
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance spectralLimitOperatorNormedSpace : NormedSpace ℂ
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

local notation "H" => Lp ℂ 2 μcell
local notation "Op" => H →L[ℂ] H
local notation "Z" => Fin 3 → ℤ
local notation "K" => Fin 3 → ℝ

/-- Every one-fibre occupation has operator norm at most two. -/
theorem densityMatrix_operator_norm_le_two (γ : DensityMatrix) : ‖γ.operator‖ ≤ 2 :=
  norm_le_two_of_capTwo _ fun x => ⟨γ.operator_quadratic_im_zero x, γ.operator_pauli x⟩

/-- The Fourier compression of a matrix element: the error is the operator norm times the
omitted part of the vector. -/
theorem inner_apply_sub_compress (A : Op) (a : Z) (S : Finset Z) (y : H) :
    ‖inner ℂ (fourierVector a) (A y) - ∑ c ∈ S,
        inner ℂ (fourierVector a) (A (fourierVector c)) * inner ℂ (fourierVector c) y‖ ≤
      ‖A‖ * ‖y - fourierCompress S y‖ := by
  have h : ∑ c ∈ S, inner ℂ (fourierVector a) (A (fourierVector c)) *
      inner ℂ (fourierVector c) y = inner ℂ (fourierVector a) (A (fourierCompress S y)) := by
    rw [fourierCompress_apply, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
  rw [h, ← inner_sub_right, ← map_sub]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [fourierVector_norm, one_mul]
  exact A.le_opNorm _

theorem norm_sub_fourierCompress_le (S : Finset Z) (y : H) :
    ‖y - fourierCompress S y‖ ≤ ‖y‖ := by
  have h := norm_sub_fourierCompress_sq S y
  have h0 : 0 ≤ ∑ a ∈ S, ‖inner ℂ (fourierVector a) y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

/-- Finite Fourier compressions converge strongly to the identity. -/
theorem tendsto_fourierCompress (y : H) :
    Tendsto (fun S : Finset Z => ‖y - fourierCompress S y‖) atTop (𝓝 0) := by
  have hs := (hasSum_fourier_norm_sq y)
  have hsq : Tendsto (fun S : Finset Z => ‖y - fourierCompress S y‖ ^ 2) atTop (𝓝 0) := by
    simp only [norm_sub_fourierCompress_sq]
    rw [← sub_self (‖y‖ ^ 2)]
    exact (tendsto_const_nhds (x := ‖y‖ ^ 2)).sub hs
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- The spectral rule passes to the weak limit field, in matrix form. -/
theorem fourierField_cutoff_limit (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (fun κ => fourierEntry (γ j κ) a b) zoneMeasure)
    {Γ : FourierField} (hΓ : ∀ a b, MemLp (Γ a b) 2 zoneMeasure)
    (weak : ∀ a b (ψ : K → ℂ), MemLp ψ 2 zoneMeasure →
      Tendsto (fun j => ∫ κ, fourierEntry (γ j κ) a b * ψ κ ∂zoneMeasure) atTop
        (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure)))
    (hC : ∀ᵐ κ ∂zoneMeasure, ∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn (fun a b => Γ a b κ) S c)
    (hm : ∀ᵐ κ ∂zoneMeasure, Summable fun a => (Γ a a κ).re)
    (T : K → Op) (hT : AEStronglyMeasurable T zoneMeasure) {C : ℝ} (hTC : ∀ κ, ‖T κ‖ ≤ C)
    (q : ℂ) (hconv : ∀ᵐ κ ∂zoneMeasure,
      Tendsto (fun j => ((γ j κ).operator - q • (1 : Op)) * T κ) atTop (𝓝 0)) :
    ∀ᵐ κ ∂zoneMeasure, ∀ a b, fourierFieldRow (fun a b => Γ a b κ) a (T κ (fourierVector b)) =
      q * inner ℂ (fourierVector a) (T κ (fourierVector b)) := by
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hTC 0)
  -- the tested vectors and their Fourier coefficients
  let y : K → H := fun κ => T κ (fourierVector b)
  let t : Z → K → ℂ := fun c κ => inner ℂ (fourierVector c) (y κ)
  have hy : AEStronglyMeasurable y zoneMeasure :=
    (ContinuousLinearMap.apply ℂ H (fourierVector b)).continuous.comp_aestronglyMeasurable hT
  have hyC (κ : K) : ‖y κ‖ ≤ C := by
    refine ((T κ).le_opNorm _).trans ?_
    rw [fourierVector_norm, mul_one]
    exact hTC κ
  have ht (c : Z) : AEStronglyMeasurable (t c) zoneMeasure :=
    aestronglyMeasurable_const.inner hy
  have htC (c : Z) (κ : K) : ‖t c κ‖ ≤ C := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [fourierVector_norm, one_mul]
    exact hyC κ
  -- the omitted part and its integral
  let r : Finset Z → K → ℝ := fun S κ => ‖y κ - fourierCompress S (y κ)‖
  have hr (S : Finset Z) : AEStronglyMeasurable (r S) zoneMeasure :=
    (continuous_norm.comp (continuous_id.sub (fourierCompress S).continuous)).comp_aestronglyMeasurable hy
  have hrC (S : Finset Z) (κ : K) : ‖r S κ‖ ≤ C := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_fourierCompress_le S _).trans (hyC κ)
  have hri (S : Finset Z) : Integrable (r S) zoneMeasure :=
    Integrable.of_bound (hr S) C (.of_forall (hrC S))
  let ε : Finset Z → ℝ := fun S => ∫ κ, r S κ ∂zoneMeasure
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := zoneMeasure)
      (l := (atTop : Filter (Finset Z))) (F := r) (f := fun _ => (0 : ℝ)) (fun _ => C)
      (.of_forall hr) (.of_forall fun S => .of_forall (hrC S)) (integrable_const C)
      (.of_forall fun κ => tendsto_fourierCompress (y κ))
    simpa using h
  have hrs (S : Finset Z) (s : Set K) : ∫ κ in s, r S κ ∂zoneMeasure ≤ ε S :=
    setIntegral_le_integral (hri S) (.of_forall fun _ => norm_nonneg _)
  -- compressed fields
  let F : ℕ → Finset Z → K → ℂ := fun j S κ => ∑ c ∈ S, fourierEntry (γ j κ) a c * t c κ
  let G : Finset Z → K → ℂ := fun S κ => ∑ c ∈ S, Γ a c κ * t c κ
  let Fj : ℕ → K → ℂ := fun j κ => inner ℂ (fourierVector a) ((γ j κ).operator (y κ))
  let Gi : K → ℂ := fun κ => fourierFieldRow (fun a b => Γ a b κ) a (y κ)
  have hFS (j : ℕ) (S : Finset Z) (κ : K) : ‖Fj j κ - F j S κ‖ ≤ 2 * r S κ :=
    (inner_apply_sub_compress (γ j κ).operator a S (y κ)).trans
      (mul_le_mul_of_nonneg_right (densityMatrix_operator_norm_le_two _) (norm_nonneg _))
  have hGS : ∀ᵐ κ ∂zoneMeasure, ∀ S, ‖Gi κ - G S κ‖ ≤ 2 * r S κ := by
    filter_upwards [hC, hm] with κ h1 h2 S
    have e1 : Gi κ = inner ℂ (fourierVector a) (fourierFieldOperator h1 h2 (y κ)) :=
      (inner_fourierFieldOperator h1 h2 a (y κ)).symm
    have e2 : G S κ = ∑ c ∈ S, inner ℂ (fourierVector a)
        (fourierFieldOperator h1 h2 (fourierVector c)) * inner ℂ (fourierVector c) (y κ) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [fourierFieldOperator_entry]
    rw [e1, e2]
    exact (inner_apply_sub_compress _ a S (y κ)).trans
      (mul_le_mul_of_nonneg_right (fourierFieldOperator_norm_le_two h1 h2) (norm_nonneg _))
  have hFm (j : ℕ) (S : Finset Z) : AEStronglyMeasurable (F j S) zoneMeasure :=
    Finset.aestronglyMeasurable_fun_sum _ fun c _ => (hmeas j a c).mul (ht c)
  have hGm (S : Finset Z) : AEStronglyMeasurable (G S) zoneMeasure :=
    Finset.aestronglyMeasurable_fun_sum _ fun c _ => (hΓ a c).aestronglyMeasurable.mul (ht c)
  have hlimF (j : ℕ) : ∀ᵐ κ ∂zoneMeasure, Tendsto (fun S => F j S κ) atTop (𝓝 (Fj j κ)) :=
    .of_forall fun κ => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun S => ?_)
        ((tendsto_fourierCompress (y κ)).const_mul 2 |>.trans_eq (by simp) |> id)
      rw [norm_sub_rev]; exact hFS j S κ
  have hlimG : ∀ᵐ κ ∂zoneMeasure, Tendsto (fun S => G S κ) atTop (𝓝 (Gi κ)) := by
    filter_upwards [hGS] with κ hκ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun S => ?_)
      ((tendsto_fourierCompress (y κ)).const_mul 2 |>.trans_eq (by simp) |> id)
    rw [norm_sub_rev]; exact hκ S
  have hFjm (j : ℕ) : AEStronglyMeasurable (Fj j) zoneMeasure :=
    aestronglyMeasurable_of_tendsto_ae atTop (hFm j) (hlimF j)
  have hGim : AEStronglyMeasurable Gi zoneMeasure :=
    aestronglyMeasurable_of_tendsto_ae atTop hGm hlimG
  have hFjC (j : ℕ) (κ : K) : ‖Fj j κ‖ ≤ 2 * C := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [fourierVector_norm, one_mul]
    exact ((γ j κ).operator.le_opNorm _).trans
      (mul_le_mul (densityMatrix_operator_norm_le_two _) (hyC κ) (norm_nonneg _) (by norm_num))
  have hGiC : ∀ᵐ κ ∂zoneMeasure, ‖Gi κ‖ ≤ 2 * C := by
    filter_upwards [hC, hm] with κ h1 h2
    rw [show Gi κ = inner ℂ (fourierVector a) (fourierFieldOperator h1 h2 (y κ)) from
      (inner_fourierFieldOperator h1 h2 a (y κ)).symm]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [fourierVector_norm, one_mul]
    exact ((fourierFieldOperator h1 h2).le_opNorm _).trans
      (mul_le_mul (fourierFieldOperator_norm_le_two h1 h2) (hyC κ) (norm_nonneg _) (by norm_num))
  have hFji (j : ℕ) : Integrable (Fj j) zoneMeasure :=
    Integrable.of_bound (hFjm j) (2 * C) (.of_forall (hFjC j))
  have hGii : Integrable Gi zoneMeasure := Integrable.of_bound hGim (2 * C) hGiC
  have hti : Integrable (fun κ => q * t a κ) zoneMeasure :=
    (Integrable.of_bound (ht a) C (.of_forall (htC a))).const_mul q
  -- pointwise limit of the actual matrix elements
  have hpt : ∀ᵐ κ ∂zoneMeasure, Tendsto (fun j => Fj j κ) atTop (𝓝 (q * t a κ)) := by
    filter_upwards [hconv] with κ hκ
    have h := ((innerSL ℂ (fourierVector a)).continuous.comp
      (ContinuousLinearMap.apply ℂ H (fourierVector b)).continuous).tendsto 0 |>.comp hκ
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply, map_zero,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, innerSL_apply_apply,
      inner_sub_right, inner_smul_right] at h
    have := h.add (tendsto_const_nhds (x := q * t a κ))
    simpa [Fj, t, y] using this
  -- the integrals over every measurable set agree
  have hset (s : Set K) (hs : MeasurableSet s) :
      ∫ κ in s, (Gi κ - q * t a κ) ∂zoneMeasure = 0 := by
    have hX : ∫ κ in s, (Gi κ - q * t a κ) ∂zoneMeasure =
        (∫ κ in s, Gi κ ∂zoneMeasure) - ∫ κ in s, q * t a κ ∂zoneMeasure :=
      integral_sub hGii.integrableOn hti.integrableOn
    rw [hX, ← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    -- limit of the actual elements
    have L1 : Tendsto (fun j => ∫ κ in s, Fj j κ ∂zoneMeasure) atTop
        (𝓝 (∫ κ in s, q * t a κ ∂zoneMeasure)) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * C)
        (.of_forall fun j => (hFjm j).restrict) (.of_forall fun j => ae_restrict_of_ae
          (.of_forall (hFjC j))) (integrable_const _) (ae_restrict_of_ae hpt)
    -- weak limit of the compressed elements
    have L2 (S : Finset Z) : Tendsto (fun j => ∫ κ in s, F j S κ ∂zoneMeasure) atTop
        (𝓝 (∫ κ in s, G S κ ∂zoneMeasure)) := by
      have hc (c : Z) : Tendsto (fun j => ∫ κ in s, fourierEntry (γ j κ) a c * t c κ
          ∂zoneMeasure) atTop (𝓝 (∫ κ in s, Γ a c κ * t c κ ∂zoneMeasure)) := by
        have hψ : MemLp (s.indicator (t c)) 2 zoneMeasure :=
          MemLp.of_bound ((ht c).indicator hs) C (.of_forall fun κ => by
            by_cases h : κ ∈ s <;> simp [h, htC c κ, hC0])
        have e (f : K → ℂ) : ∫ κ, f κ * s.indicator (t c) κ ∂zoneMeasure =
            ∫ κ in s, f κ * t c κ ∂zoneMeasure := by
          rw [← integral_indicator hs]
          congr 1
          funext κ
          by_cases h : κ ∈ s <;> simp [h]
        have h := weak a c _ hψ
        rw [e] at h
        exact h.congr fun j => e _
      have hiF (j : ℕ) (c : Z) : Integrable (fun κ => fourierEntry (γ j κ) a c * t c κ)
          (zoneMeasure.restrict s) :=
        (Integrable.of_bound ((hmeas j a c).mul (ht c)) (2 * C) (.of_forall fun κ => by
          rw [Pi.mul_apply, norm_mul]
          exact mul_le_mul (norm_fourierEntry_le _ _ _) (htC c κ) (norm_nonneg _)
            (by norm_num))).integrableOn
      have hiG (c : Z) : Integrable (fun κ => Γ a c κ * t c κ) (zoneMeasure.restrict s) :=
        (((hΓ a c).integrable one_le_two).bdd_mul (ht c) (.of_forall (htC c))).integrableOn
          |>.congr (.of_forall fun κ => mul_comm _ _)
      simp only [F, G]
      rw [integral_finsetSum _ fun c _ => hiG c]
      simp only [integral_finsetSum _ fun c _ => hiF _ c]
      exact tendsto_finsetSum _ fun c _ => hc c
    have bF (j : ℕ) (S : Finset Z) : ‖(∫ κ in s, Fj j κ ∂zoneMeasure) -
        ∫ κ in s, F j S κ ∂zoneMeasure‖ ≤ 2 * ε S := by
      have hFSi : Integrable (F j S) zoneMeasure := by
        refine integrable_finsetSum _ fun c _ => ?_
        refine Integrable.of_bound ((hmeas j a c).mul (ht c)) (2 * C) (.of_forall fun κ => ?_)
        rw [norm_mul]
        exact mul_le_mul (norm_fourierEntry_le _ _ _) (htC c κ) (norm_nonneg _) (by norm_num)
      rw [← integral_sub (hFji j).integrableOn hFSi.integrableOn]
      refine (norm_integral_le_of_norm_le (g := fun κ => 2 * r S κ)
        ((hri S).const_mul 2).integrableOn (.of_forall fun κ => hFS j S κ)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hrs S s) (by norm_num)
    have bG (S : Finset Z) : ‖(∫ κ in s, Gi κ ∂zoneMeasure) -
        ∫ κ in s, G S κ ∂zoneMeasure‖ ≤ 2 * ε S := by
      have hGSi : Integrable (G S) zoneMeasure := by
        refine integrable_finsetSum _ fun c _ => ?_
        exact (((hΓ a c).integrable one_le_two).bdd_mul (ht c) (.of_forall (htC c))).congr
          (.of_forall fun κ => mul_comm _ _)
      rw [← integral_sub hGii.integrableOn hGSi.integrableOn]
      refine (norm_integral_le_of_norm_le (g := fun κ => 2 * r S κ)
        ((hri S).const_mul 2).integrableOn (ae_restrict_of_ae (hGS.mono fun κ h => h S))).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hrs S s) (by norm_num)
    have key (S : Finset Z) : ‖(∫ κ in s, Gi κ ∂zoneMeasure) -
        ∫ κ in s, q * t a κ ∂zoneMeasure‖ ≤ 4 * ε S := by
      have lim : Tendsto (fun j => 2 * ε S + ‖(∫ κ in s, G S κ ∂zoneMeasure) -
          ∫ κ in s, F j S κ ∂zoneMeasure‖ + 2 * ε S + ‖(∫ κ in s, Fj j κ ∂zoneMeasure) -
          ∫ κ in s, q * t a κ ∂zoneMeasure‖) atTop (𝓝 (2 * ε S + 0 + 2 * ε S + 0)) := by
        refine ((tendsto_const_nhds.add ?_).add tendsto_const_nhds).add ?_
        · simpa [norm_sub_rev] using ((L2 S).sub_const (∫ κ in s, G S κ ∂zoneMeasure)).norm
        · simpa using (L1.sub_const (∫ κ in s, q * t a κ ∂zoneMeasure)).norm
      refine ge_of_tendsto' (lim.trans_eq (by ring)) fun j => ?_
      have := norm_sub_le_norm_sub_add_norm_sub (∫ κ in s, Gi κ ∂zoneMeasure)
        (∫ κ in s, G S κ ∂zoneMeasure) (∫ κ in s, q * t a κ ∂zoneMeasure)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (∫ κ in s, G S κ ∂zoneMeasure)
        (∫ κ in s, F j S κ ∂zoneMeasure) (∫ κ in s, q * t a κ ∂zoneMeasure)
      have h3 := norm_sub_le_norm_sub_add_norm_sub (∫ κ in s, F j S κ ∂zoneMeasure)
        (∫ κ in s, Fj j κ ∂zoneMeasure) (∫ κ in s, q * t a κ ∂zoneMeasure)
      have h4 := bF j S
      rw [norm_sub_rev] at h4
      linarith [bG S]
    exact ge_of_tendsto' (by simpa using hε.const_mul 4) key |>.trans_eq rfl |> fun h => by
      simpa using h
  have hzero := (hGii.sub hti).ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => hset s hs
  filter_upwards [hzero] with κ hκ
  exact sub_eq_zero.mp hκ

/-- Two cell vectors with the same Fourier coefficients are equal. -/
theorem eq_of_fourier_inner {x y : H}
    (h : ∀ a, inner ℂ (fourierVector a) x = inner ℂ (fourierVector a) y) : x = y := by
  apply fourierBasis.repr.injective
  apply lp.ext
  funext a
  rw [fourierBasis.repr_apply_apply, fourierBasis.repr_apply_apply]
  exact h a

/-- Two bounded operators agreeing on the Fourier basis are equal. -/
theorem op_ext_fourier {A B : Op} (h : ∀ b, A (fourierVector b) = B (fourierVector b)) :
    A = B := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr fourierBasis.dense_span)
  rintro _ ⟨b, rfl⟩
  exact h b

/-- The spectral rule passes to the weak limit field, in operator form. -/
theorem fourierField_cutoff_operator (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (fun κ => fourierEntry (γ j κ) a b) zoneMeasure)
    {Γ : FourierField} (hΓ : ∀ a b, MemLp (Γ a b) 2 zoneMeasure)
    (weak : ∀ a b (ψ : K → ℂ), MemLp ψ 2 zoneMeasure →
      Tendsto (fun j => ∫ κ, fourierEntry (γ j κ) a b * ψ κ ∂zoneMeasure) atTop
        (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure)))
    (hC : ∀ᵐ κ ∂zoneMeasure, ∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn (fun a b => Γ a b κ) S c)
    (hm : ∀ᵐ κ ∂zoneMeasure, Summable fun a => (Γ a a κ).re)
    (T : K → Op) (hT : AEStronglyMeasurable T zoneMeasure) {C : ℝ} (hTC : ∀ κ, ‖T κ‖ ≤ C)
    (q : ℂ) (hconv : ∀ᵐ κ ∂zoneMeasure,
      Tendsto (fun j => ((γ j κ).operator - q • (1 : Op)) * T κ) atTop (𝓝 0)) :
    ∀ᵐ κ ∂zoneMeasure, ∀ (h1 : ∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn (fun a b => Γ a b κ) S c)
      (h2 : Summable fun a => (Γ a a κ).re),
      fourierFieldOperator h1 h2 * T κ = q • T κ := by
  filter_upwards [fourierField_cutoff_limit γ hmeas hΓ weak hC hm T hT hTC q hconv] with κ hκ h1 h2
  refine op_ext_fourier fun b => eq_of_fourier_inner fun a => ?_
  rw [ContinuousLinearMap.mul_apply, inner_fourierFieldOperator, hκ a b,
    ContinuousLinearMap.smul_apply, inner_smul_right]

/-- Monotone convergence: a field with nonnegative diagonal whose retained traces have
uniformly bounded integrals has summable diagonal on almost every fibre, and its full trace
is integrable with the same bound. -/
theorem ae_summable_diag {Γ : FourierField} (hΓ : ∀ a b, MemLp (Γ a b) 2 zoneMeasure)
    (hpos : ∀ᵐ κ ∂zoneMeasure, ∀ a, 0 ≤ (Γ a a κ).re) {N : ℝ}
    (htr : ∀ S : Finset Z, ∫ κ, ∑ a ∈ S, (Γ a a κ).re ∂zoneMeasure ≤ N) :
    (∀ᵐ κ ∂zoneMeasure, Summable fun a => (Γ a a κ).re) ∧
      Integrable (fun κ => ∑' a, (Γ a a κ).re) zoneMeasure ∧
      ∫ κ, ∑' a, (Γ a a κ).re ∂zoneMeasure ≤ N := by
  let f : Z → K → ℝ≥0∞ := fun a κ => ENNReal.ofReal (Γ a a κ).re
  have hre (a : Z) : Integrable (fun κ => (Γ a a κ).re) zoneMeasure :=
    ((hΓ a a).integrable one_le_two).re
  have hf (a : Z) : AEMeasurable (f a) zoneMeasure :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hre a).aemeasurable
  have hN : 0 ≤ N := (le_of_eq (by simp)).trans (htr ∅)
  have hS (S : Finset Z) : ∑ a ∈ S, ∫⁻ κ, f a κ ∂zoneMeasure ≤ ENNReal.ofReal N := by
    rw [← lintegral_finsetSum' S fun a _ => hf a]
    have hint : Integrable (fun κ => ∑ a ∈ S, (Γ a a κ).re) zoneMeasure :=
      integrable_finsetSum _ fun a _ => hre a
    have hnn : 0 ≤ᵐ[zoneMeasure] fun κ => ∑ a ∈ S, (Γ a a κ).re :=
      hpos.mono fun κ h => Finset.sum_nonneg fun a _ => h a
    calc ∫⁻ κ, ∑ a ∈ S, f a κ ∂zoneMeasure
        = ∫⁻ κ, ENNReal.ofReal (∑ a ∈ S, (Γ a a κ).re) ∂zoneMeasure := by
          refine lintegral_congr_ae (hpos.mono fun κ h => ?_)
          exact (ENNReal.ofReal_sum_of_nonneg fun a _ => h a).symm
      _ = ENNReal.ofReal (∫ κ, ∑ a ∈ S, (Γ a a κ).re ∂zoneMeasure) :=
          (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
      _ ≤ ENNReal.ofReal N := ENNReal.ofReal_le_ofReal (htr S)
  have htot : ∫⁻ κ, ∑' a, f a κ ∂zoneMeasure ≤ ENNReal.ofReal N := by
    rw [lintegral_tsum hf]
    exact ENNReal.summable.tsum_le_of_sum_le hS
  have hmeas : AEMeasurable (fun κ => ∑' a, f a κ) zoneMeasure := AEMeasurable.tsum hf
  have hfin : ∀ᵐ κ ∂zoneMeasure, ∑' a, f a κ < ⊤ :=
    ae_lt_top' hmeas (htot.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum : ∀ᵐ κ ∂zoneMeasure, Summable fun a => (Γ a a κ).re := by
    filter_upwards [hfin, hpos] with κ h hp
    have h' := ENNReal.summable_toReal h.ne
    refine h'.congr fun a => ?_
    simp [f, ENNReal.toReal_ofReal (hp a)]
  have heq : (fun κ => ∑' a, (Γ a a κ).re) =ᵐ[zoneMeasure] fun κ => (∑' a, f a κ).toReal := by
    filter_upwards [hfin, hpos] with κ h hp
    rw [ENNReal.tsum_toReal_eq fun a => (ENNReal.ofReal_lt_top).ne]
    exact tsum_congr fun a => (ENNReal.toReal_ofReal (hp a)).symm
  have hint : Integrable (fun κ => (∑' a, f a κ).toReal) zoneMeasure :=
    integrable_toReal_of_lintegral_ne_top hmeas (htot.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hsum, hint.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_toReal hmeas hfin]
  exact ENNReal.toReal_le_of_le_ofReal hN htot

end ThermalCrystals.Ground
