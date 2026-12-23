module

public import ThermalCrystals.Ground.TwoHoleHeldForm

/-! # Summing the exterior form over ensemble levels and both distinguished spins -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting

private theorem integrate_finite_spin {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (F : Fin 2 × X → ℝ) (h : Integrable F (Measure.count.prod μ)) :
    (∫ p, F p ∂Measure.count.prod μ) = ∑ σ : Fin 2, ∫ x, F (σ,x) ∂μ := by
  rw [integral_prod F h, integral_count]

private theorem integrable_finite_spin {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : Fin 2 × X → ℝ} (hF : Measurable F) (h : ∀ σ : Fin 2, Integrable (fun p => F (σ,p)) μ) :
    Integrable F (Measure.count.prod μ) := by
  exact (integrable_prod_iff hF.stronglyMeasurable.aestronglyMeasurable).2
    ⟨ae_of_all _ h, Integrable.of_finite⟩

/-- Fubini's series for a signed integrable real scalar on the two-tag column. -/
theorem hasSum_twoHole_columnIntegral {S : Lattice} {n : ℕ} {F : TwoColumnIndex n → ℝ}
    (hF : Integrable F (twoTagColumnMeasure S n)) :
    HasSum (fun k => ∑ σ : Fin 2, ∑ τ : Fin 2, ∫ q, F (k,σ,τ,q) ∂fermionConfigMeasure S n)
      (∫ p, F p ∂twoTagColumnMeasure S n) := by
  let μ := fermionConfigMeasure S n
  let ν := (Measure.count : Measure (Fin 2)).prod μ
  let υ := (Measure.count : Measure (Fin 2)).prod ν
  have h := hF.integral_prod_left
  have hs : Summable (fun k : ℕ => ∫ a, F (k,a) ∂υ) := (integrable_count_iff.1 h).of_norm
  have hk (k : ℕ) : (∫ a, F (k,a) ∂υ) = ∑ σ : Fin 2, ∑ τ : Fin 2, ∫ q, F (k,σ,τ,q) ∂μ := by
    have h1 := forall_of_count_ae hF.prod_right_ae k
    rw [integrate_finite_spin _ h1]
    apply Finset.sum_congr rfl
    intro σ _
    exact integrate_finite_spin _ (forall_of_count_ae h1.prod_right_ae σ)
  change HasSum _ (∫ p, F p ∂Measure.count.prod υ)
  rw [integral_prod _ hF, integral_countable h]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact hs.hasSum.congr_fun fun k => (hk k).symm

theorem hasSum_norm_sq_twoHoleSlice {S : Lattice} {n : ℕ} (v : ColumnSpace' S n) :
    HasSum (fun k => ∑ α : Fin 2, ∑ β : Fin 2, ‖twoHoleSlice v k α β‖^2) (‖v‖^2) := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have idv := norm_sq_toLp (Lp.memLp v)
  rw [Lp.toLp_coeFn] at idv
  rw [idv]
  apply (hasSum_twoHole_columnIntegral h).congr_fun
  intro k
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  exact norm_sq_toLp (memLp_twoHoleSlice v k α β)

theorem twoHole_kinetic_hasSum {S : Lattice} {n : ℕ} {c R : Cell} {δ : ℝ}
    {v : ColumnSpace' S n} (hv : TwoHoleFormDomain c R δ v) :
    HasSum (fun k => ∑ α : Fin 2, ∑ β : Fin 2,
      (sectorKin S (twoHoleSlice v k α β) (twoHoleSlice v k α β)).re) (twoHoleKineticForm v) := by
  let K (k : ℕ) (α β : Fin 2) := sectorKin S (twoHoleSlice v k α β) (twoHoleSlice v k α β)
  have hK (k : ℕ) (α β : Fin 2) : ((K k α β).re : ℂ) = K k α β :=
    Complex.ext rfl (by simp [K, (sectorKin_self_nonneg S _).1])
  have hKe (k : ℕ) : ((∑ α : Fin 2, ∑ β : Fin 2, (K k α β).re : ℝ) : ℂ) =
      ∑ α : Fin 2, ∑ β : Fin 2, K k α β := by push_cast; simp only [hK]
  have hc := (Complex.ofRealCLM.hasSum hv.kin_summable.hasSum).congr_fun (fun k => (hKe k).symm)
  change HasSum _ (∑' k, ∑ α : Fin 2, ∑ β : Fin 2, K k α β).re
  rw [hc.tsum_eq]
  exact hv.kin_summable.hasSum

theorem integrable_of_twoHole_slice_majorant {S : Lattice} {n : ℕ} (F : TwoColumnIndex n → ℝ)
    (hF : Measurable F) (hi : ∀ k α β, Integrable (fun q => F (k,α,β,q)) (fermionConfigMeasure S n))
    (hs : Summable fun k => ∑ α : Fin 2, ∑ β : Fin 2, ∫ q, |F (k,α,β,q)| ∂fermionConfigMeasure S n) :
    Integrable F (twoTagColumnMeasure S n) := by
  let μ := fermionConfigMeasure S n
  let ν := (Measure.count : Measure (Fin 2)).prod μ
  let υ := (Measure.count : Measure (Fin 2)).prod ν
  have h1 (k : ℕ) (α : Fin 2) : Integrable (fun p => F (k,α,p)) ν :=
    integrable_finite_spin (hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) (hi k α)
  have h2 (k : ℕ) : Integrable (fun p => F (k,p)) υ :=
    integrable_finite_spin (hF.comp (measurable_const.prodMk measurable_id)) (h1 k)
  have eq (k : ℕ) : (∫ p, ‖F (k,p)‖ ∂υ) = ∑ α : Fin 2, ∑ β : Fin 2, ∫ q, |F (k,α,β,q)| ∂μ := by
    rw [integrate_finite_spin _ (h2 k).norm]
    apply Finset.sum_congr rfl
    intro α _
    exact integrate_finite_spin _ (h1 k α).norm
  apply (integrable_prod_iff hF.stronglyMeasurable.aestronglyMeasurable).2
  refine ⟨ae_of_all _ h2, integrable_count_iff.2 ?_⟩
  apply hs.congr
  intro k
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), eq]

/-- A uniform absolute form bound in each spectator slice permits summation over the full
ordered-spin column. A lower bound per unit mass retains exactly the same constant. -/
theorem twoHole_column_form_lower {S : Lattice} {n : ℕ} {c R : Cell} {δ : ℝ}
    {v : ColumnSpace' S n} (hv : TwoHoleFormDomain c R δ v) {P : SectorConfig n → ℝ} (hP : Measurable P)
    (D : ℝ) (h : ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), ∀ k α β, let u := twoHoleSlice v k α β
      Integrable (fun q => P q * ‖u q‖^2) (fermionConfigMeasure S n) ∧
      (∫ q, |P q| *‖u q‖^2 ∂fermionConfigMeasure S n) ≤ a*(sectorKin S u u).re+b*‖u‖^2 ∧
      -D*‖u‖^2 ≤ (sectorKin S u u).re + ∫ q, P q*‖u q‖^2 ∂fermionConfigMeasure S n) :
    Integrable (fun p : TwoColumnIndex n => P p.2.2.2 * ‖v p‖^2) (twoTagColumnMeasure S n) ∧
    -D*‖v‖^2 ≤ twoHoleKineticForm v + ∫ p : TwoColumnIndex n, P p.2.2.2 * ‖v p‖^2 ∂twoTagColumnMeasure S n := by
  obtain ⟨a,_,b,_,H⟩ := h
  let μ := fermionConfigMeasure S n
  let F (p : TwoColumnIndex n) := P p.2.2.2 * ‖v p‖^2
  let K (k : ℕ) (α β : Fin 2) := (sectorKin S (twoHoleSlice v k α β) (twoHoleSlice v k α β)).re
  let m (k : ℕ) (α β : Fin 2) := ‖twoHoleSlice v k α β‖^2
  have hF : Measurable F := (hP.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).mul
    ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2)
  have aeF (k : ℕ) (α β : Fin 2) : (fun q => P q * ‖twoHoleSlice v k α β q‖^2) =ᵐ[μ] fun q => F (k,α,β,q) :=
    (twoHoleSlice_ae v k α β).mono fun q eq => by simp only [F,eq]
  have hi (k : ℕ) (α β : Fin 2) := (H k α β).1.congr (aeF k α β)
  have absle (k : ℕ) (α β : Fin 2) : (∫ q, |F (k,α,β,q)| ∂μ) ≤ a*K k α β+b*m k α β := by
    rw [integral_congr_ae ((aeF k α β).mono fun q e => congrArg abs e.symm)]
    simpa only [abs_mul, abs_sq, K, m, μ] using (H k α β).2.1
  have hkin := twoHole_kinetic_hasSum hv
  have hmass := hasSum_norm_sq_twoHoleSlice v
  have hs := ((hkin.mul_left a).add (hmass.mul_left b)).summable
  have iF : Integrable F (twoTagColumnMeasure S n) := by
    apply integrable_of_twoHole_slice_majorant F hF hi
    apply hs.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => abs_nonneg _)
    intro k
    have e := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun α _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun β _ => absle k α β))
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Pi.add_apply, K, m] using e
  refine ⟨iF, ?_⟩
  have htotal := hasSum_twoHole_columnIntegral iF
  apply hasSum_le _ ((hmass.mul_left (-D))) (hkin.add htotal)
  intro k
  have e := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun α _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun β _ =>
      (H k α β).2.2.trans_eq (congrArg (_ + ·) (integral_congr_ae (aeF k α β)))))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Pi.add_apply, K, m] using e

end ThermalCrystals.Ground
