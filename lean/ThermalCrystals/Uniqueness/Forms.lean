import ThermalCrystals.H1Basics
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Cross-potential pairings on the canonical form domain are genuinely
integrable, by the pointwise quadratic bound and measurability. -/
theorem potential_pair_integrable {v : Cell → ℝ} {f g : Cell → ℂ}
    (hv : AEStronglyMeasurable v μcell) (hf : FormDom v f) (hg : FormDom v g) :
    Integrable (fun x => (v x : ℂ) * (conj (f x) * g x)) μcell := by
  have hm : AEStronglyMeasurable (fun x => (v x : ℂ) * (conj (f x) * g x)) μcell :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hv).mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable hf.1.1.aestronglyMeasurable).mul hg.1.1.aestronglyMeasurable)
  refine ((hf.2.add hg.2).div_const 2).mono' hm ?_
  filter_upwards with x
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, Pi.add_apply]
  have h := mul_nonneg (abs_nonneg (v x)) (sq_nonneg (‖f x‖ - ‖g x‖))
  nlinarith

/-- The raw canonical fibre form is invariant under a.e. replacement. -/
theorem form_ae_left (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    {f f' : Cell → ℂ} (h : f =ᵐ[μcell] f') (g : Cell → ℂ) :
    form L v κ f g = form L v κ f' g := by
  have hkin : kinForm L κ f g = kinForm L κ f' g := by
    unfold kinForm
    apply tsum_congr
    intro n
    rw [coeff_congr_ae h n]
  unfold form
  rw [hkin]
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

/-- Additivity of the kinetic form in its conjugate-linear argument. -/
theorem kinForm_add_left (L : Lattice) (κ : Fin 3 → ℝ) {f g h : Cell → ℂ}
    (hf : MemH1 f) (hg : MemH1 g) (hh : MemH1 h) :
    kinForm L κ (f + g) h = kinForm L κ f h + kinForm L κ g h := by
  unfold kinForm
  rw [← (summable_kinForm L κ hf hh).tsum_add (summable_kinForm L κ hg hh)]
  apply tsum_congr
  intro n
  rw [coeff_add hf.1 hg.1]
  simp only [map_add, add_mul, mul_add]

/-- Complex scaling in the conjugate-linear argument. -/
theorem kinForm_smul_left (L : Lattice) (κ : Fin 3 → ℝ) {f h : Cell → ℂ}
    (hf : MemH1 f) (hh : MemH1 h) (c : ℂ) :
    kinForm L κ (c • f) h = conj c * kinForm L κ f h := by
  unfold kinForm
  rw [← (summable_kinForm L κ hf hh).tsum_mul_left (conj c)]
  apply tsum_congr
  intro n
  rw [coeff_smul hf.1]
  simp only [map_mul]
  ring

/-- Full form additivity with the two potential cross-integrability obligations
explicit. It does not assume form boundedness of the potential. -/
theorem form_add_left (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    {f g h : Cell → ℂ} (hf : MemH1 f) (hg : MemH1 g) (hh : MemH1 h)
    (hfi : Integrable (fun x => (v x : ℂ) * (conj (f x) * h x)) μcell)
    (hgi : Integrable (fun x => (v x : ℂ) * (conj (g x) * h x)) μcell) :
    form L v κ (f + g) h = form L v κ f h + form L v κ g h := by
  unfold form
  rw [kinForm_add_left L κ hf hg hh]
  have he : (fun x => (v x : ℂ) * (starRingEnd ℂ ((f + g) x) * h x)) =
      (fun x => (v x : ℂ) * (conj (f x) * h x)) +
      (fun x => (v x : ℂ) * (conj (g x) * h x)) := by
    funext x
    simp [mul_add, add_mul]
  rw [he]
  change _ + (∫ x, ((v x : ℂ) * (conj (f x) * h x) + (v x : ℂ) * (conj (g x) * h x)) ∂μcell) = _
  rw [integral_add hfi hgi]
  ring

/-- Full form scaling. No hidden sum or integral splitting is used. -/
theorem form_smul_left (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    {f h : Cell → ℂ} (hf : MemH1 f) (hh : MemH1 h) (c : ℂ) :
    form L v κ (c • f) h = conj c * form L v κ f h := by
  unfold form
  rw [kinForm_smul_left L κ hf hh]
  have he : (fun x => (v x : ℂ) * (starRingEnd ℂ ((c • f) x) * h x)) =
      fun x => conj c * ((v x : ℂ) * (conj (f x) * h x)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  rw [he, integral_const_mul]
  ring
/-- Canonical Fourier H¹ is closed under arbitrary finite sums. -/
theorem memH1_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Cell → ℂ) :
    (∀ i ∈ s, MemH1 (f i)) → MemH1 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simpa using memH1_zero
  | @insert i s his ih =>
    intro hf
    have hi := hf i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = f i + fun x => ∑ j ∈ s, f j x := by
      funext x
      simp only [Finset.sum_insert his, Pi.add_apply]
    rw [heq]
    exact memH1_add hi hs

/-- The potential pairing of a finite sum is integrable when every component
pairing is integrable. -/
theorem potential_finset_sum_integrable {ι : Type*} (s : Finset ι)
    (v : Cell → ℝ) (f : ι → Cell → ℂ) (h : Cell → ℂ)
    (hp : ∀ i ∈ s, Integrable (fun x => (v x : ℂ) * (conj (f i x) * h x)) μcell) :
    Integrable (fun x => (v x : ℂ) * (conj (∑ i ∈ s, f i x) * h x)) μcell := by
  have heq : (fun x => (v x : ℂ) * (conj (∑ i ∈ s, f i x) * h x)) =
      fun x => ∑ i ∈ s, (v x : ℂ) * (conj (f i x) * h x) := by
    funext x
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [heq]
  exact integrable_finsetSum s hp

/-- The canonical form commutes with finite orbital expansions. Every split
potential integral is justified explicitly. -/
theorem form_finset_sum_left {ι : Type*} (s : Finset ι)
    (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    (f : ι → Cell → ℂ) {h : Cell → ℂ} (hh : MemH1 h) :
    (∀ i ∈ s, MemH1 (f i)) →
    (∀ i ∈ s, Integrable (fun x => (v x : ℂ) * (conj (f i x) * h x)) μcell) →
    form L v κ (fun x => ∑ i ∈ s, f i x) h = ∑ i ∈ s, form L v κ (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _; simp [form, kinForm, coeff]
  | @insert i s his ih =>
    intro hf hp
    have hfs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hps := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    have hsumH := memH1_finset_sum s f hfs
    have hsumP := potential_finset_sum_integrable s v f h hps
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = f i + fun x => ∑ j ∈ s, f j x := by
      funext x
      simp only [Finset.sum_insert his, Pi.add_apply]
    rw [heq, form_add_left L v κ (hf i (Finset.mem_insert_self i s)) hsumH hh
      (hp i (Finset.mem_insert_self i s)) hsumP,
      ih hfs hps, Finset.sum_insert his]

/-- Raw L² cross pairings are integrable. -/
theorem inner2_pair_integrable {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell) :
    Integrable (fun x => conj (f x) * g x) μcell := by
  have hh := L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)
  apply hh.congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp [RCLike.inner_apply, mul_comm]

/-- Inner products commute with finite orbital expansions. -/
theorem inner2_finset_sum_left {ι : Type*} (s : Finset ι) (f : ι → Cell → ℂ)
    {h : Cell → ℂ} (hh : MemLp h 2 μcell) (hf : ∀ i ∈ s, MemLp (f i) 2 μcell) :
    inner2 (fun x => ∑ i ∈ s, f i x) h = ∑ i ∈ s, inner2 (f i) h := by
  unfold inner2
  simp_rw [map_sum, Finset.sum_mul]
  exact integral_finsetSum s (fun i hi => inner2_pair_integrable (hf i hi) hh)

/-- Conjugate-linear scaling of the canonical raw L² pairing. -/
theorem inner2_smul_left (c : ℂ) (f h : Cell → ℂ) :
    inner2 (c • f) h = conj c * inner2 f h := by
  unfold inner2
  have he : (fun x => starRingEnd ℂ ((c • f) x) * h x) =
      fun x => conj c * (conj (f x) * h x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  rw [he, integral_const_mul]
end ThermalCrystals.Uniqueness
