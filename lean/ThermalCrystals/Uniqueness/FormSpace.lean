import ThermalCrystals.Uniqueness.Cross
import ThermalCrystals.Uniqueness.FiniteForm
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness

theorem formDom_add {v : Cell → ℝ} (hv : AEStronglyMeasurable v μcell)
    {f g : Cell → ℂ} (hf : FormDom v f) (hg : FormDom v g) : FormDom v (f+g) := by
  refine ⟨memH1_add hf.1 hg.1, ?_⟩
  have hm := hv.norm.mul ((hf.1.1.add hg.1.1).aestronglyMeasurable.norm.pow 2)
  apply ((hf.2.add hg.2).const_mul 2).mono' hm
  filter_upwards with x
  change ‖|v x| * ‖f x + g x‖ ^ 2‖ ≤ 2 * (|v x| * ‖f x‖ ^ 2 + |v x| * ‖g x‖ ^ 2)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  have hnorm := norm_add_le (f x) (g x)
  have hsq := mul_nonneg (abs_nonneg (v x)) (sq_nonneg (‖f x‖ - ‖g x‖))
  have hbound := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (abs_nonneg (v x))
  nlinarith

theorem formDom_smul {v : Cell → ℝ} {f : Cell → ℂ} (hf : FormDom v f) (c : ℂ) :
    FormDom v (c • f) := by
  refine ⟨memH1_smul hf.1 c, ?_⟩
  have hi := hf.2.const_mul (‖c‖^2)
  convert hi using 1
  funext x
  simp only [Pi.smul_apply, norm_smul, mul_pow]
  ring

/-- The canonical integrable form domain, as a complex linear space of raw
representatives. No assertion of L² completeness or form closure is built in. -/
def formSpace (v : Cell → ℝ) (hv : AEStronglyMeasurable v μcell) :
    Submodule ℂ (Cell → ℂ) where
  carrier := {f | FormDom v f}
  zero_mem' := ⟨memH1_zero, by simp⟩
  add_mem' := formDom_add hv
  smul_mem' := fun c _ hf => formDom_smul hf c

/-- The actual L² class of a raw form-domain element. -/
def formToL2 (v : Cell → ℝ) (hv : AEStronglyMeasurable v μcell) :
    formSpace v hv →ₗ[ℂ] Lp ℂ 2 μcell where
  toFun f := f.property.1.1.toLp f
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The canonical inner product restricted to the form domain. -/
def formInner (v : Cell → ℝ) (hv : AEStronglyMeasurable v μcell) :
    formSpace v hv →ₗ⋆[ℂ] formSpace v hv →ₗ[ℂ] ℂ :=
  ((innerₛₗ ℂ).comp (formToL2 v hv)).compl₂ (formToL2 v hv)

theorem formInner_apply (v : Cell → ℝ) (hv : AEStronglyMeasurable v μcell)
    (f g : formSpace v hv) : formInner v hv f g = inner2 f g := by
  change inner ℂ (f.property.1.1.toLp (f : Cell → ℂ)) (g.property.1.1.toLp (g : Cell → ℂ)) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.property.1.1.coeFn_toLp, g.property.1.1.coeFn_toLp] with x hx hy
  rw [hx,hy]
  simp [RCLike.inner_apply, mul_comm]

theorem form_add_right (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    (hv : AEStronglyMeasurable v μcell) {f g h : Cell → ℂ}
    (hf : FormDom v f) (hg : FormDom v g) (hh : FormDom v h) :
    form L v κ f (g+h) = form L v κ f g + form L v κ f h := by
  rw [form_conj L v κ (formDom_add hv hg hh).1 hf.1,
    form_add_left L v κ hg.1 hh.1 hf.1
      (potential_pair_integrable hv hg hf) (potential_pair_integrable hv hh hf), map_add,
    ← form_conj L v κ hg.1 hf.1, ← form_conj L v κ hh.1 hf.1]

theorem form_smul_right (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    {f g : Cell → ℂ} (hf : MemH1 f) (hg : MemH1 g) (c : ℂ) :
    form L v κ f (c • g) = c * form L v κ f g := by
  rw [form_conj L v κ (memH1_smul hg c) hf,
    form_smul_left L v κ hg hf c, map_mul, starRingEnd_self_apply,
    ← form_conj L v κ hg hf]

/-- The actual canonical fibre form as a Hermitian sesquilinear map on exactly
its integrable form domain. Integrability and Fourier summability justify its
algebra; no closed-form or spectral representation premise is hidden. -/
def formMap (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    (hv : AEStronglyMeasurable v μcell) :
    formSpace v hv →ₗ⋆[ℂ] formSpace v hv →ₗ[ℂ] ℂ where
  toFun f := {
    toFun := fun g => form L v κ f g
    map_add' := fun g h => form_add_right L v κ hv f.property g.property h.property
    map_smul' := fun c g => form_smul_right L v κ f.property.1 g.property.1 c }
  map_add' f g := by
    ext h
    exact form_add_left L v κ f.property.1 g.property.1 h.property.1
      (potential_pair_integrable hv f.property h.property)
      (potential_pair_integrable hv g.property h.property)
  map_smul' c f := by
    ext g
    exact form_smul_left L v κ f.property.1 g.property.1 c

@[simp] theorem formMap_apply (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    (hv : AEStronglyMeasurable v μcell) (f g : formSpace v hv) :
    formMap L v κ hv f g = form L v κ f g := rfl

theorem formMap_symm (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    (hv : AEStronglyMeasurable v μcell) : (formMap L v κ hv).IsSymm :=
  ⟨fun f g => (form_conj L v κ f.property.1 g.property.1).symm⟩

/-- A positive canonical form controls its eigenbasis spectral energy on every
form-domain test. Summability is derived, not an added energy hypothesis. -/
theorem canonical_positive_spectral_le {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ)
    (hnon : ∀ f, FormDom v f → 0 ≤ (form L v κ f f).re)
    {ψ : Cell → ℂ} (hψ : FormDom v ψ) :
    (Summable fun i => E.ε i * ‖inner2 (E.φ i) ψ‖ ^ 2) ∧
      (∑' i, E.ε i * ‖inner2 (E.φ i) ψ‖ ^ 2) ≤ (form L v κ ψ ψ).re := by
  let b : ℕ → formSpace v hv := fun i => ⟨E.φ i, (E.eigen i).1⟩
  have hε (i : ℕ) : 0 ≤ E.ε i := by
    have he := (E.eigen i).2 _ (E.eigen i).1
    rw [E.orthonormal i i, ite_eq_left rfl, mul_one] at he
    have hr := hnon _ (E.eigen i).1
    rw [he, Complex.ofReal_re] at hr
    exact hr
  have hh := positive_form_spectral_le (formMap L v κ hv) (formInner v hv)
    (formMap_symm L v κ hv) (fun f => hnon _ f.property) b E.ε hε
    (fun i j => by rw [formInner_apply]; exact E.orthonormal i j)
    (fun i f => by rw [formInner_apply]; exact (E.eigen i).2 _ f.property)
    (⟨ψ,hψ⟩ : formSpace v hv)
  simpa only [formInner_apply, b, formMap_apply] using hh

theorem formInner_symm (v : Cell → ℝ) (hv : AEStronglyMeasurable v μcell) :
    (formInner v hv).IsSymm := by
  constructor
  intro f g
  change conj (inner ℂ (formToL2 v hv f) (formToL2 v hv g)) = _
  exact inner_conj_symm _ _

/-- A lower-semibounded canonical form gives an actual summable shifted spectral
energy on every canonical form-domain vector. This is a conditional adapter;
the Kato lower bound itself is not assumed as an external input. -/
theorem canonical_semibounded_spectral_le {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ) (C : ℝ)
    (hbound : ∀ f, FormDom v f →
      -C * (inner2 f f).re ≤ (form L v κ f f).re)
    {ψ : Cell → ℂ} (hψ : FormDom v ψ) :
    (Summable fun i => (E.ε i + C) * ‖inner2 (E.φ i) ψ‖ ^ 2) ∧
      (∑' i, (E.ε i + C) * ‖inner2 (E.φ i) ψ‖ ^ 2) ≤
        (form L v κ ψ ψ).re + C * (inner2 ψ ψ).re := by
  let q := formMap L v κ hv + (C : ℂ) • formInner v hv
  let b : ℕ → formSpace v hv := fun i => ⟨E.φ i, (E.eigen i).1⟩
  have hsym : q.IsSymm := by
    constructor
    intro f g
    change conj (form L v κ f g + (C : ℂ) * formInner v hv f g) = _
    rw [map_add, map_mul, Complex.conj_ofReal,
      ← form_conj L v κ f.property.1 g.property.1, (formInner_symm v hv).eq f g]
    rfl
  have hnon (f : formSpace v hv) : 0 ≤ (q f f).re := by
    change 0 ≤ (form L v κ f f + (C : ℂ) * formInner v hv f f).re
    rw [formInner_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    linarith [hbound _ f.property]
  have heig (i : ℕ) (f : formSpace v hv) :
      q (b i) f = ((E.ε i + C : ℝ) : ℂ) * formInner v hv (b i) f := by
    change form L v κ (E.φ i) f + (C : ℂ) * formInner v hv (b i) f = _
    rw [(E.eigen i).2 _ f.property, formInner_apply]
    change (E.ε i : ℂ) * inner2 (E.φ i) f + (C : ℂ) * inner2 (E.φ i) f = _
    push_cast
    ring
  have hε (i : ℕ) : 0 ≤ E.ε i + C := by
    have he := heig i (b i)
    rw [formInner_apply, E.orthonormal i i, ite_eq_left rfl, mul_one] at he
    have hr := hnon (b i)
    rw [he, Complex.ofReal_re] at hr
    exact hr
  have hh := positive_form_spectral_le q (formInner v hv) hsym hnon b
    (fun i => E.ε i + C) hε
    (fun i j => by rw [formInner_apply]; exact E.orthonormal i j) heig
    (⟨ψ,hψ⟩ : formSpace v hv)
  simpa only [formInner_apply, b, q, formMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hh

end ThermalCrystals.Uniqueness
