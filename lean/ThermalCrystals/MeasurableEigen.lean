module

public import ThermalCrystals.FreeElectrons
public import ThermalCrystals.KatoLp
public import ThermalCrystals.Rellich
public import ThermalCrystals.H1Basics

/-! Measurability of the density of the Bloch fibres in the quasimomentum. The integrals of the
fibre densities over measurable sets determine a jointly measurable density, and the
eigenfunctions can be changed on null sets so that their series converges to it at every point. -/

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.MeasurableEigen

/-- The cell Haar measure has no point masses. -/
theorem cell_singleton (θ : Cell) : μcell {θ} = 0 := by
  let : NullSingletonClass (AddCircle.haarAddCircle : Measure UnitAddCircle) := by infer_instance
  change (Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) {θ} = 0
  exact measure_singleton θ

/-- H¹ membership is invariant under a.e. equality. -/
theorem memH1_congr_ae {f g : Cell → ℂ} (h : f =ᵐ[μcell] g) (hf : MemH1 f) : MemH1 g := by
  refine ⟨MemLp.ae_eq h hf.1, ?_⟩
  have he : (fun n : Fin 3 → ℤ => (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff g n‖ ^ 2) =
      (fun n : Fin 3 → ℤ => (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) := by
    funext n
    rw [coeff_congr_ae h n]
  rw [he]
  exact hf.2

/-- Form-domain membership is invariant under a.e. equality. -/
theorem formDom_congr_ae {v : Cell → ℝ} {f g : Cell → ℂ}
    (h : f =ᵐ[μcell] g) (hf : FormDom v f) : FormDom v g := by
  refine ⟨memH1_congr_ae h hf.1, hf.2.congr ?_⟩
  filter_upwards [h] with θ hθ
  rw [hθ]

/-- The inner product is invariant under a.e. changes in both arguments. -/
theorem inner2_congr_ae {f f' g g' : Cell → ℂ}
    (hf : f =ᵐ[μcell] f') (hg : g =ᵐ[μcell] g') : inner2 f g = inner2 f' g' := by
  apply integral_congr_ae
  filter_upwards [hf, hg] with θ hθ hθ'
  rw [hθ, hθ']

/-- Both pieces of the fibre form depend only on a.e. classes. -/
theorem form_congr_ae (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    {f f' g g' : Cell → ℂ} (hf : f =ᵐ[μcell] f') (hg : g =ᵐ[μcell] g') :
    form L v κ f g = form L v κ f' g' := by
  have hk : kinForm L κ f g = kinForm L κ f' g' := by
    unfold kinForm
    apply tsum_congr
    intro n
    rw [coeff_congr_ae hf n, coeff_congr_ae hg n]
  have hp : (∫ θ, (v θ : ℂ) * (starRingEnd ℂ (f θ) * g θ) ∂μcell) =
      (∫ θ, (v θ : ℂ) * (starRingEnd ℂ (f' θ) * g' θ) ∂μcell) := by
    apply integral_congr_ae
    filter_upwards [hf, hg] with θ hθ hθ'
    rw [hθ, hθ']
  exact congrArg₂ (· + ·) hk hp

/-- Weak eigenfunctions permit arbitrary a.e. equal representatives. -/
theorem isWeakEigen_congr_ae {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    {f g : Cell → ℂ} {ε : ℝ} (h : f =ᵐ[μcell] g) (hf : IsWeakEigen L v κ f ε) :
    IsWeakEigen L v κ g ε := by
  refine ⟨formDom_congr_ae h hf.1, ?_⟩
  intro ψ hψ
  rw [← form_congr_ae L v κ h (Filter.EventuallyEq.rfl : ψ =ᵐ[μcell] ψ),
    ← inner2_congr_ae h (Filter.EventuallyEq.rfl : ψ =ᵐ[μcell] ψ)]
  exact hf.2 ψ hψ

/-- A nonnegative integrable series with summable integral masses is summable
almost everywhere, integrable, and may be integrated termwise. -/
theorem nonnegative_series {F : ℕ → Cell → ℝ}
    (hi : ∀ i, Integrable (F i) μcell) (hn : ∀ i θ, 0 ≤ F i θ)
    (hs : Summable (fun i => ∫ θ, F i θ ∂μcell)) :
    (∀ᵐ θ ∂μcell, Summable (fun i => F i θ)) ∧
      Integrable (fun θ => ∑' i, F i θ) μcell ∧
      HasSum (fun i => ∫ θ, F i θ ∂μcell) (∫ θ, ∑' i, F i θ ∂μcell) := by
  let H : Cell → ℝ≥0∞ := fun θ => ∑' i, ENNReal.ofReal (F i θ)
  have hm : AEMeasurable H μcell :=
    AEMeasurable.tsum (fun i => (hi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hInt : (∫⁻ θ, H θ ∂μcell) ≠ ∞ := by
    have he : (∫⁻ θ, H θ ∂μcell) = ∑' i, ENNReal.ofReal (∫ θ, F i θ ∂μcell) := by
      rw [show H = (fun θ => ∑' i, ENNReal.ofReal (F i θ)) from rfl,
        lintegral_tsum (fun i => (hi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
      exact tsum_congr (fun i => (ofReal_integral_eq_lintegral_ofReal (hi i)
        (Eventually.of_forall (hn i))).symm)
    rw [he]
    exact hs.tsum_ofReal_ne_top
  have ha : ∀ᵐ θ ∂μcell, Summable (fun i => F i θ) := by
    filter_upwards [ae_lt_top' hm hInt] with θ hθ
    have hh := ENNReal.summable_toReal hθ.ne
    convert hh using 1
    funext i
    exact (ENNReal.toReal_ofReal (hn i θ)).symm
  have he : (fun θ => (H θ).toReal) =ᵐ[μcell] (fun θ => ∑' i, F i θ) := by
    filter_upwards [ha] with θ hθ
    change (∑' i, ENNReal.ofReal (F i θ)).toReal = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hn i θ) hθ,
      ENNReal.toReal_ofReal (tsum_nonneg (fun i => hn i θ))]
  have hsumInt := (integrable_toReal_of_lintegral_ne_top hm hInt).congr he
  have hnorm : Summable (fun i => ∫ θ, ‖F i θ‖ ∂μcell) := by
    have hh : (fun i => ∫ θ, ‖F i θ‖ ∂μcell) = (fun i => ∫ θ, F i θ ∂μcell) := by
      funext i
      exact integral_congr_ae (Eventually.of_forall (fun θ => Real.norm_of_nonneg (hn i θ)))
    rwa [hh]
  exact ⟨ha, hsumInt, hasSum_integral_of_summable_integral_norm hi hnorm⟩

/-- Each orbital of the fixed Eigenbasis interface has unit square integral. -/
theorem integral_orbital_norm_sq {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (i : ℕ) : (∫ θ, ‖E.φ i θ‖ ^ 2 ∂μcell) = 1 := by
  have he : inner2 (E.φ i) (E.φ i) = ((∫ θ, ‖E.φ i θ‖ ^ 2 ∂μcell : ℝ) : ℂ) := by
    unfold inner2
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro θ
    change (starRingEnd ℂ) (E.φ i θ) * E.φ i θ = ((‖E.φ i θ‖ ^ 2 : ℝ) : ℂ)
    rw [RCLike.conj_mul, Complex.ofReal_pow]
    rfl
  have hh : ((∫ θ, ‖E.φ i θ‖ ^ 2 ∂μcell : ℝ) : ℂ) = 1 := he.symm.trans (by
    simpa using E.orthonormal i i)
  exact_mod_cast hh

/-- If the occupations are summable, the series for the fibre density converges almost everywhere
to an integrable function, whose integral is the sum of the occupations. -/
theorem fibreDensity_integrable_of_summable {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (hs : Summable (fun i => fd β μ (E.ε i))) :
    (∀ᵐ θ ∂μcell, Summable (fun i => fd β μ (E.ε i) * ‖E.φ i θ‖ ^ 2)) ∧
      Integrable (fibreDensity β μ E) μcell ∧
      (∫ θ, fibreDensity β μ E θ ∂μcell) = ∑' i, fd β μ (E.ε i) := by
  have hi : ∀ i, Integrable (fun θ => fd β μ (E.ε i) * ‖E.φ i θ‖ ^ 2) μcell := by
    intro i
    exact ((memLp_two_iff_integrable_sq_norm (E.memL2 i).aestronglyMeasurable).mp
      (E.memL2 i)).const_mul _
  have he : (fun i => ∫ θ, fd β μ (E.ε i) * ‖E.φ i θ‖ ^ 2 ∂μcell) =
      (fun i => fd β μ (E.ε i)) := by
    funext i
    rw [integral_const_mul, integral_orbital_norm_sq, mul_one]
  have h := nonnegative_series hi (fun i θ => mul_nonneg (fd_pos β μ _).le (sq_nonneg _))
    (he.symm ▸ hs)
  refine ⟨h.1, h.2.1, ?_⟩
  exact h.2.2.tsum_eq.symm.trans (congrArg tsum he)

/-- The eigenbasis with each eigenfunction replaced by a function that agrees with it almost
everywhere. -/
def withOrbitals {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (ψ : ℕ → Cell → ℂ) (hψ : ∀ i, ψ i =ᵐ[μcell] E.φ i) :
    Eigenbasis L v κ where
  φ := ψ
  ε := E.ε
  memL2 i := MemLp.ae_eq (hψ i).symm (E.memL2 i)
  orthonormal i j := (inner2_congr_ae (hψ i) (hψ j)).trans (E.orthonormal i j)
  complete f hf hperp := E.complete f hf (fun i => by
    rw [← inner2_congr_ae (hψ i) (Filter.EventuallyEq.rfl : f =ᵐ[μcell] f)]
    exact hperp i)
  eigen i := isWeakEigen_congr_ae (hψ i).symm (E.eigen i)

/-- A jointly measurable density of a finite kernel with respect to the measure on the cell. -/
def kernelDensity {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α Cell) (a : α) (θ : Cell) : ℝ :=
  (K.rnDeriv (ProbabilityTheory.Kernel.const α μcell) a θ).toReal

/-- This density is jointly measurable. -/
theorem kernelDensity_measurable {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α Cell) :
    Measurable (fun p : α × Cell => kernelDensity K p.1 p.2) :=
  (K.measurable_rnDeriv (ProbabilityTheory.Kernel.const α μcell)).ennreal_toReal

/-- This density is nonnegative at every point. -/
theorem kernelDensity_nonneg {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α Cell) (a : α) (θ : Cell) : 0 ≤ kernelDensity K a θ :=
  ENNReal.toReal_nonneg

/-- If the measure at `a` has the nonnegative integrable density `f`, then the density of the
kernel at `a` agrees with `f` almost everywhere. -/
theorem kernelDensity_ae {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α Cell) [ProbabilityTheory.IsFiniteKernel K]
    (a : α) {f : Cell → ℝ} (hf : Integrable f μcell) (hn : ∀ θ, 0 ≤ f θ)
    (hK : K a = μcell.withDensity (fun θ => ENNReal.ofReal (f θ))) :
    kernelDensity K a =ᵐ[μcell] f := by
  have hk := ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure
    (κ := K) (η := ProbabilityTheory.Kernel.const α μcell) (a := a)
  change (fun θ => K.rnDeriv (ProbabilityTheory.Kernel.const α μcell) a θ) =ᵐ[μcell]
    (K a).rnDeriv μcell at hk
  rw [hK] at hk
  have hr := Measure.rnDeriv_withDensity₀ μcell hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  filter_upwards [hk.trans hr] with θ hθ
  change (K.rnDeriv (ProbabilityTheory.Kernel.const α μcell) a θ).toReal = f θ
  rw [hθ, ENNReal.toReal_ofReal (hn θ)]

/-- For a finite measure on the parameters the density of a finite kernel is integrable in both
variables. -/
theorem kernelDensity_integrable {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (K : ProbabilityTheory.Kernel α Cell)
    [ProbabilityTheory.IsFiniteKernel K] :
    Integrable (fun p : α × Cell => kernelDensity K p.1 p.2) (ν.prod μcell) := by
  refine ⟨(kernelDensity_measurable K).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    (fun p : α × Cell => kernelDensity_nonneg K p.1 p.2))).mpr
  let η := ProbabilityTheory.Kernel.const α μcell
  have hm := K.measurable_rnDeriv η
  calc
    (∫⁻ p : α × Cell, ENNReal.ofReal (kernelDensity K p.1 p.2) ∂ν.prod μcell) ≤
        ∫⁻ p : α × Cell, K.rnDeriv η p.1 p.2 ∂ν.prod μcell := by
      apply lintegral_mono
      intro p
      exact ENNReal.ofReal_toReal_le
    _ = ∫⁻ a, ∫⁻ θ, K.rnDeriv η a θ ∂μcell ∂ν := lintegral_prod _ hm.aemeasurable
    _ ≤ ∫⁻ _a, K.bound ∂ν := by
      apply lintegral_mono
      intro a
      have hb : (∫⁻ θ, K.rnDeriv η a θ ∂μcell) ≤ K a Set.univ := by
        simpa only [setLIntegral_univ, η, ProbabilityTheory.Kernel.const_apply] using
          (ProbabilityTheory.Kernel.setLIntegral_rnDeriv_le
            (κ := K) (η := η) (a := a) MeasurableSet.univ)
      exact hb.trans (K.measure_le_bound a Set.univ)
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top K.bound_lt_top (measure_lt_top ν Set.univ)

/-- The kernel of a family of nonnegative integrable functions whose integrals over every
measurable set are measurable in the parameter. -/
def kernelOfSetIntegrals {α : Type*} [MeasurableSpace α] (F : α → Cell → ℝ)
    (hi : ∀ a, Integrable (F a) μcell) (hn : ∀ a θ, 0 ≤ F a θ)
    (hm : ∀ s : Set Cell, MeasurableSet s →
      Measurable (fun a => ∫ θ in s, F a θ ∂μcell)) : ProbabilityTheory.Kernel α Cell where
  toFun a := μcell.withDensity (fun θ => ENNReal.ofReal (F a θ))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have he : (fun a => (μcell.withDensity (fun θ => ENNReal.ofReal (F a θ))) s) =
        (fun a => ENNReal.ofReal (∫ θ in s, F a θ ∂μcell)) := by
      funext a
      rw [withDensity_apply _ hs]
      exact (ofReal_integral_eq_lintegral_ofReal (hi a).integrableOn
        (Eventually.of_forall (hn a))).symm
    rw [he]
    exact (hm s hs).ennreal_ofReal

/-- If the integrals over the cell are uniformly bounded, this kernel is finite. -/
theorem kernelOfSetIntegrals_finite {α : Type*} [MeasurableSpace α] (F : α → Cell → ℝ)
    (hi : ∀ a, Integrable (F a) μcell) (hn : ∀ a θ, 0 ≤ F a θ)
    (hm : ∀ s : Set Cell, MeasurableSet s → Measurable (fun a => ∫ θ in s, F a θ ∂μcell))
    {C : ℝ} (hb : ∀ a, (∫ θ, F a θ ∂μcell) ≤ C) :
    ProbabilityTheory.IsFiniteKernel (kernelOfSetIntegrals F hi hn hm) := by
  refine ⟨⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, ?_⟩⟩
  intro a
  change (μcell.withDensity (fun θ => ENNReal.ofReal (F a θ))) Set.univ ≤ _
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi a) (Eventually.of_forall (hn a))]
  exact ENNReal.ofReal_le_ofReal (hb a)

/-- The density of a fibre is nonnegative, also at points where its series diverges. -/
theorem fibreDensity_nonneg {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (θ : Cell) : 0 ≤ fibreDensity β μ E θ :=
  tsum_nonneg (fun _ => mul_nonneg (fd_pos β μ _).le (sq_nonneg _))

/-- Eigenfunctions, changed on a null set, whose density series has the value `f(θ)` at every
point `θ`, for a given nonnegative `f` that agrees with the density almost everywhere. -/
def representativeForDensity {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (hs : Summable (fun i => fd β μ (E.ε i)))
    (f : Cell → ℝ) (_hn : ∀ θ, 0 ≤ f θ) (hf : fibreDensity β μ E =ᵐ[μcell] f) :
    Eigenbasis L v κ := by
  classical
  exact withOrbitals E
    (fun i θ => if Summable (fun j => fd β μ (E.ε j) * ‖E.φ j θ‖ ^ 2) ∧
        fibreDensity β μ E θ = f θ then E.φ i θ
      else if i = 0 then (Real.sqrt (f θ / fd β μ (E.ε 0)) : ℂ) else 0)
    (fun i => by
      filter_upwards [(fibreDensity_integrable_of_summable E β μ hs).1, hf] with θ hθ hθ'
      exact ite_eq_left ⟨hθ, hθ'⟩)

/-- The new eigenfunctions agree with the old ones almost everywhere. -/
theorem representativeForDensity_ae {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (hs : Summable (fun i => fd β μ (E.ε i)))
    (f : Cell → ℝ) (hn : ∀ θ, 0 ≤ f θ) (hf : fibreDensity β μ E =ᵐ[μcell] f) (i : ℕ) :
    (representativeForDensity E β μ hs f hn hf).φ i =ᵐ[μcell] E.φ i := by
  filter_upwards [(fibreDensity_integrable_of_summable E β μ hs).1, hf] with θ hθ hθ'
  simp only [representativeForDensity, withOrbitals, ite_eq_left (And.intro hθ hθ')]

/-- The density series of the new eigenfunctions converges to `f(θ)` at every point. -/
theorem representativeForDensity_hasSum {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (hs : Summable (fun i => fd β μ (E.ε i)))
    (f : Cell → ℝ) (hn : ∀ θ, 0 ≤ f θ) (hf : fibreDensity β μ E =ᵐ[μcell] f) (θ : Cell) :
    HasSum (fun i => fd β μ ((representativeForDensity E β μ hs f hn hf).ε i) *
      ‖(representativeForDensity E β μ hs f hn hf).φ i θ‖ ^ 2) (f θ) := by
  classical
  change HasSum (fun i => fd β μ (E.ε i) *
    ‖if Summable (fun j => fd β μ (E.ε j) * ‖E.φ j θ‖ ^ 2) ∧ fibreDensity β μ E θ = f θ
      then E.φ i θ else if i = 0 then (Real.sqrt (f θ / fd β μ (E.ε 0)) : ℂ) else 0‖ ^ 2) (f θ)
  by_cases hgood : Summable (fun j => fd β μ (E.ε j) * ‖E.φ j θ‖ ^ 2) ∧
      fibreDensity β μ E θ = f θ
  · simp only [ite_eq_left hgood]
    have hh := hgood.1.hasSum
    change HasSum (fun i => fd β μ (E.ε i) * ‖E.φ i θ‖ ^ 2) (fibreDensity β μ E θ) at hh
    rwa [hgood.2] at hh
  · simp only [ite_eq_right hgood]
    have he : (fun i : ℕ => fd β μ (E.ε i) *
        ‖if i = 0 then (Real.sqrt (f θ / fd β μ (E.ε 0)) : ℂ) else 0‖ ^ 2) =
        (fun i => if i = 0 then f θ else 0) := by
      funext i
      by_cases hi : i = 0
      · subst i
        simp only [ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [Real.sq_sqrt (div_nonneg (hn θ) (fd_pos β μ _).le)]
        field_simp [(fd_pos β μ (E.ε 0)).ne']
      · simp only [ite_eq_right hi, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    rw [he]
    exact hasSum_ite_eq 0 (f θ)

/-- If the fibre densities are the densities of a finite kernel, the eigenfunctions can be changed
on null sets so that the density series converges at every point to a jointly measurable and
integrable function. -/
theorem exists_joint_family_of_kernel {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {L : Lattice} {v : Cell → ℝ}
    (k : α → Fin 3 → ℝ) (E : ∀ a, Eigenbasis L v (k a)) (β μ : ℝ)
    (hs : ∀ a, Summable (fun i => fd β μ ((E a).ε i)))
    (K : ProbabilityTheory.Kernel α Cell) [ProbabilityTheory.IsFiniteKernel K]
    (hK : ∀ a, K a = μcell.withDensity (fun θ => ENNReal.ofReal (fibreDensity β μ (E a) θ))) :
    ∃ F : ∀ a, Eigenbasis L v (k a),
      (∀ a i, (F a).ε i = (E a).ε i ∧ (F a).φ i =ᵐ[μcell] (E a).φ i) ∧
      (∀ a θ, HasSum (fun i => fd β μ ((F a).ε i) * ‖(F a).φ i θ‖ ^ 2)
        (kernelDensity K a θ)) ∧
      Measurable (fun p : α × Cell => fibreDensity β μ (F p.1) p.2) ∧
      Integrable (fun p : α × Cell => fibreDensity β μ (F p.1) p.2) (ν.prod μcell) := by
  have ha : ∀ a, fibreDensity β μ (E a) =ᵐ[μcell] kernelDensity K a := by
    intro a
    exact (kernelDensity_ae K a (fibreDensity_integrable_of_summable (E a) β μ (hs a)).2.1
      (fibreDensity_nonneg (E a) β μ) (hK a)).symm
  let F : ∀ a, Eigenbasis L v (k a) := fun a => representativeForDensity (E a) β μ (hs a)
    (kernelDensity K a) (kernelDensity_nonneg K a) (ha a)
  have hsum : ∀ a θ, HasSum (fun i => fd β μ ((F a).ε i) * ‖(F a).φ i θ‖ ^ 2)
      (kernelDensity K a θ) := fun a θ => representativeForDensity_hasSum (E a) β μ (hs a)
        (kernelDensity K a) (kernelDensity_nonneg K a) (ha a) θ
  have he : (fun p : α × Cell => fibreDensity β μ (F p.1) p.2) =
      (fun p => kernelDensity K p.1 p.2) := by
    funext p
    exact (hsum p.1 p.2).tsum_eq
  refine ⟨F, ?_, hsum, ?_, ?_⟩
  · intro a i
    exact ⟨rfl, representativeForDensity_ae (E a) β μ (hs a)
      (kernelDensity K a) (kernelDensity_nonneg K a) (ha a) i⟩
  · rw [he]
    exact kernelDensity_measurable K
  · rw [he]
    exact kernelDensity_integrable ν K

/-- The same conclusion if the integrals of the fibre densities over measurable sets are
measurable in the parameter and the sums of the occupations are bounded. -/
theorem exists_joint_family_of_setObservables {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {L : Lattice} {v : Cell → ℝ}
    (k : α → Fin 3 → ℝ) (E : ∀ a, Eigenbasis L v (k a)) (β μ : ℝ)
    (hs : ∀ a, Summable (fun i => fd β μ ((E a).ε i)))
    (hm : ∀ s : Set Cell, MeasurableSet s →
      Measurable (fun a => ∫ θ in s, fibreDensity β μ (E a) θ ∂μcell))
    {C : ℝ} (hb : ∀ a, (∑' i, fd β μ ((E a).ε i)) ≤ C) :
    ∃ F : ∀ a, Eigenbasis L v (k a),
      (∀ a i, (F a).ε i = (E a).ε i ∧ (F a).φ i =ᵐ[μcell] (E a).φ i) ∧
      (∀ a θ, Summable (fun i => fd β μ ((F a).ε i) * ‖(F a).φ i θ‖ ^ 2)) ∧
      Measurable (fun p : α × Cell => fibreDensity β μ (F p.1) p.2) ∧
      Integrable (fun p : α × Cell => fibreDensity β μ (F p.1) p.2) (ν.prod μcell) := by
  have hi : ∀ a, Integrable (fibreDensity β μ (E a)) μcell :=
    fun a => (fibreDensity_integrable_of_summable (E a) β μ (hs a)).2.1
  have hn : ∀ a θ, 0 ≤ fibreDensity β μ (E a) θ := fun a => fibreDensity_nonneg (E a) β μ
  have hmass : ∀ a, (∫ θ, fibreDensity β μ (E a) θ ∂μcell) ≤ C := by
    intro a
    rw [(fibreDensity_integrable_of_summable (E a) β μ (hs a)).2.2]
    exact hb a
  let K := kernelOfSetIntegrals (fun a => fibreDensity β μ (E a)) hi hn hm
  let := kernelOfSetIntegrals_finite (fun a => fibreDensity β μ (E a)) hi hn hm hmass
  obtain ⟨F, hF, hsum, hmeas, hint⟩ := exists_joint_family_of_kernel ν k E β μ hs K (fun _ => rfl)
  exact ⟨F, hF, fun a θ => (hsum a θ).summable, hmeas, hint⟩

/-- The canonical L² inner product agrees with inner2 on arbitrary L² representatives. -/
theorem inner_toLp_eq_inner2 {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = inner2 f g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with θ hθ hθ'
  simp [hθ, hθ', RCLike.inner_apply, mul_comm]

/-- The inner product is conjugate symmetric. -/
theorem inner2_conj (f g : Cell → ℂ) : inner2 g f = conj (inner2 f g) := by
  unfold inner2
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun θ => by simp [mul_comm])

/-- The same conclusion for the Bloch fibres of a crystal, with the quasimomentum in the Brillouin
zone as parameter. -/
theorem exists_bloch_family_of_setObservables {L : Lattice} {v : Cell → ℝ}
    (E : ∀ κ : Fin 3 → ℝ, Eigenbasis L v κ) (β μ : ℝ)
    (hs : ∀ κ ∈ BZ, Summable (fun i => fd β μ ((E κ).ε i)))
    (hm : ∀ s : Set Cell, MeasurableSet s →
      Measurable (fun κ : BZ => ∫ θ in s, fibreDensity β μ (E κ) θ ∂μcell))
    {C : ℝ} (hb : ∀ κ ∈ BZ, (∑' i, fd β μ ((E κ).ε i)) ≤ C) :
    ∃ F : ∀ κ : Fin 3 → ℝ, Eigenbasis L v κ,
      (∀ κ ∈ BZ, ∀ i, (F κ).ε i = (E κ).ε i ∧ (F κ).φ i =ᵐ[μcell] (E κ).φ i) ∧
      (∀ κ ∈ BZ, ∀ θ, Summable (fun i => fd β μ ((F κ).ε i) * ‖(F κ).φ i θ‖ ^ 2)) ∧
      Measurable (fun p : BZ × Cell => fibreDensity β μ (F p.1) p.2) ∧
      Integrable (fun p : (Fin 3 → ℝ) × Cell => fibreDensity β μ (F p.1) p.2)
        ((volume.restrict BZ).prod μcell) := by
  classical
  let ν : Measure BZ := volume.comap ((↑) : BZ → (Fin 3 → ℝ))
  let : IsFiniteMeasure ν := ⟨by
    change volume.comap ((↑) : BZ → (Fin 3 → ℝ)) Set.univ < ⊤
    rw [comap_subtype_coe_apply measurableSet_BZ]
    simp only [Set.image_univ, Subtype.range_coe, volume_BZ]
    exact ENNReal.one_lt_top⟩
  obtain ⟨G, hG, hsum, hj, hi⟩ := exists_joint_family_of_setObservables ν
    ((↑) : BZ → (Fin 3 → ℝ)) (fun κ => E κ) β μ
    (fun κ => hs κ κ.2) hm (fun κ => hb κ κ.2)
  let F : ∀ κ : Fin 3 → ℝ, Eigenbasis L v κ := fun κ =>
    if hκ : κ ∈ BZ then G ⟨κ, hκ⟩ else E κ
  have hFG (κ : BZ) : F κ = G κ := by simp only [F, dite_eq_left κ.2]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro κ hκ i
    simpa only [F, dite_eq_left hκ] using hG ⟨κ, hκ⟩ i
  · intro κ hκ θ
    simpa only [F, dite_eq_left hκ] using hsum ⟨κ, hκ⟩ θ
  · simpa only [hFG] using hj
  · let g : BZ × Cell → (Fin 3 → ℝ) × Cell := Prod.map Subtype.val id
    have he : MeasurableEmbedding g :=
      (MeasurableEmbedding.subtype_coe measurableSet_BZ).prodMap MeasurableEmbedding.id
    have hmap : Measure.map g (ν.prod μcell) = (volume.restrict BZ).prod μcell := by
      rw [show g = Prod.map ((↑) : BZ → (Fin 3 → ℝ)) (id : Cell → Cell) from rfl,
        ← Measure.map_prod_map ν μcell measurable_subtype_coe measurable_id]
      rw [Measure.map_id]
      exact congrArg (fun m : Measure (Fin 3 → ℝ) => m.prod μcell)
        (map_comap_subtype_coe measurableSet_BZ volume)
    rw [← hmap, he.integrable_map_iff]
    have hh : ((fun p : (Fin 3 → ℝ) × Cell => fibreDensity β μ (F p.1) p.2) ∘ g) =
        (fun p : BZ × Cell => fibreDensity β μ (G p.1) p.2) := by
      funext p
      change fibreDensity β μ (F (p.1 : Fin 3 → ℝ)) p.2 = _
      rw [hFG p.1]
    rw [hh]
    exact hi

end ThermalCrystals.MeasurableEigen
