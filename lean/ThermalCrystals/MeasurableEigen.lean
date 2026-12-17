import ThermalCrystals.ProbeFree
import ThermalCrystals.KatoLp
import ThermalCrystals.Rellich
import ThermalCrystals.H1Basics

/-!
# Measurable Bloch densities and representative fidelity

The fixed Eigenbasis fields are invariant under
changes on cell-null sets; its pointwise fibreDensity is not. The a.e. facts
below distinguish this issue from spectral basis independence.
-/

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.MeasurableEigen

/-- The cell Haar measure has no point masses. -/
theorem cell_singleton (θ : Cell) : μcell {θ} = 0 := by
  letI : NullSingletonClass (AddCircle.haarAddCircle : Measure UnitAddCircle) := by infer_instance
  change (Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) {θ} = 0
  exact measure_singleton θ

/-- Replacing one value does not change the a.e. class. -/
theorem replace_ae (f : Cell → ℂ) (θ₀ : Cell) (c : ℂ) :
    (fun θ => if θ = θ₀ then c else f θ) =ᵐ[μcell] f := by
  have h : ∀ᵐ θ ∂μcell, θ ≠ θ₀ := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_eq_eq_singleton] using cell_singleton θ₀
  filter_upwards [h] with θ hθ
  exact if_neg hθ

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

/-- Replace every orbital's value at one cell point, retaining its eigenvalue. -/
def changeAt {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (θ₀ : Cell) (b : ℕ → ℂ) : Eigenbasis L v κ where
  φ i θ := if θ = θ₀ then b i else E.φ i θ
  ε := E.ε
  memL2 i := MemLp.ae_eq (replace_ae (E.φ i) θ₀ (b i)).symm (E.memL2 i)
  orthonormal i j := by
    rw [inner2_congr_ae (replace_ae (E.φ i) θ₀ (b i)) (replace_ae (E.φ j) θ₀ (b j))]
    exact E.orthonormal i j
  complete f hf hperp := by
    apply E.complete f hf
    intro i
    rw [← inner2_congr_ae (replace_ae (E.φ i) θ₀ (b i))
      (Filter.EventuallyEq.rfl : f =ᵐ[μcell] f)]
    exact hperp i
  eigen i := isWeakEigen_congr_ae (replace_ae (E.φ i) θ₀ (b i)).symm (E.eigen i)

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

/-- Summable occupations give an honest L¹ fibre density and a.e. convergence
of its defining nonnegative series. -/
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

/-- Replace every orbital by a chosen a.e. equal function. All canonical
Eigenbasis fields are transported, without changing eigenvalues. -/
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

/-- Reset all orbitals to zero on the common null exceptional set where their
weighted density series does not converge. -/
def summableRepresentative {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (hs : Summable (fun i => fd β μ (E.ε i))) :
    Eigenbasis L v κ := by
  classical
  exact withOrbitals E
    (fun i θ => if Summable (fun j => fd β μ (E.ε j) * ‖E.φ j θ‖ ^ 2) then E.φ i θ else 0)
    (fun i => by
      filter_upwards [(fibreDensity_integrable_of_summable E β μ hs).1] with θ hθ
      exact if_pos hθ)

/-- The fixed all-point summability field can be satisfied by representative
repair; no change to Eigenbasis or BlochFDRep is required. -/
theorem summableRepresentative_summable {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (hs : Summable (fun i => fd β μ (E.ε i))) (θ : Cell) :
    Summable (fun i => fd β μ ((summableRepresentative E β μ hs).ε i) *
      ‖(summableRepresentative E β μ hs).φ i θ‖ ^ 2) := by
  by_cases hθ : Summable (fun i => fd β μ (E.ε i) * ‖E.φ i θ‖ ^ 2)
  · simpa only [summableRepresentative, withOrbitals, if_pos hθ] using hθ
  · simp only [summableRepresentative, withOrbitals, if_neg hθ, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero]
    exact summable_zero

/-- A jointly measurable real density representative obtained from the
Radon–Nikodym derivative of a finite kernel against cell Haar measure. -/
def kernelDensity {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α Cell) (a : α) (θ : Cell) : ℝ :=
  (K.rnDeriv (ProbabilityTheory.Kernel.const α μcell) a θ).toReal

/-- Joint measurability is supplied by the kernel Radon–Nikodym theorem,
not by selecting representatives independently in each fibre. -/
theorem kernelDensity_measurable {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α Cell) :
    Measurable (fun p : α × Cell => kernelDensity K p.1 p.2) :=
  (K.measurable_rnDeriv (ProbabilityTheory.Kernel.const α μcell)).ennreal_toReal

/-- The chosen representative is nonnegative at every point. -/
theorem kernelDensity_nonneg {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α Cell) (a : α) (θ : Cell) : 0 ≤ kernelDensity K a θ :=
  ENNReal.toReal_nonneg

/-- On each fibre, the kernel derivative agrees a.e. with every nonnegative
integrable density representing that same measure. -/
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

/-- Finite kernels over a finite parameter measure give an integrable joint
real density, including any harmless singular component of the original kernel. -/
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

/-- An integrable nonnegative family with measurable set-mass observables
induces a measure kernel; pointwise representatives need not be jointly measurable. -/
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

/-- A uniform bound on total masses makes the set-integral construction finite. -/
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

/-- The raw nonnegative density series is always nonnegative, whether or not
its all-point summability has already been established. -/
theorem fibreDensity_nonneg {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (θ : Cell) : 0 ≤ fibreDensity β μ E θ :=
  tsum_nonneg (fun i => mul_nonneg (fd_pos β μ _).le (sq_nonneg _))

/-- Match an arbitrary nonnegative representative of the a.e. density class.
On the common exceptional set only the first orbital is used, with its value
chosen to give the prescribed finite density. All eigenbasis fields survive. -/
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
      exact if_pos ⟨hθ, hθ'⟩)

/-- Matching the density changes no a.e. orbital class. -/
theorem representativeForDensity_ae {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (hs : Summable (fun i => fd β μ (E.ε i)))
    (f : Cell → ℝ) (hn : ∀ θ, 0 ≤ f θ) (hf : fibreDensity β μ E =ᵐ[μcell] f) (i : ℕ) :
    (representativeForDensity E β μ hs f hn hf).φ i =ᵐ[μcell] E.φ i := by
  filter_upwards [(fibreDensity_integrable_of_summable E β μ hs).1, hf] with θ hθ hθ'
  simp only [representativeForDensity, withOrbitals, if_pos (And.intro hθ hθ')]

/-- The repaired series has HasSum equal to the desired density at every point,
including on the original exceptional null set. -/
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
  · simp only [if_pos hgood]
    have hh := hgood.1.hasSum
    change HasSum (fun i => fd β μ (E.ε i) * ‖E.φ i θ‖ ^ 2) (fibreDensity β μ E θ) at hh
    rwa [hgood.2] at hh
  · simp only [if_neg hgood]
    have he : (fun i : ℕ => fd β μ (E.ε i) *
        ‖if i = 0 then (Real.sqrt (f θ / fd β μ (E.ε 0)) : ℂ) else 0‖ ^ 2) =
        (fun i => if i = 0 then f θ else 0) := by
      funext i
      by_cases hi : i = 0
      · subst i
        simp only [ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [Real.sq_sqrt (div_nonneg (hn θ) (fd_pos β μ _).le)]
        field_simp [(fd_pos β μ (E.ε 0)).ne']
      · simp only [if_neg hi, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    rw [he]
    exact hasSum_ite_eq 0 (f θ)

/-- A finite density kernel provides a jointly measurable, integrable density
choice with all-point orbital summability. No measurable eigenvector selection
is assumed: only the fibre representatives are changed on cell-null sets. -/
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

/-- Measurable set-mass observables and a uniform occupation-trace bound suffice
for the joint density and all-point summability fields. The hypotheses concern
single-fibre observables, not joint pointwise density measurability. -/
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
  letI := kernelOfSetIntegrals_finite (fun a => fibreDensity β μ (E a)) hi hn hm hmass
  obtain ⟨F, hF, hsum, hmeas, hint⟩ := exists_joint_family_of_kernel ν k E β μ hs K (fun _ => rfl)
  exact ⟨F, hF, fun a θ => (hsum a θ).summable, hmeas, hint⟩

/-- The canonical L² inner product agrees with inner2 on arbitrary L² representatives. -/
theorem inner_toLp_eq_inner2 {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = inner2 f g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with θ hθ hθ'
  simp [hθ, hθ', RCLike.inner_apply, mul_comm]

/-- Canonical weak eigenbases give actual Hilbert bases of the L² space. -/
theorem exists_hilbertBasis {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) :
    ∃ b : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell), ∀ i, b i = (E.memL2 i).toLp (E.φ i) := by
  let V : ℕ → Lp ℂ 2 μcell := fun i => (E.memL2 i).toLp (E.φ i)
  have hO : Orthonormal ℂ V := by
    apply orthonormal_iff_ite.mpr
    intro i j
    exact (inner_toLp_eq_inner2 (E.memL2 i) (E.memL2 j)).trans (E.orthonormal i j)
  have hbot : (Submodule.span ℂ (Set.range V))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro u hu
    rw [Submodule.mem_bot]
    apply Lp.ext
    have hzero : (u : Cell → ℂ) =ᵐ[μcell] 0 := by
      apply E.complete (u : Cell → ℂ) (Lp.memLp u)
      intro i
      have hh : ⟪V i, u⟫_ℂ = 0 :=
        ((Submodule.span ℂ (Set.range V)).mem_orthogonal u).mp hu (V i)
          (Submodule.subset_span (Set.mem_range_self i))
      have hi := inner_toLp_eq_inner2 (E.memL2 i) (Lp.memLp u)
      rw [Lp.toLp_coeFn u (Lp.memLp u)] at hi
      exact hi.symm.trans hh
    exact hzero.trans (Lp.coeFn_zero ℂ 2 μcell).symm
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hO hbot, ?_⟩
  intro i
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hO hbot) i

/-- The cell inner product is conjugate symmetric for all representatives. -/
theorem inner2_conj (f g : Cell → ℂ) : inner2 g f = conj (inner2 f g) := by
  unfold inner2
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun θ => by simp [mul_comm, mul_left_comm, mul_assoc])

/-- The full scalar fibre form is conjugate symmetric on its fixed domain. -/
theorem form_conj (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    {f g : Cell → ℂ} (hf : FormDom v f) (hg : FormDom v g) :
    form L v κ g f = conj (form L v κ f g) := by
  have hk := ThermalCrystals.kinForm_conj L κ hf.1 hg.1
  have hp : (∫ θ, (v θ : ℂ) * (starRingEnd ℂ (g θ) * f θ) ∂μcell) =
      conj (∫ θ, (v θ : ℂ) * (starRingEnd ℂ (f θ) * g θ) ∂μcell) := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact Eventually.of_forall (fun θ => by simp [mul_comm, mul_left_comm, mul_assoc])
  change kinForm L κ g f + _ = _
  rw [form, map_add]
  exact congrArg₂ (· + ·) hk hp

/-- Weak eigenfunctions with different eigenvalues are L² orthogonal, including
when they come from different complete eigenbases of the same form. -/
theorem cross_inner_eq_zero {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E F : Eigenbasis L v κ) (i j : ℕ) (hne : E.ε i ≠ F.ε j) :
    inner2 (E.φ i) (F.φ j) = 0 := by
  have h1 := (E.eigen i).2 (F.φ j) (F.eigen j).1
  have h2 := (F.eigen j).2 (E.φ i) (E.eigen i).1
  have h2' := congrArg (starRingEnd ℂ) h2
  rw [← form_conj L v κ (F.eigen j).1 (E.eigen i).1] at h2'
  simp only [map_mul, Complex.conj_ofReal, ← inner2_conj (F.φ j) (E.φ i)] at h2'
  have hp : (((E.ε i : ℝ) : ℂ) - ((F.ε j : ℝ) : ℂ)) * inner2 (E.φ i) (F.φ j) = 0 := by
    linear_combination h2' - h1
  have hn : (((E.ε i : ℝ) : ℂ) - ((F.ε j : ℝ) : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hne)
  exact (mul_eq_zero.mp hp).resolve_left hn

/-- A summable positive occupation sequence allows only finitely many indices
at any given energy. No separate spectral finite-multiplicity premise is used. -/
theorem finite_energy_block {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (hs : Summable (fun i => fd β μ (E.ε i))) (e : ℝ) :
    {i : ℕ | E.ε i = e}.Finite := by
  have hp : (ENNReal.ofReal (fd β μ e)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (fd_pos β μ e)).ne'
  have hfin := ENNReal.finite_const_le_of_tsum_ne_top hs.tsum_ofReal_ne_top hp
  apply hfin.subset
  intro i hi
  change ENNReal.ofReal (fd β μ e) ≤ ENNReal.ofReal (fd β μ (E.ε i))
  rw [hi]

/-- Every eigenvector expands in the finite block of another complete basis at
its own energy. This equality is in L² and uses no pointwise evaluation functional. -/
theorem eigen_expansion_Lp {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E F : Eigenbasis L v κ) (e : ℝ) (I : Finset ℕ)
    (hI : ∀ i, i ∈ I ↔ E.ε i = e) (j : ℕ) (hj : F.ε j = e) :
    (F.memL2 j).toLp (F.φ j) =
      ∑ i ∈ I, inner2 (E.φ i) (F.φ j) • (E.memL2 i).toLp (E.φ i) := by
  classical
  obtain ⟨b, hb⟩ := exists_hilbertBasis E
  let u := (F.memL2 j).toLp (F.φ j)
  have hc : ∀ i, b.repr u i = inner2 (E.φ i) (F.φ j) := by
    intro i
    rw [b.repr_apply_apply, hb i]
    exact inner_toLp_eq_inner2 (E.memL2 i) (F.memL2 j)
  have hz : ∀ i, i ∉ I → inner2 (E.φ i) (F.φ j) = 0 := by
    intro i hi
    apply cross_inner_eq_zero E F i j
    intro he
    exact hi ((hI i).mpr (he.trans hj))
  have hs : HasSum (fun i => inner2 (E.φ i) (F.φ j) • b i) u := by
    simpa only [hc] using b.hasSum_repr u
  have hfin : HasSum (fun i => inner2 (E.φ i) (F.φ j) • b i)
      (∑ i ∈ I, inner2 (E.φ i) (F.φ j) • b i) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => by rw [hz i hi, zero_smul])
  have he := hs.unique hfin
  simpa only [hb] using he

/-- The finite L² block expansion is a genuine a.e. identity of functions. -/
theorem eigen_expansion_ae {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E F : Eigenbasis L v κ) (e : ℝ) (I : Finset ℕ)
    (hI : ∀ i, i ∈ I ↔ E.ε i = e) (j : ℕ) (hj : F.ε j = e) :
    F.φ j =ᵐ[μcell] (fun θ => ∑ i ∈ I, inner2 (E.φ i) (F.φ j) * E.φ i θ) := by
  have he := eigen_expansion_Lp E F e I hI j hj
  have hterm : ∀ i, (fun θ => (inner2 (E.φ i) (F.φ j) • (E.memL2 i).toLp (E.φ i) :
      Lp ℂ 2 μcell) θ) =ᵐ[μcell] (fun θ => inner2 (E.φ i) (F.φ j) * E.φ i θ) := by
    intro i
    filter_upwards [Lp.coeFn_smul (inner2 (E.φ i) (F.φ j)) ((E.memL2 i).toLp (E.φ i)),
      (E.memL2 i).coeFn_toLp] with θ hsm hθ
    simpa only [Pi.smul_apply, smul_eq_mul, hθ] using hsm
  filter_upwards [(F.memL2 j).coeFn_toLp,
    Lp.coeFn_fun_finsetSum I (fun i => inner2 (E.φ i) (F.φ j) • (E.memL2 i).toLp (E.φ i)),
    ae_all_iff.mpr hterm] with θ hF hsum hterms
  rw [← hF, he, hsum]
  exact Finset.sum_congr rfl (fun i _ => hterms i)

/-- The overlap columns in one finite energy block are orthonormal. -/
theorem block_overlap_inner {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E F : Eigenbasis L v κ) (e : ℝ) (I : Finset ℕ)
    (hI : ∀ i, i ∈ I ↔ E.ε i = e) (j k : ℕ) (hj : F.ε j = e) (hk : F.ε k = e) :
    (∑ i ∈ I, conj (inner2 (E.φ i) (F.φ j)) * inner2 (E.φ i) (F.φ k)) =
      if j = k then 1 else 0 := by
  classical
  have hO : Orthonormal ℂ (fun i => (E.memL2 i).toLp (E.φ i)) := by
    apply orthonormal_iff_ite.mpr
    intro i k
    exact (inner_toLp_eq_inner2 (E.memL2 i) (E.memL2 k)).trans (E.orthonormal i k)
  have hh := hO.inner_sum (fun i => inner2 (E.φ i) (F.φ j))
    (fun i => inner2 (E.φ i) (F.φ k)) I
  rw [← eigen_expansion_Lp E F e I hI j hj, ← eigen_expansion_Lp E F e I hI k hk,
    inner_toLp_eq_inner2, F.orthonormal] at hh
  exact hh.symm

/-- A finite matrix with orthonormal columns contracts the corresponding
pointwise coefficient norm. This is Bessel's inequality in a finite Euclidean space. -/
theorem finite_coefficient_bessel (I J : Finset ℕ) (c : ℕ → ℕ → ℂ)
    (hc : ∀ j ∈ J, ∀ k ∈ J, (∑ i ∈ I, conj (c i j) * c i k) =
      if j = k then 1 else 0) (u : ℕ → ℂ) :
    (∑ j ∈ J, ‖∑ i ∈ I, c i j * u i‖ ^ 2) ≤ ∑ i ∈ I, ‖u i‖ ^ 2 := by
  classical
  let W : J → EuclideanSpace ℂ I := fun j => WithLp.toLp 2 (fun i : I => c i j)
  let X : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i : I => conj (u i))
  have hw : ∀ j k : J, ⟪W j, W k⟫_ℂ = ∑ i ∈ I, conj (c i j) * c i k := by
    intro j k
    simp [W, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_coe_sort, Finset.sum_attach, mul_comm]
    exact Finset.sum_attach I (fun i : ℕ => c i (k : ℕ) * conj (c i (j : ℕ)))
  have hO : Orthonormal ℂ W := by
    apply orthonormal_iff_ite.mpr
    intro j k
    rw [hw]
    simpa only [Subtype.ext_iff] using hc j j.2 k k.2
  have hx : ∀ j : J, ⟪W j, X⟫_ℂ = conj (∑ i ∈ I, c i j * u i) := by
    intro j
    simp [W, X, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_coe_sort, Finset.sum_attach, map_sum, map_mul,
      mul_comm]
    exact Finset.sum_attach I (fun i : ℕ => conj (c i (j : ℕ)) * conj (u i))
  have hb := hO.sum_inner_products_le X (s := Finset.univ)
  have hb' : (∑ j : J, ‖∑ i ∈ I, c i j * u i‖ ^ 2) ≤ ∑ i : I, ‖u i‖ ^ 2 := by
    simpa only [hx, norm_conj, EuclideanSpace.norm_sq_eq, X, PiLp.toLp_apply] using hb
  rw [Finset.sum_coe_sort J (fun j => ‖∑ i ∈ I, c i j * u i‖ ^ 2),
    Finset.sum_coe_sort I (fun i => ‖u i‖ ^ 2)] at hb'
  exact hb'

/-- The density in one finite block cannot increase under the overlap expansion. -/
theorem block_density_le {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E F : Eigenbasis L v κ) (e : ℝ) (I J : Finset ℕ)
    (hI : ∀ i, i ∈ I ↔ E.ε i = e) (hJ : ∀ j, j ∈ J ↔ F.ε j = e)
    (θ : Cell) (hpoint : ∀ j ∈ J,
      F.φ j θ = ∑ i ∈ I, inner2 (E.φ i) (F.φ j) * E.φ i θ) :
    (∑ j ∈ J, ‖F.φ j θ‖ ^ 2) ≤ ∑ i ∈ I, ‖E.φ i θ‖ ^ 2 := by
  have hc : ∀ j ∈ J, ∀ k ∈ J,
      (∑ i ∈ I, conj (inner2 (E.φ i) (F.φ j)) * inner2 (E.φ i) (F.φ k)) =
        if j = k then 1 else 0 := by
    intro j hj k hk
    exact block_overlap_inner E F e I hI j k ((hJ j).mp hj) ((hJ k).mp hk)
  calc
    (∑ j ∈ J, ‖F.φ j θ‖ ^ 2) =
        ∑ j ∈ J, ‖∑ i ∈ I, inner2 (E.φ i) (F.φ j) * E.φ i θ‖ ^ 2 :=
      Finset.sum_congr rfl (fun j hj => by rw [hpoint j hj])
    _ ≤ _ := finite_coefficient_bessel I J (fun i j => inner2 (E.φ i) (F.φ j)) hc
      (fun i => E.φ i θ)

/-- For summable occupations, every orbital has an a.e. pointwise expansion in
the other basis, with only its finite energy block contributing. -/
theorem orbital_expansion_ae {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E F : Eigenbasis L v κ) (β μ : ℝ) (hs : Summable (fun i => fd β μ (E.ε i))) (j : ℕ) :
    F.φ j =ᵐ[μcell] (fun θ => ∑' i, inner2 (E.φ i) (F.φ j) * E.φ i θ) := by
  classical
  let I := (finite_energy_block E β μ hs (F.ε j)).toFinset
  have hI : ∀ i, i ∈ I ↔ E.ε i = F.ε j := by simp [I]
  have ha := eigen_expansion_ae E F (F.ε j) I hI j rfl
  have he : (fun θ => ∑ i ∈ I, inner2 (E.φ i) (F.φ j) * E.φ i θ) =
      (fun θ => ∑' i, inner2 (E.φ i) (F.φ j) * E.φ i θ) := by
    funext θ
    symm
    apply tsum_eq_sum
    intro i hi
    have hz : inner2 (E.φ i) (F.φ j) = 0 := cross_inner_eq_zero E F i j (by
      intro h
      exact hi ((hI i).mpr h))
    rw [hz, zero_mul]
  rwa [he] at ha

/-- The norm-square sum over a finite energy fibre is the ordinary finite sum. -/
theorem tsum_energy_block (ε : ℕ → ℝ) (e : ℝ) (I : Finset ℕ)
    (hI : ∀ i, i ∈ I ↔ ε i = e) (a : ℕ → ℝ) :
    (∑' i : {i : ℕ | ε i = e}, a i) = ∑ i ∈ I, a i := by
  classical
  have he : {i : ℕ | ε i = e} = {i : ℕ | i ∈ I} := by
    ext i
    exact (hI i).symm
  rw [he]
  exact Finset.tsum_subtype I a

/-- On a shared set of pointwise expansion identities, every energy block has
basis-independent density. The quantifier over energies is inside the pointwise
statement, so no uncountable intersection of full-measure sets is used. -/
theorem block_norm_tsum_eq {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E F : Eigenbasis L v κ) (β μ : ℝ)
    (hsE : Summable (fun i => fd β μ (E.ε i)))
    (hsF : Summable (fun j => fd β μ (F.ε j))) (θ : Cell)
    (hEF : ∀ j, F.φ j θ = ∑' i, inner2 (E.φ i) (F.φ j) * E.φ i θ)
    (hFE : ∀ i, E.φ i θ = ∑' j, inner2 (F.φ j) (E.φ i) * F.φ j θ) (e : ℝ) :
    (∑' i : {i : ℕ | E.ε i = e}, ‖E.φ i θ‖ ^ 2) =
      ∑' j : {j : ℕ | F.ε j = e}, ‖F.φ j θ‖ ^ 2 := by
  classical
  let I := (finite_energy_block E β μ hsE e).toFinset
  let J := (finite_energy_block F β μ hsF e).toFinset
  have hI : ∀ i, i ∈ I ↔ E.ε i = e := by simp [I]
  have hJ : ∀ j, j ∈ J ↔ F.ε j = e := by simp [J]
  have hpointF : ∀ j ∈ J, F.φ j θ = ∑ i ∈ I, inner2 (E.φ i) (F.φ j) * E.φ i θ := by
    intro j hj
    rw [hEF j]
    apply tsum_eq_sum
    intro i hi
    have hz : inner2 (E.φ i) (F.φ j) = 0 := cross_inner_eq_zero E F i j (by
      intro he
      exact hi ((hI i).mpr (he.trans ((hJ j).mp hj))))
    rw [hz, zero_mul]
  have hpointE : ∀ i ∈ I, E.φ i θ = ∑ j ∈ J, inner2 (F.φ j) (E.φ i) * F.φ j θ := by
    intro i hi
    rw [hFE i]
    apply tsum_eq_sum
    intro j hj
    have hz : inner2 (F.φ j) (E.φ i) = 0 := cross_inner_eq_zero F E j i (by
      intro he
      exact hj ((hJ j).mpr (he.trans ((hI i).mp hi))))
    rw [hz, zero_mul]
  rw [tsum_energy_block E.ε e I hI (fun i => ‖E.φ i θ‖ ^ 2),
    tsum_energy_block F.ε e J hJ (fun j => ‖F.φ j θ‖ ^ 2)]
  exact le_antisymm (block_density_le F E e J I hJ hI θ hpointE)
    (block_density_le E F e I J hI hJ θ hpointF)

/-- Grouping an honestly summable pointwise density series by its energy. -/
theorem fibreDensity_grouped {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (θ : Cell)
    (hs : Summable (fun i => fd β μ (E.ε i) * ‖E.φ i θ‖ ^ 2)) :
    fibreDensity β μ E θ = ∑' e : ℝ, fd β μ e *
      (∑' i : {i : ℕ | E.ε i = e}, ‖E.φ i θ‖ ^ 2) := by
  have hh := hs.hasSum.tsum_fiberwise E.ε
  have he : fibreDensity β μ E θ =
      ∑' e : ℝ, ∑' i : {i : ℕ | E.ε i = e}, fd β μ (E.ε i) * ‖E.φ i θ‖ ^ 2 := by
    exact hh.tsum_eq.symm
  rw [he]
  apply tsum_congr
  intro e
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [i.2]

/-- Full spectral basis independence of the Fermi–Dirac density as an a.e.
class. This permits different eigenvectors and arbitrary unitary changes inside
degenerate energy blocks, not only matching orbital representatives. -/
theorem fibreDensity_basis_independent {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E F : Eigenbasis L v κ) (β μ : ℝ)
    (hsE : Summable (fun i => fd β μ (E.ε i)))
    (hsF : Summable (fun j => fd β μ (F.ε j))) :
    fibreDensity β μ E =ᵐ[μcell] fibreDensity β μ F := by
  have haEF := ae_all_iff.mpr (orbital_expansion_ae E F β μ hsE)
  have haFE := ae_all_iff.mpr (orbital_expansion_ae F E β μ hsF)
  filter_upwards [haEF, haFE, (fibreDensity_integrable_of_summable E β μ hsE).1,
    (fibreDensity_integrable_of_summable F β μ hsF).1] with θ hEF hFE hSE hSF
  rw [fibreDensity_grouped E β μ θ hSE, fibreDensity_grouped F β μ θ hSF]
  exact tsum_congr (fun e => congrArg (fun t : ℝ => fd β μ e * t)
    (block_norm_tsum_eq E F β μ hsE hsF θ hEF hFE e))



/-- Every set-mass observable is independent of the spectral eigenbasis. -/
theorem setIntegral_basis_independent {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E F : Eigenbasis L v κ) (β μ : ℝ)
    (hsE : Summable (fun i => fd β μ (E.ε i)))
    (hsF : Summable (fun j => fd β μ (F.ε j))) (s : Set Cell) :
    (∫ θ in s, fibreDensity β μ E θ ∂μcell) =
      ∫ θ in s, fibreDensity β μ F θ ∂μcell :=
  integral_congr_ae (ae_restrict_of_ae (fibreDensity_basis_independent E F β μ hsE hsF))

/-- Zone-only analytic premises produce a family on all quasi-momenta with
exactly the summability and product-integrability fields used by BlochFDRep.
Outside BZ the initial bases are retained. This is a conditional assembly
lemma, not an assertion that general Kato potentials satisfy its premises. -/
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
  letI : IsFiniteMeasure ν := ⟨by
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
