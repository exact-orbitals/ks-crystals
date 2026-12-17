import ThermalCrystals.Ground.MixedSobolevExtraction
import ThermalCrystals.Ground.TaggedCurry

/-! # The iterated Bessel Hilbert space of a mixed Fourier row -/

noncomputable section
open MeasureTheory Filter Topology FourierTransform TemperedDistribution
open scoped SchwartzMap FourierTransform

namespace ThermalCrystals.Ground.MixedSobolev

abbrev ReceiverRow := Lp ℂ 2 (volume : Measure Receiver)

section Bessel

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The native Sobolev distribution whose weighted Fourier row is g. -/
def ofBesselRow (s : ℝ) (g : Lp H 2 (volume : Measure V)) : 𝓢'(V,H) :=
  besselPotential V H (-s) ((𝓕⁻ g : Lp H 2 volume) : 𝓢'(V,H))

theorem besselPotential_ofBesselRow (s : ℝ) (g : Lp H 2 (volume : Measure V)) :
    besselPotential V H s (ofBesselRow s g) = (𝓕⁻ g : Lp H 2 volume) := by
  simp [ofBesselRow]

theorem ofBesselRow_memSobolev (s : ℝ) (g : Lp H 2 (volume : Measure V)) :
    MemSobolev s 2 (ofBesselRow s g) := ⟨_,besselPotential_ofBesselRow ..⟩

end Bessel

/-- Frequency slices of a mixed row with the full H² receiver norm. -/
private def slices {d : ℕ} (g : Row d) (ξ : Tag d) (η : Receiver) := g (ξ,η)

private theorem slices_strong {d : ℕ} (g : Row d) : StronglyMeasurable (Function.uncurry (slices g)) :=
  Lp.stronglyMeasurable g

private theorem slices_finite {d : ℕ} (g : Row d) :
    ∫⁻ p, ‖Function.uncurry (slices g) p‖ₑ ^ 2 ∂(volume.prod volume) < ⊤ :=
  (memLp_two_iff_lintegral (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)

private theorem slices_memLp {d : ℕ} (g : Row d) :
    MemLp (curryL2 volume (slices g)) 2 volume := memLp_curryL2 (slices_strong g) (slices_finite g)

def tagRow {d : ℕ} (g : Row d) : Lp ReceiverRow 2 (volume : Measure (Tag d)) :=
  (slices_memLp g).toLp _

/-- The iterated weighted row agrees a.e. with the original joint Fourier row. -/
theorem tagRow_slice {d : ℕ} (g : Row d) :
    ∀ᵐ ξ ∂volume, ∀ᵐ η ∂volume, tagRow g ξ η = g (ξ,η) := by
  filter_upwards [(slices_memLp g).coeFn_toLp, ae_memLp_slice (slices_strong g) (slices_finite g)] with ξ he hm
  change tagRow g ξ = _ at he
  rw [he]
  exact coeFn_curryL2 hm

private theorem norm_sq_Lp {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (g : Lp E 2 μ) : ‖g‖^2 = ∫ ξ, ‖g ξ‖^2 ∂μ := by
  have eq := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
  rw [L2.inner_def] at eq
  simp only [inner_self_eq_norm_sq_to_K] at eq
  change (∫ x, (↑‖g x‖ : ℂ)^2 ∂μ) = (↑‖g‖ : ℂ)^2 at eq
  simp only [←Complex.ofReal_pow,integral_complex_ofReal] at eq
  exact (Complex.ofReal_injective eq).symm

/-- Fubini gives equality of the iterated and joint Sobolev norms. -/
theorem norm_tagRow {d : ℕ} (g : Row d) : ‖tagRow g‖ = ‖g‖ := by
  have hq : ‖tagRow g‖^2 = ‖g‖^2 := by
    rw [norm_sq_Lp, norm_sq_Lp]
    change _ = ∫ ξ, ‖g ξ‖^2 ∂(volume.prod volume)
    rw [integral_prod _ ((memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))]
    apply integral_congr_ae
    filter_upwards [(slices_memLp g).coeFn_toLp,ae_memLp_slice (slices_strong g) (slices_finite g)] with ξ h hs
    change tagRow g ξ = _ at h
    rw [h]
    exact norm_sq_curryL2 hs
  nlinarith [norm_nonneg (tagRow g),norm_nonneg g]

/-- Partial inversion in X, keeping the weighted receiver Fourier row as its Hilbert value. -/
def tagProfile {d : ℕ} (g : Row d) : Tag d → ReceiverRow :=
  𝓕⁻ (CriticalFourier.spectrum (n := 2*d+2) ((tagRow g : Tag d → ReceiverRow)))

theorem tagProfile_critical {d : ℕ} (g : Row d) :
    MemSobolev ((d:ℝ)+3) 2 (ofBesselRow ((d:ℝ)+3) (tagRow g)) ∧
    Continuous (tagProfile g) ∧
    CriticalFourier.Represents (ofBesselRow ((d:ℝ)+3) (tagRow g)) (tagProfile g) := by
  let F := ofBesselRow ((d:ℝ)+3) (tagRow g)
  have hs : CriticalFourier.order (2*d+2) = (d:ℝ)+3 := by unfold CriticalFourier.order; push_cast; ring
  have hf : MemSobolev ((d:ℝ)+3) 2 F := ofBesselRow_memSobolev _ _
  have hg : CriticalFourier.IsWeightedRow (n := 2*d+2) F (tagRow g) := by
    unfold CriticalFourier.IsWeightedRow
    rw [←fourier_besselPotential_eq_smulLeftCLM_fourier_apply,hs,besselPotential_ofBesselRow,
      Lp.fourier_toTemperedDistribution_eq,fourier_fourierInv_eq]
  obtain ⟨g',u,hg',he,hu⟩ := CriticalFourier.exists_continuous_representative (n := 2*d+2) (hs.symm ▸ hf)
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ReceiverRow (volume : Measure (Tag d)) 2) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ReceiverRow) (μ := (volume : Measure (Tag d))) (p := 2))
  have eq : g'=tagRow g := hinj (hg'.symm.trans hg)
  subst g'
  have eu : (u : Tag d → ReceiverRow) = tagProfile g := he
  exact ⟨hf,eu ▸ u.continuous,eu ▸ hu⟩

/-- The critical limit in the receiver H² norm, with its mixed Sobolev norm as prefactor. -/
theorem even_tagProfile_remainder {d : ℕ} (g : Row d) (h : Function.Even (tagProfile g)) :
    (∀ X, ‖tagProfile g X - tagProfile g 0‖ ≤ CriticalFourier.absoluteConstant*‖g‖*‖X‖^(3/2:ℝ)) ∧
    (fun X => tagProfile g X-tagProfile g 0) =o[𝓝 0] (fun X => ‖X‖^(3/2:ℝ)) := by
  have he := CriticalFourier.even_inverse_remainder (n := 2*d+2) (tagRow g) (Lp.memLp _) h
  have hs : CriticalFourier.l2Size (n := 2*d+2) (tagRow g) = ‖g‖ := by
    unfold CriticalFourier.l2Size
    rw [←norm_sq_Lp, Real.sqrt_sq (norm_nonneg _),norm_tagRow]
  refine ⟨fun X => (he.1 X).trans ?_,he.2⟩
  rw [hs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (CriticalFourier.constant_le_absolute _) (norm_nonneg _))
    (Real.rpow_nonneg (norm_nonneg _) _)

end ThermalCrystals.Ground.MixedSobolev
