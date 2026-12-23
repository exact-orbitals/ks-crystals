module

public import ThermalCrystals.Ground.MixedSobolevSubsequence
public import ThermalCrystals.Ground.TaggedCurry
public import ThermalCrystals.L2Norm

/-! # Mixed Sobolev functions as functions of `X` with values in `H²` of the second variable -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology FourierTransform TemperedDistribution
open scoped SchwartzMap FourierTransform

namespace ThermalCrystals.Ground.MixedSobolev

/-- The space `L²(ℝ³)` of functions of the second variable. -/
abbrev SecondVariableL2 := Lp ℂ 2 (volume : Measure Phys)

section Bessel

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The distribution whose Fourier transform, multiplied by the weight `(1 + |ξ|²)^(s/2)`, is `g`.
-/
def ofBesselPotential (s : ℝ) (g : Lp H 2 (volume : Measure V)) : 𝓢'(V,H) :=
  besselPotential V H (-s) ((𝓕⁻ g : Lp H 2 volume) : 𝓢'(V,H))

theorem besselPotential_ofBesselPotential (s : ℝ) (g : Lp H 2 (volume : Measure V)) :
    besselPotential V H s (ofBesselPotential s g) = (𝓕⁻ g : Lp H 2 volume) := by
  simp [ofBesselPotential]

/-- A distribution with a weighted Fourier transform in `L²` is in the Sobolev space of order `s`.
-/
theorem ofBesselPotential_memSobolev (s : ℝ) (g : Lp H 2 (volume : Measure V)) :
    MemSobolev s 2 (ofBesselPotential s g) := ⟨_,besselPotential_ofBesselPotential ..⟩

end Bessel

/-- The function of the second frequency at a fixed first frequency. -/
def frequencySlice {d : ℕ} (g : WeightedFourier d) (ξ : PartialWaveSpace d) (η : Phys) := g (ξ,η)

private theorem slices_strong {d : ℕ} (g : WeightedFourier d) :
    StronglyMeasurable (Function.uncurry (frequencySlice g)) :=
  Lp.stronglyMeasurable g

private theorem slices_finite {d : ℕ} (g : WeightedFourier d) :
    ∫⁻ p, ‖Function.uncurry (frequencySlice g) p‖ₑ ^ 2 ∂(volume.prod volume) < ⊤ :=
  (memLp_two_iff_lintegral (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)

theorem frequencySlice_memLp {d : ℕ} (g : WeightedFourier d) :
    MemLp (curryL2 volume (frequencySlice g)) 2 volume :=
        memLp_curryL2 (slices_strong g) (slices_finite g)

/-- A square integrable function of both frequencies as a function of the first with values in
`L²` of the second. -/
def tagRow {d : ℕ} (g : WeightedFourier d) : Lp SecondVariableL2 2 (volume : Measure (PartialWaveSpace d)) :=
  (frequencySlice_memLp g).toLp _

/-- The values of `tagRow g` are those of `g` almost everywhere. -/
theorem tagRow_slice {d : ℕ} (g : WeightedFourier d) :
    ∀ᵐ ξ ∂volume, ∀ᵐ η ∂volume, tagRow g ξ η = g (ξ,η) := by
  filter_upwards [(frequencySlice_memLp g).coeFn_toLp, ae_memLp_slice (slices_strong g) (slices_finite g)] with ξ he hm
  change tagRow g ξ = _ at he
  rw [he]
  exact coeFn_curryL2 hm

/-- The norm of `tagRow g` is the norm of `g`, by Fubini's theorem. -/
theorem norm_tagRow {d : ℕ} (g : WeightedFourier d) : ‖tagRow g‖ = ‖g‖ := by
  have hq : ‖tagRow g‖^2 = ‖g‖^2 := by
    rw [← integral_norm_sq_Lp, ← integral_norm_sq_Lp]
    change _ = ∫ ξ, ‖g ξ‖^2 ∂(volume.prod volume)
    rw [integral_prod _ ((memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))]
    apply integral_congr_ae
    filter_upwards [(frequencySlice_memLp g).coeFn_toLp,ae_memLp_slice (slices_strong g) (slices_finite g)] with ξ h hs
    change tagRow g ξ = _ at h
    rw [h]
    exact norm_sq_curryL2 hs
  nlinarith [norm_nonneg (tagRow g),norm_nonneg g]

/-- The inverse Fourier transform in the first variable only. The value at `X` is the weighted
Fourier transform in the second variable of the trace at `X`. -/
def tagProfile {d : ℕ} (g : WeightedFourier d) : PartialWaveSpace d → SecondVariableL2 :=
  𝓕⁻ (EvenFourier.spectrum (n := 2*d+2) ((tagRow g : PartialWaveSpace d → SecondVariableL2)))

theorem tagProfile_critical {d : ℕ} (g : WeightedFourier d) :
    Continuous (tagProfile g) ∧
    EvenFourier.Represents (ofBesselPotential ((d:ℝ)+3) (tagRow g)) (tagProfile g) := by
  let F := ofBesselPotential ((d:ℝ)+3) (tagRow g)
  have hs : EvenFourier.order (2*d+2) = (d:ℝ)+3 := by unfold EvenFourier.order; push_cast; ring
  have hf : MemSobolev ((d:ℝ)+3) 2 F := ofBesselPotential_memSobolev _ _
  have hg : EvenFourier.IsWeightedRow (n := 2*d+2) F (tagRow g) := by
    unfold EvenFourier.IsWeightedRow
    rw [←fourier_besselPotential_eq_smulLeftCLM_fourier_apply,hs,besselPotential_ofBesselPotential,
      Lp.fourier_toTemperedDistribution_eq,fourier_fourierInv_eq]
  obtain ⟨g',u,hg',he,hu⟩ := EvenFourier.exists_continuous_representative (n := 2*d+2) (hs.symm ▸ hf)
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM SecondVariableL2 (volume : Measure (PartialWaveSpace d)) 2) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := SecondVariableL2) (μ := (volume : Measure (PartialWaveSpace d))) (p := 2))
  have eq : g'=tagRow g := hinj (hg'.symm.trans hg)
  subst g'
  have eu : (u : PartialWaveSpace d → SecondVariableL2) = tagProfile g := he
  exact ⟨eu ▸ u.continuous,eu ▸ hu⟩

/-- The even case: the difference from the value at `0` is of smaller order than `‖X‖^(3/2)` in
the `H²` norm of the second variable. -/
theorem even_tagProfile_remainder {d : ℕ} (g : WeightedFourier d) (h : Function.Even (tagProfile g)) :
    (fun X => tagProfile g X-tagProfile g 0) =o[𝓝 0] (fun X => ‖X‖^(3/2:ℝ)) := by
  exact (EvenFourier.even_inverse_remainder (n := 2*d+2) (tagRow g) (Lp.memLp _) h).2

end ThermalCrystals.Ground.MixedSobolev
