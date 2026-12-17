import ThermalCrystals.Uniqueness.FourierFinite
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section

-- Match Mathlib Fourier analysis' normalized circle measure.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
namespace ThermalCrystals.Uniqueness

/-- Finite Fourier L2 vector sums represent the actual finite raw polynomials
almost everywhere; all scalar and sum representative changes are countable. -/
theorem fourier_sum_coe_ae {ι : Type*} [Countable ι] (s : Finset ι)
    (n : ι → Fin 3 → ℤ) (a : ι → ℂ) :
    ((∑ i ∈ s, a i • UnitAddTorus.mFourierBasis (n i) : Lp ℂ 2 (volume : Measure Cell)) : Cell → ℂ) =ᵐ[volume]
      (fun θ => ∑ i ∈ s, a i * UnitAddTorus.mFourier (n i) θ) := by
  have hsum := Lp.coeFn_finsetSum s (fun i => a i • UnitAddTorus.mFourierBasis (n i))
  have hs : ∀ᵐ θ ∂volume, ∀ i : ι,
      (a i • UnitAddTorus.mFourierBasis (n i) : Lp ℂ 2 (volume : Measure Cell)) θ =
        a i * (UnitAddTorus.mFourierBasis (n i) : Lp ℂ 2 (volume : Measure Cell)) θ :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul (a i) _
  have hb : ∀ᵐ θ ∂volume, ∀ i : ι,
      (UnitAddTorus.mFourierBasis (n i) : Lp ℂ 2 (volume : Measure Cell)) θ = UnitAddTorus.mFourier (n i) θ := by
    apply ae_all_iff.mpr
    intro i
    simp only [UnitAddTorus.coe_mFourierBasis]
    convert UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 (n i) using 1
    rfl
  filter_upwards [hsum,hs,hb] with θ hsumθ hsθ hbθ
  rw [hsumθ]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hsθ i,hbθ i]

/-- Every actual L2 vector admits a sequence of its finite Fourier projections
converging almost everywhere. No pointwise convergence of the full Fourier
series is asserted. -/
theorem exists_fourier_polynomials_ae {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    ∃ s : ℕ → Finset (Fin 3 → ℤ), ∀ᵐ θ ∂μcell,
      Tendsto (fun k => ∑ n ∈ s k, coeff f n * UnitAddTorus.mFourier n θ) atTop (𝓝 (f θ)) := by
  have hμ : μcell = (volume : Measure Cell) := rfl
  rw [hμ] at hf ⊢
  let b : HilbertBasis (Fin 3 → ℤ) ℂ (Lp ℂ 2 (volume : Measure Cell)) := UnitAddTorus.mFourierBasis
  let F := hf.toLp f
  have hcoef (n : Fin 3 → ℤ) : b.repr F n = coeff f n := by
    dsimp [b]
    rw [UnitAddTorus.mFourierBasis_repr]
    unfold UnitAddTorus.mFourierCoeff coeff
    change (∫ θ, UnitAddTorus.mFourier (-n) θ * F θ ∂volume) =
      ∫ θ, UnitAddTorus.mFourier (-n) θ * f θ ∂volume
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with θ hθ
    rw [show F θ = f θ from hθ]
  have hh : HasSum (fun i : ℕ => coeff f (freeEnum i) • b (freeEnum i)) F := by
    have he := (freeEnum.hasSum_iff (f := fun n => b.repr F n • b n)).mpr (b.hasSum_repr F)
    convert he using 1
    funext i
    change coeff f (freeEnum i) • b (freeEnum i) = b.repr F (freeEnum i) • b (freeEnum i)
    rw [hcoef]
  have hm := tendstoInMeasure_of_tendsto_Lp hh.tendsto_sum_nat
  have hraw : TendstoInMeasure (volume : Measure Cell)
      (fun k θ => ∑ i ∈ Finset.range k, coeff f (freeEnum i) * UnitAddTorus.mFourier (freeEnum i) θ)
      atTop f :=
    TendstoInMeasure.congr (fun k => fourier_sum_coe_ae (Finset.range k) freeEnum (fun i => coeff f (freeEnum i)))
      hf.coeFn_toLp hm
  obtain ⟨φ,hφ,hae⟩ := hraw.exists_seq_tendsto_ae
  refine ⟨fun k => (Finset.range (φ k)).map freeEnum.toEmbedding, ?_⟩
  filter_upwards [hae] with θ hθ
  simpa only [Finset.sum_map,Equiv.coe_toEmbedding] using hθ
end ThermalCrystals.Uniqueness
