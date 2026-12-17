import ThermalCrystals.Ground.GenericConormalTrace
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Summed Hilbert-valued angular trace without a multiplicity loss -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground.ColumnEngine


/-- Apply the annular Sobolev estimate to countably many angular coefficients and sum
their squared energies. The constant is independent of angular multiplicities. -/
theorem conormal_logShell_trace_sum {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      {ι : Type*} [Countable ι] (z : ℝ) (u b : ι → ℝ → H),
      let I := Ioo (z-L) (z+L)
      (∀ i, MemLp (u i) 2 (volume.restrict I)) → (∀ i, MemLp (b i) 2 (volume.restrict I)) →
      (∀ i (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
        (∫ s, deriv φ s • u i s) = -∫ s, φ s • b i s) →
      ∀ᵐ s ∂volume.restrict (Ioo (z-L/2) (z+L/2)), (∑' i, ‖u i s‖ₑ^2) ≤
        C*((∫⁻ s in I, ∑' i, ‖u i s‖ₑ^2)+(∫⁻ s in I, ∑' i, ‖b i s‖ₑ^2)) := by
  obtain ⟨C,hC,htrace⟩ := conormal_logShell_trace hL
  refine ⟨ENNReal.ofReal (2*C^2),ENNReal.ofReal_ne_top,?_⟩
  intro H _ _ _ ι inst z u b I hu hb hweak
  let E (v : ℝ → H) : ℝ := ∫ x in I, ‖v x‖^2
  have hE (v : ℝ → H) : 0 ≤ E v := integral_nonneg fun _ => sq_nonneg _
  have hlin {v : ℝ → H} (hv : MemLp v 2 (volume.restrict I)) :
      ENNReal.ofReal (E v) = ∫⁻ x in I, ‖v x‖ₑ^2 := by
    dsimp only [E]
    rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
      (.of_forall fun _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  have hmode (i : ι) : ∀ᵐ s ∂volume.restrict (Ioo (z-L/2) (z+L/2)), ‖u i s‖ₑ^2 ≤
      ENNReal.ofReal (2*C^2)*((∫⁻ x in I, ‖u i x‖ₑ^2)+(∫⁻ x in I, ‖b i x‖ₑ^2)) := by
    obtain ⟨v,_,he,h⟩ := htrace z (u i) (b i) (hu i) (hb i) (hweak i)
    filter_upwards [he] with s hs
    rw [←hlin (hu i),←hlin (hb i),←ENNReal.ofReal_add (hE _) (hE _),
      ←ENNReal.ofReal_mul (by positivity),←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),hs]
    apply ENNReal.ofReal_le_ofReal
    have ht := pow_le_pow_left₀ (norm_nonneg _) (h s) 2
    change ‖v s‖^2 ≤ (C*(Real.sqrt (E (u i))+Real.sqrt (E (b i))))^2 at ht
    refine ht.trans ?_
    calc _ = C^2*(Real.sqrt (E (u i))+Real.sqrt (E (b i)))^2 := by ring
         _ ≤ C^2*(2*(E (u i)+E (b i))) := by
           apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
           nlinarith [sq_nonneg (Real.sqrt (E (u i))-Real.sqrt (E (b i))),
             Real.sq_sqrt (hE (u i)),Real.sq_sqrt (hE (b i))]
         _ = _ := by ring
  filter_upwards [ae_all_iff.mpr hmode] with s hs
  refine (tsum_le_tsum hs).trans_eq ?_
  rw [ENNReal.tsum_mul_left,tsum_add,lintegral_tsum (fun i => (hu i).aestronglyMeasurable.eNorm.pow_const 2),
    lintegral_tsum (fun i => (hb i).aestronglyMeasurable.eNorm.pow_const 2)]

end ThermalCrystals.Ground.ColumnEngine
