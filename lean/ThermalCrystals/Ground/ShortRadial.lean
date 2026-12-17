import ThermalCrystals.Ground.ShortGauge

/-! Even extension of the tested frozen form on the inner chart. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- Averaging in the tag variable preserves the local scalar reading almost
everywhere and fixes the entire receiver axis pointwise. -/
theorem even_representative {d : ℕ} {L κ ζ : ℝ} {f : Chart d → ℂ} {v : MixedSobolev.Row d}
    (rad : TagRadialOn f (ball 0 L))
    (read : f =ᵐ[volume.restrict (ball 0 L)] fun z =>
      formGauge κ ζ z * MixedSobolev.representative v z) :
    ∃ u : MixedSobolev.Row d, ‖u‖ ≤ ‖v‖ ∧ Function.Even (MixedSobolev.tagProfile u) ∧
      (f =ᵐ[volume.restrict (ball 0 L)] fun z =>
        formGauge κ ζ z * MixedSobolev.representative u z) ∧
      ∀ y : Phys, MixedSobolev.representative u (0,y) = MixedSobolev.representative v (0,y) := by
  refine ⟨MixedSobolev.evenPart v,MixedSobolev.norm_evenPart_le v,?_,?_,?_⟩
  · apply MixedSobolev.tagProfile_even
    intro X y
    rw [MixedSobolev.representative_evenPart,MixedSobolev.representative_evenPart]
    simp only [MixedSobolev.tagFlip_apply,neg_neg]
    ring
  · have orig := (ae_restrict_iff' measurableSet_ball).mp read
    have flip := (MixedSobolev.tagFlip_measurePreserving d).quasiMeasurePreserving.ae orig
    apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards [orig,flip] with z hz ht mem
    have mem' : (-z.1,z.2) ∈ ball (0 : Chart d) L := by
      rw [mem_ball_zero_iff] at mem ⊢
      rwa [Prod.norm_def,norm_neg,← Prod.norm_def]
    have eq : f (-z.1,z.2) = formGauge κ ζ (-z.1,z.2) *
        MixedSobolev.representative v (-z.1,z.2) := ht mem'
    have hf : f (-z.1,z.2) = f z := rad (-z.1) z.1 z.2 mem' (norm_neg _)
    rw [hf,show formGauge κ ζ (-z.1,z.2) = formGauge κ ζ z by simp [formGauge]] at eq
    have same : MixedSobolev.representative v (-z.1,z.2) = MixedSobolev.representative v z :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (eq.symm.trans (hz mem))
    rw [MixedSobolev.representative_evenPart,MixedSobolev.tagFlip_apply,same,hz mem]
    ring
  · intro y
    rw [MixedSobolev.representative_evenPart]
    simp only [MixedSobolev.tagFlip_apply,neg_zero]
    ring

end ThermalCrystals.Ground.JOrigin
