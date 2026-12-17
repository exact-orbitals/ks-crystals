import ThermalCrystals.Ground.MixedJetRow
import ThermalCrystals.Ground.ShortParts

/-! Pass the mixed energy of the tested scalar form to the Fourier row. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- The scalar jet extends the gauged form from the chart ball. Only its
continuous trace on the first-tag axis enters the decay condition. -/
def formEnergy {d : ℕ} (L : ℝ) (f : ℕ → Chart d → ℂ) : Prop :=
  ∃ (κ ζ B : ℝ) (J : ℕ → List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → ℂ),
    (∀ n, IsMixedSobolevJet (d+3) 2 (J n)) ∧
    (∀ n, mixedJetNormSq (J n) (d+3) 2 ≤ B) ∧
    (∀ n, f n =ᵐ[volume.restrict (ball 0 L)] fun z => formGauge κ ζ z * J n [] [] z) ∧
    Tendsto (fun n => ∫⁻ y in ball (0 : Phys) L,
      ‖mixedPointValue (J n) 0 y‖ₑ ^ 2) atTop (𝓝 0)

/-- The volume identity holds almost everywhere. The axis identity uses
the pointwise representative from the same mixed jet. -/
theorem formEnergy.tested {d : ℕ} {L : ℝ} {f : ℕ → Chart d → ℂ}
    (h : formEnergy L f) : TestedForm L f := by
  obtain ⟨κ,ζ,B,J,reg,energy,read,low⟩ := h
  obtain ⟨C,hC,toRow⟩ := mixed_jet_row d
  choose v bound rep using fun n => toRow (J n) (reg n)
  refine ⟨κ,ζ,Real.sqrt (C*B),v,?_,?_,?_⟩
  · intro n
    exact Real.le_sqrt_of_sq_le ((bound n).trans (mul_le_mul_of_nonneg_left (energy n) hC))
  · obtain ⟨_,_,point⟩ := mixed_pointValue.{0} (2*d+3) 3 (d+3) 2 (by omega) (by norm_num)
    intro n
    filter_upwards [read n,ae_restrict_of_ae (point ℂ (J n) (reg n)).2.1] with z hz hp
    change mixedPointValue (J n) z.1 z.2 = J n [] [] z at hp
    change f n z = formGauge κ ζ z * MixedSobolev.representative (v n) z
    rw [rep n z,hp]
    exact hz
  · have axis (n : ℕ) (y : Phys) :
        MixedSobolev.representative (v n) (0,y) = mixedPointValue (J n) 0 y :=
      rep n (0,y)
    simp only [axis]
    exact low

end ThermalCrystals.Ground.JOrigin
