import ThermalCrystals.Ground.OneHoleJetLiftModeOrder
import ThermalCrystals.Ground.OneHoleJetLiftModeTrace

/-! # Two-order transfer on the selected angular coefficient

Only the Hessian used to form each shifted trace is in physical space.
The higher-order input is entirely within the selected lifted mode.
In particular, the odd terminal step uses one radial weak derivative,
with no control required for the other harmonics.
-/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- The derivative is taken after the radial normalization. It is tested
only away from zero. The norm uses ordinary lifted volume. -/
def OneHoleModeRadialTest (d : ℕ) (a : Fin (2*d+1)) (u : Column 3 H) (B : ℝ) : Prop :=
  ∃ b : ℝ → H, MemLp (fun X : PartialWaveSpace d => b ‖X‖) 2 volume ∧
    ‖jetColumn (fun X : PartialWaveSpace d => b ‖X‖)‖ ≤ B ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      (∫ r, deriv φ r • (r⁻¹^d • realModeCoefficient ⟨d,a⟩ u r)) =
        -(∫ r, φ r • b r)

/-- The scalar radial derivative budget bounds each Cartesian component
with coefficient one. The weak equation extends across the origin. -/
theorem oneHole_mode_order_radial (d : ℕ) (a : Fin (2*d+1)) (u : Column 3 H)
    {C B : ℝ} (mass : ‖u‖ ≤ C) (radial : OneHoleModeRadialTest d a u B) :
    OneHoleModeOrder 1 (oneHoleRawMode d a u)
      (max (Real.sqrt ((partialWaveArea d).toReal * C^2)) B) := by
  obtain ⟨b,mb,cap,law⟩ := radial
  let f := fun r : ℝ => r⁻¹^d • realModeCoefficient ⟨d,a⟩ u r
  let g := fun (j : Fin (2*d+3)) (X : PartialWaveSpace d) => (X j / ‖X‖) • b ‖X‖
  have mf : MemLp (fun X : PartialWaveSpace d => f ‖X‖) 2 volume := (realMode_form_mass d a u).1
  have mg (j) : MemLp (g j) 2 volume := partialWave_radialGradient_memLp mb j
  have weak := partialWave_hasHilbertWeakGradient (V := f) (B := b) d mf mb law
  rw [OneHoleModeOrder]
  refine ⟨(oneHole_raw_mode_norm d a u mass).trans (le_max_left _ _),
    fun j => jetColumn (g j),
    weakGradient_congr_ae weak (jetColumn_ae mf).symm (fun j => (jetColumn_ae (mg j)).symm),?_⟩
  intro j
  change ‖jetColumn (g j)‖ ≤ _
  refine le_trans ?_ (cap.trans (le_max_right _ _))
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [jetColumn_ae (mg j),jetColumn_ae mb] with X h k
  rw [h,k]
  change ‖(X j / ‖X‖) • b ‖X‖‖ ≤ ‖b ‖X‖‖
  rw [norm_smul,norm_div,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (div_le_one_of_le₀ (PiLp.norm_apply_le X j) (norm_nonneg X))

variable [TopologicalSpace.SeparableSpace H]

/-- The harmonic may be chosen before the estimate. No control on
derivatives of the unprojected shifted trace is needed here. -/
theorem oneHole_mode_order_step (d : ℕ) (a : Fin (2*d+1)) (s : ℕ)
    (u : Column 3 H) (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    {B : ℝ} (src : OneHoleModeOrder s (oneHoleRawMode d a (oneHoleShiftedTrace u p)) B) :
    OneHoleModeOrder (s+2) (oneHoleRawMode d a u) (4*B) := by
  let I := ContinuousLinearMap.id ℝ H
  obtain ⟨w,read,law⟩ := oneHole_raw_mode_law d a u g p weak grad
  rw [← read]
  exact oneHole_mode_resolvent_order I (fun _ _ h => h) (fun _ => le_rfl) s w _ law src

end ThermalCrystals.Ground.LiftRegularity
