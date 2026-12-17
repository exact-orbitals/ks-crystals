import ThermalCrystals.Ground.ShortHarmonics
import ThermalCrystals.Ground.ShortOneRead

/-! Transfer a single measured harmonic to the retained chart along one weak subsequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport JOrigin
open private CFinalGDRetained.harmonic_test from ThermalCrystals.Ground.ShortHarmonics
open private CFinalGDRetained.scalar_lift_read from ThermalCrystals.Ground.ShortOneRead

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- Read every finite-volume coefficient on one conull set before evaluating
the weak limit at the radial image of each retained chart point. -/
theorem high_harmonic (target : ℕ) {s L U : ℝ} {φ : ℕ → ℕ} {X : ∀ n, T.TestColumn (φ n)}
    {e : ℕ} (he : e ≤ 2*T.q+8) (lift : T.liftEnergy s L φ)
    (fixed : ∀ᶠ n in atTop, T.axisTest s U (φ n) (X n)) (i : Fin (2*e+1)) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ W : MixedSobolev.Row e,
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart target) L),
      Tendsto (fun n => inner ℂ (X (θ n)) ((T.seq.ensemble (φ (θ n))).twoHoleHarmonicCoeff
        (T.two (φ (θ n))) c R e i ‖z.1‖ z.2)) atTop
        (𝓝 (radialTransfer e target (fun w => formGauge (twoHoleKappa Z e) (M.charge T.p.1) w *
          MixedSobolev.representative W w) z)) := by
  obtain ⟨D,rows⟩ := CFinalGDRetained.harmonic_test T (X := X) he lift fixed i
  obtain ⟨N,late⟩ := eventually_atTop.mp rows
  let σ := fun n : ℕ => n + N
  have hσ : StrictMono σ := fun _ _ h => Nat.add_lt_add_right h N
  choose V bound rep using fun n => late (σ n) (Nat.le_add_left _ _)
  obtain ⟨χ,hχ,W,conv⟩ := MixedSobolev.common_subsequence (fun _ : Unit => e)
    (fun _ => V) (fun _ => D) (fun _ => bound)
  let G := @formGauge e (twoHoleKappa Z e) (M.charge T.p.1)
  have cG : Continuous G := by unfold G formGauge; fun_prop
  have read (n : ℕ) := CFinalGDRetained.scalar_lift_read T target (j := φ (σ n)) (L := L)
    (u := fun w => G w * MixedSobolev.representative (V n) w) i (X (σ n))
    ⟨(cG.mul (MixedSobolev.representative_continuous (V n))).continuousOn,rep n⟩
  refine ⟨σ ∘ χ,hσ.comp hχ,W (),?_⟩
  filter_upwards [ae_all_iff.mpr read] with z hz
  let w := theoremJ_radialMap e target z
  exact (((conv ()).2.1 (MixedSobolev.kernel w)).const_mul (G w)).congr'
    (Eventually.of_forall fun n => hz (χ n))

end CFinalGDRetained
end ThermalCrystals.Ground
