import ThermalCrystals.Ground.PhysicalModeRadialMultiplier
import ThermalCrystals.Ground.PhysicalLiftedCuspLocalData

/-! # Project a signed source identity on the same squared tests -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem firstLift_cut_mode_ae (u : Column 3 F) (d : ℕ) (t : Fin (2*d+1))
    (κ : ℝ) (χ : Cutoff (2*d+3)) :
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)),
      cuspSourceColumn κ χ (jetColumn (normalizedRealMode d t u)) X =
        cuspGauge κ X • (χ X • (‖X‖⁻¹^d • realModeCoefficient ⟨d,t⟩ u ‖X‖)) := by
  let p := jetColumn (normalizedRealMode d t u)
  have gauge : ⇑(cuspSourceColumn κ χ p) =ᵐ[volume] fun x => cuspGauge κ x • cutColumn χ p x :=
    MemLp.coeFn_toLp _
  have base : ⇑p =ᵐ[volume] normalizedRealMode d t u := jetColumn_ae (realMode_form_mass d t u).1
  filter_upwards [gauge, cutColumn_ae χ p, base] with X g e h
  exact g.trans (by rw [e,h,normalizedRealMode])

/-- A local signed identity before angular projection suffices for every
normalized harmonic. The common exceptional set works for every form test. -/
theorem firstLift_project_signed (I : F →L[ℝ] H) (A : F →L[ℝ] F)
    (s : Column 3 F) (g : Column 3 H) {r : ℝ}
    (rep : ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) r → ∀ f : F,
      inner ℝ (s x) (A (A f)) = inner ℝ (g x) (I (A (A f))))
    (d : ℕ) (t : Fin (2*d+1)) (κ : ℝ) (χ : Cutoff (2*d+3)) :
    ∀ᵐ X ∂volume, X ∈ ball (0 : PartialWaveSpace d) r → ∀ f : F,
      inner ℝ (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d t s)) X) (A (A f)) =
      inner ℝ (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d t g)) X) (I (A (A f))) := by
  let L := A.comp A
  let R := I.comp L
  let k : SphIdx := ⟨d,t⟩
  have eq : ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) r →
      L.adjoint.compLpL 2 volume s x = R.adjoint.compLpL 2 volume g x := by
    filter_upwards [rep, L.adjoint.coeFn_compLpL s, R.adjoint.coeFn_compLpL g] with x h a b hx
    rw [a,b]
    apply ext_inner_right ℝ
    intro f
    rw [L.adjoint_inner_left, R.adjoint_inner_left]
    exact h hx f
  have radial : ∀ᵐ ρ ∂volume.restrict (Ioi (0 : ℝ)), ρ < r →
      L.adjoint (realModeCoefficient k s ρ) = R.adjoint (realModeCoefficient k g ρ) := by
    filter_upwards [ae_sphere_of_ae eq, ae_restrict_mem measurableSet_Ioi,
      realModeCoefficient_map L.adjoint k s, realModeCoefficient_map R.adjoint k g] with ρ h pos hs hg low
    rw [← hs, ← hg, realModeCoefficient, realModeCoefficient]
    apply integral_congr_ae
    filter_upwards [h] with ω hω
    have hn : ‖ρ • (ω : Phys)‖ = ρ := by simp [norm_smul, abs_of_pos (show 0 < ρ from pos)]
    rw [hω (by simpa [mem_ball, hn] using low)]
  filter_upwards [ae_lifted_radius d radial, firstLift_cut_mode_ae s d t κ χ,
    firstLift_cut_mode_ae g d t κ χ] with X row hs hg hx f
  have hpair := congrArg (fun v : F => inner ℝ v f) (row (mem_ball_zero_iff.mp hx))
  change inner ℝ (L.adjoint _) f = inner ℝ (R.adjoint _) f at hpair
  rw [L.adjoint_inner_left, R.adjoint_inner_left] at hpair
  rw [hs,hg]
  simp only [real_inner_smul_left]
  exact congrArg (fun a : ℝ => cuspGauge κ X * (χ X * (‖X‖⁻¹^d * a))) hpair

end ThermalCrystals.Ground.LiftRegularity
