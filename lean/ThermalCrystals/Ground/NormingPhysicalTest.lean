import ThermalCrystals.Ground.NormingExteriorForm
import ThermalCrystals.Ground.NormingPhysicalSupport

/-! # Joint support of the wave tests for the physical exterior form -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary SpectatorSymbol

/-- Two distinct physical centres determine a uniform shift and, in every sufficiently
large supercell, a Hilbert realization of the frozen form. For this single realization
both wave tests vanish wherever either the inner spectator hole or the upper joint
count and field threshold is reached. The time interval includes its upper endpoint. -/
theorem exists_physical_normingWave_support {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys}
    (hne : c≠R) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r₁ r₂ a : ℝ) (ha : 0<a) :
    ∃ d > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ C ≥ (0:ℝ), ∃ l₀ : ℕ,
      ∀ l (hl : 1≤l), l₀≤l → ∀ (Γ : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
        (green : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
      let S := Λ.supercell l hl
      let X := greenProjection S c
      let Y := greenProjection S R
      ∃ Q : Γ.NormingExteriorForm hN green X Y (δ/(l:ℝ)) C,
      ∀ {O V : Set Phys}, IsCompact O → IsCompact V → O ⊆ closedBall c r₁ → V ⊆ closedBall R r₂ →
      ∀ {I J : Phys → Phys}, ContDiffOn ℝ 1 I O → ContDiffOn ℝ 1 J V →
      ∀ K τ : ℝ, 1≤K → 0<τ → τ≤Real.sqrt 2*d →
      let energy := fun p : ColumnIndex' n =>
        (twoHoleCountMajorant l X Y (fun i => (p.2.2.2 i).1))^2 +
        (patchAmplitude S Γ.cell.green η I J O V (fun i => (p.2.2.2 i).1))^2
      ∀ v : ColumnSpace' S n,
        (∀ᵐ p ∂columnMeasure' S n, v p≠0 → twoHoleSymbol X Y (2*(a/(l:ℝ))) n p=1 ∧ energy p≤2*K^2) →
        ∀ᵐ p ∂columnMeasure' S n, (twoHoleSymbol X Y (a/(l:ℝ)) n p=0 ∨ 8*K^2≤energy p) →
          normingWavePower Q.evaluation τ 0 v p=0 ∧ normingWavePower Q.evaluation τ 1 v p=0 := by
  obtain ⟨d,hd,l₁,support⟩ := normingWavePower_physical_support Λ η hη r₁ r₂ a ha
  obtain ⟨δ₀,hδ₀,form⟩ := exists_physical_normingExteriorForm M hne
  refine ⟨d,hd,δ₀,hδ₀,?_⟩
  intro δ hδ small
  obtain ⟨C,hC,l₂,forms⟩ := form δ hδ small
  refine ⟨C,hC,max l₁ l₂,?_⟩
  intro l hl large Γ n hN green S X Y
  obtain ⟨Q⟩ := forms l hl ((le_max_right ..).trans large) Γ hN green
  refine ⟨Q,?_⟩
  intro O V hO hV Oc VR I J hI hJ K τ hK hτ reach
  exact support ((le_max_left ..).trans large) Γ hN green c R hO hV Oc VR hI hJ
    K τ (δ/(l:ℝ)) C hK hτ reach Q.evaluation Q.contractive Q.mem_domain_iff Q.represents

end ThermalCrystals.Ground
