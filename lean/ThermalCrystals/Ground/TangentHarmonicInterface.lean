import ThermalCrystals.Ground.CrossRadiusStatements
import ThermalCrystals.Ground.HarmonicTangent

/-!
# Interface with the scalar harmonic-tangent package

The
definitions are those of `ThermalCrystals.Ground.HarmonicTangent`; they are
re-exported here under the namespace the Tii modules use, and `khtPackage`
discharges the package from the ported harmonic-tangent theorems.
-/

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace
open scoped Laplacian ContDiff ENNReal InnerProductSpace Convolution

namespace ThermalCrystals.Ground.KHTInterface

export ThermalCrystals.Ground.HarmonicTangent
  (Space IsTest Mollifier pairForm IsTangentForm TangentData tangentKernel)

structure KHTPackage : Prop where
  exists_tangent_limit : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}, TangentData F ℓ →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Λ : (Space → ℂ) → (Space → ℂ) → ℂ, IsTangentForm Λ ∧
      ∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h))
  tangentKernel_spec : ∀ {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}, IsTangentForm Λ →
    (∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0) → ∀ θ : Mollifier,
    let Γ := tangentKernel θ Λ
    Continuous (fun p : Space × Space => Γ p.1 p.2) ∧
    (∀ ξ ζ, Γ ζ ξ = starRingEnd ℂ (Γ ξ ζ)) ∧
    (∀ (n : ℕ) (c : Fin n → ℂ) (ξ : Fin n → Space),
      0 ≤ (∑ a, ∑ b, c a * starRingEnd ℂ (c b) * Γ (ξ a) (ξ b)).re ∧
      (∑ a, ∑ b, c a * starRingEnd ℂ (c b) * Γ (ξ a) (ξ b)).im = 0) ∧
    (∀ (θ' : Mollifier) (δ : ℝ), 0 < δ → ∀ ξ ζ,
      Λ (fun x => (θ'.scaled δ (x - ξ) : ℂ)) (fun x => (θ'.scaled δ (x - ζ) : ℂ)) = Γ ξ ζ) ∧
    (∀ (θ' : Mollifier) (δ : ℝ), 0 < δ → ∀ ξ ζ,
      Γ ξ ζ = ∫ x, (θ'.scaled δ (x - ξ) : ℂ) * Γ x ζ) ∧
    (∀ φ h, IsTest φ → IsTest h → Λ φ h = ∫ ξ, ∫ ζ, φ ξ * starRingEnd ℂ (h ζ) * Γ ξ ζ)
  tangentKernel_gauss : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}, TangentData F ℓ →
    ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}, IsTangentForm Λ →
    (∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h))) →
    (∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0) → ∀ θ : Mollifier,
    ∀ b > (0 : ℝ), ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) * (tangentKernel θ Λ ξ ξ).re =
      b ^ (3 + 2 * ℓ)
  scalar_harmonic_tangent : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}, TangentData F ℓ →
    ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}, IsTangentForm Λ →
    (∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h))) →
    (∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0) → ∀ θ : Mollifier,
    ∃ m : ℕ, ℓ = m ∧
      (∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
        ∀ ξ, tangentKernel θ Λ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p) ∧
      (∀ ζ, HarmonicOnNhd (fun ξ => tangentKernel θ Λ ξ ζ) Set.univ) ∧
      (∀ (s : ℝ) ξ ζ, tangentKernel θ Λ (s • ξ) (s • ζ) = (s ^ (2 * m) : ℂ) * tangentKernel θ Λ ξ ζ) ∧
      ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) * (tangentKernel θ Λ ξ ξ).re = 1

/-- The harmonic-tangent package, from the ported `HarmonicTangent` theorems. -/
theorem khtPackage : KHTPackage where
  exists_tangent_limit := ThermalCrystals.Ground.HarmonicTangent.exists_tangent_limit
  tangentKernel_spec := ThermalCrystals.Ground.HarmonicTangent.tangentKernel_spec
  tangentKernel_gauss := ThermalCrystals.Ground.HarmonicTangent.tangentKernel_gauss
  scalar_harmonic_tangent := ThermalCrystals.Ground.HarmonicTangent.scalar_harmonic_tangent

end ThermalCrystals.Ground.KHTInterface
