import ThermalCrystals.Ground.HarmonicTangent.Representation

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

theorem tangentKernel_spec {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0) (θ : Mollifier) :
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
    (∀ φ h, IsTest φ → IsTest h → Λ φ h = ∫ ξ, ∫ ζ, φ ξ * starRingEnd ℂ (h ζ) * Γ ξ ζ) := by
  dsimp only
  refine ⟨tangentKernel_continuous hΛ θ, tangentKernel_herm hΛ θ,
    tangentKernel_pos hΛ θ, ?_, ?_, ?_⟩
  · intro θ' δ hδ ξ ζ
    exact tangentKernel_scaled_test hΛ harm θ θ' hδ ξ ζ
  · intro θ' δ hδ ξ ζ
    exact tangentKernel_mean_value hΛ harm θ θ' hδ ξ ζ
  · intro φ h hφ hh
    exact tangentKernel_representation hΛ harm θ θ zero_lt_one hφ hh

end ThermalCrystals.Ground.HarmonicTangent
