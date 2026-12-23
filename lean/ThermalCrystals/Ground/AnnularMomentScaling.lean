module

public import ThermalCrystals.Ground.TwoBallPairing
public import ThermalCrystals.Ground.AnnularMomentRadialDerivative

/-!
# Changes of variables for two radii

The inner product of two moments at the radii `r` and `s`, written as integrals over the balls of
these radii, and the weak equation `ΔF = 2 (H - E₀) F` for real test functions.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate Laplacian

namespace ThermalCrystals.Ground

open Interacting Spectator ColumnChart


/-- The change of variables for the inner product of moments at two radii. -/
theorem inner_dilate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (m : ℕ) (F T : Phys → H) (ψ χ : Phys → ℝ) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) :
    ⟪((s ^ m)⁻¹ : ℝ) • ∫ x, ψ x • F (s • x),
        r • (r ^ (1 - (m : ℤ)) • ∫ x, χ x • T (r • x))⟫_ℂ =
      (((s ^ m)⁻¹ * (r * r ^ (1 - (m : ℤ))) * ((s ^ 3)⁻¹ * (r ^ 3)⁻¹) : ℝ) : ℂ) *
        ⟪∫ x, ((ψ (s⁻¹ • x) : ℝ) : ℂ) • F x, ∫ x, ((χ (r⁻¹ • x) : ℝ) : ℂ) • T x⟫_ℂ := by
  rw [integral_dilate ψ F hs, integral_dilate χ T hr]
  simp only [smul_smul]
  have e1 : ∫ x, ((ψ (s⁻¹ • x) : ℝ) : ℂ) • F x = ∫ x, ψ (s⁻¹ • x) • F x := by
    simp only [Complex.coe_smul]
  have e2 : ∫ x, ((χ (r⁻¹ • x) : ℝ) : ℂ) • T x = ∫ x, χ (r⁻¹ • x) • T x := by
    simp only [Complex.coe_smul]
  rw [e1, e2, ← Complex.coe_smul ((s ^ m)⁻¹ * (s ^ 3)⁻¹),
    ← Complex.coe_smul (r * (r ^ (1 - (m : ℤ)) * (r ^ 3)⁻¹)), inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  push_cast
  ring

/-- The weak equation `ΔF = 2 (H - E₀) F` for real test functions in a ball about `c`. -/
theorem weak_equation_real {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (R : ℝ) (b : Fin 3 → ℝ)
    (hball : ball c R ⊆ hardyChartRegion (Λ.supercell l hl) b) :
    ∀ Φ : Phys → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ ball (0 : Phys) R →
      (∫ x, Δ Φ x • E.chartColumn c x) =
        ∫ x, Φ x • ((2 : ℂ) • (Λ.supercell l hl).lift E.stressColumn (c + x)) := by
  intro Φ hΦ hc hs
  let φ : Phys → ℂ := fun x => ((Φ x : ℝ) : ℂ)
  have hφ : IsTest φ := ⟨Complex.ofRealCLM.contDiff.comp hΦ, hc.comp_left (g := fun y : ℝ => (y : ℂ)) Complex.ofReal_zero⟩
  have hφs : tsupport φ ⊆ ball 0 R :=
    (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) (by simp) Φ).trans hs
  obtain ⟨-, hΔ⟩ := chart_weak_equation E c R b hball φ hφ hφs
  have hlap : ∀ x, Δ φ x = ((Δ Φ x : ℝ) : ℂ) := fun x => by
    have h2' : ContDiff ℝ 2 Φ := hΦ.of_le (by simp)
    have := h2'.contDiffAt (x := x)
    have h2 := this.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    exact h2
  have e1 : (∫ x, Δ φ x • E.chartColumn c x) = ∫ x, Δ Φ x • E.chartColumn c x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hlap, Complex.coe_smul]
    rfl
  have e2 : ∫ x, Φ x • ((2 : ℂ) • (Λ.supercell l hl).lift E.stressColumn (c + x)) =
      (2 : ℂ) • ∫ x, φ x • (Λ.supercell l hl).lift E.stressColumn (c + x) := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [φ, Complex.coe_smul]
    rw [smul_comm]
    rfl
  rw [← e1, e2]
  exact hΔ

end ThermalCrystals.Ground
