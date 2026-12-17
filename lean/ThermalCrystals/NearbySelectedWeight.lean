import ThermalCrystals.NearbyGroundConcentration
import ThermalCrystals.NearbyWeightedSobolev

/-! Weighted Sobolev estimates for the same strictly positive canonical Γ orbital
of each finite-grid inverse. Both integrals use normalized primitive-cell Haar measure. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- The weighted Sobolev inequality with exponent 9/8, using finite real
integrals on both sides for every real Fourier H¹ test. -/
def GroundWeightedSobolev (L : Lattice) (u : Cell → ℝ) (C : ℝ) : Prop :=
  ∀ (z : Cell → ℝ) (hz : MemH1 (fun x => (z x : ℂ))),
    Integrable (fun x => u x ^ 2 * |z x|^(9/4:ℝ)) μcell ∧
    Integrable (fun x => u x ^ 2 * Nearby.gradientEnergy L hz x) μcell ∧
    (∫ x, u x ^ 2 * |z x|^(9/4:ℝ) ∂μcell)^(8/9:ℝ) ≤
      C * ∫ x, u x ^ 2 * Nearby.gradientEnergy L hz x ∂μcell

/-- Uniform ground floor, weight norm and weighted Sobolev constant for a class
of inverse potentials, with one common choice of normalized ground for all tests. -/
def SelectedGroundWeightEstimates (L : Lattice) (β m M K p : ℝ) (P : (Cell → ℝ) → Prop) : Prop :=
  ∃ d > (0:ℝ), ∃ W > (0:ℝ), ∃ C > (0:ℝ),
    ∀ ρ lap : Cell → ℝ, IsLaplacian L ρ lap → (∀ x, m ≤ ρ x ∧ ρ x ≤ M) →
    eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
    ∀ {G}, 0 < G → ∀ v, P v → ∀ R : GridFDRep L β 0 v ρ G, ∃ i₀ u,
      IsCanonicalGridGround R i₀ u ∧ (∀ᵐ x ∂μcell, d ≤ u x) ∧
      MemLp (fun x => u x ^ 2) (ENNReal.ofReal (8/5:ℝ)) μcell ∧
      eLpNorm (fun x => u x ^ 2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W ∧
      GroundWeightedSobolev L u C

theorem selected_ground_weight_of_strict (L : Lattice) {β m M K p : ℝ} (hβ : 0 < β)
    {P : (Cell → ℝ) → Prop} (H : StrictGridGroundEstimates L β m M K p P) :
    SelectedGroundWeightEstimates L β m M K p P := by
  obtain ⟨d,hd,A,h⟩ := strict_ground_nearby_Lp L hβ H
  let W := max A 1
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hS := Nearby.gradientSobolevConst_pos L
  refine ⟨d,hd,W,hW,W^(8/9:ℝ)*Nearby.gradientSobolevConst L/d^2,by positivity,?_⟩
  intro ρ lap hΔ hρ hK G hG v hv R
  obtain ⟨i₀,u,hu,hfloor,hmem,hn⟩ := h ρ lap hΔ hρ hK hG v hv R
  have hbound : eLpNorm (fun x => u x ^ 2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W := by
    rw [← ofReal_lpNorm hmem]
    exact ENNReal.ofReal_le_ofReal (hn.trans (le_max_left _ _))
  refine ⟨i₀,u,hu,hfloor,hmem,hbound,?_⟩
  have hfloor₂ := hfloor.mono fun x hx => pow_le_pow_left₀ hd.le hx 2
  have htop := canonicalGround_memLp_top R hG (.of_forall fun x => (hρ x).2) hu
  have htop₂ : MemLp (fun x => u x ^ 2) ∞ μcell := by
    simpa only [pow_two, Pi.mul_def] using (htop.mul htop : MemLp (u * u) ∞ μcell)
  intro z hz
  have hfinite := Nearby.weighted_gradientEnergy_integrable L hz htop₂
  exact ⟨(Nearby.weighted_sobolev L (sq_pos_of_pos hd) hW.le hfloor₂ hbound hz).1,hfinite,
    Nearby.weighted_sobolev_of_integrable L (sq_pos_of_pos hd) hW.le hfloor₂ hbound hz hfinite⟩

end ThermalCrystals.GridMinimizer
