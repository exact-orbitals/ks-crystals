module

public import ThermalCrystals.Ground.SecondTraceBound
public import ThermalCrystals.Ground.MaskedTraceNearNucleus

/-! # The trace of the second tag near a nucleus as a Fourier series -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set Topology
namespace ThermalCrystals.Ground
open Interacting Transport

/-- Near a nucleus the trace of the second tag is everywhere the sum of the Fourier series of the
masked trace, and almost everywhere the masked trace with one spectator chosen as the second tag.
-/
theorem secondTrace_eq_near_nucleus
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p : (_ : M.Site) × (Fin 3 → ℤ))
    {ρ Z σ ζ δ r : ℝ} (hc : OneHoleCentre M c ρ Z)
    (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hδ : 0 < δ) (hσδ : 64 * σ ^ 2 ≤ 40 * δ ^ 2)
    (hr : 0 < r) (hρ : 2 * r ≤ ρ) (hcut : 2 * r ≤ oneHolePhysRadius Λ σ) (d : ℕ) :
    ∃ L : ℕ, ∀ l (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3) (i : Fin (2*d+1)) {b : ℝ},
      let S := Λ.supercell l hl
      let R := crystalNucleus M p
      let hn := GroundCell.spectators_eq_succ (M := M) (l := l) hN
      let z := oneHoleMaskedTrace E c Z σ d i
      let A := E.twoHoleSmoothMask c R δ
      let u := fun y : Phys => A (spectatorPointValue (UnitAddTorus.mFourierCoeff
        (fun θ => (nuclearChartCutoff S hr R θ : ℂ) • holdOneMoreL2 S hn z θ))
        (reducePosition S (R + y)))
      b ≤ 3 * r / 2 → ‖toCoordCLM S‖ * b < 1 / 2 → ‖toCoordCLM S‖ * b < δ / (l : ℝ) →
      (∀ y : Phys, ‖y‖ < b →
        holeFactor (reducePosition S c) (σ / (l : ℝ)) (reducePosition S (R + y)) = 1) →
      (∀ y ∈ ball (0 : Phys) b, E.twoHoleSecondTrace hN c R Z ζ δ d i y = u y) ∧
      Continuous u ∧
      (E.twoHoleSecondTrace hN c R Z ζ δ d i =ᵐ[volume.restrict (ball 0 b)]
        fun y => selectionMap S hn A z (reducePosition S (R + y))) := by
  obtain ⟨L₁, trace⟩ := secondTrace_of_oneHoleJet M c (crystalNucleus M p)
    hc hσ hζ hδ hσδ d
  obtain ⟨L₂, coeff⟩ := summable_maskedTrace_coeff_near_nucleus M c hc hσ hr hρ hcut d
  obtain ⟨L₃, chart⟩ := chartFits_supercell Λ r
  refine ⟨max L₁ (max L₂ L₃), ?_⟩
  intro l hl late E hN i b S R hn z A u hb hfit hcell hh
  obtain ⟨l₁, l₂₃⟩ := max_le_iff.mp late
  obtain ⟨l₂, l₃⟩ := max_le_iff.mp l₂₃
  obtain ⟨hu, hg, hc'⟩ := selected_eq_fourier_sum_near_nucleus S hn hr R z A (chart l hl l₃)
    (coeff l hl l₂ E hn i p) hb hfit ζ
  have eq := trace l hl l₁ E hN i hfit hcell hh u hu hg
  refine ⟨eq, hc', ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,hu] with y hy heq
  exact (eq y hy).trans heq.symm

end ThermalCrystals.Ground
