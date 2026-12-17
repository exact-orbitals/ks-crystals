import ThermalCrystals.Ground.TwoHoleTailReduction

/-! # Physical 2B (`twoHole_conormal_tail_2B_statement`) shell rows for the projected low modes of G1 -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

/-- The degree-`d` term in the actual first-tag angular split. The receiver
cusp gauge is constant on the sphere of the first tag. -/
def g1GaugedBand (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (ζ : ℝ) (d : ℕ)
    (z : Phys × Phys) : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  Real.exp (ζ * ‖z.2‖) • partialWave d (fun x => E.twoHoleChartColumn hN c R (x, z.2)) z.1

end GroundCell

/-- Exact physical T2 readout for a low mode in G1. It takes neighbouring
rows from the same 2B cell, adds the field power that pays the first-tag
multiplier, and reads one padded rung below the G1 output mask. The K
part retains the y-jet, the weak conormal row on each physical shell, and
its normalized shell rate. -/
def g1_physical_T2_band_statement : Prop :=
  ∀ {Λ : Lattice} {M : NeutralMotif Λ}
    {c R : Phys} {Z ζ : ℝ} {m₀ j₀ : ℕ} {q_max ε δ r s r_obs : ℝ}
    {η : NeutralSmear} {ρ C_shift C : ℝ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hN : 2 ≤ M.q * l ^ 3}, TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε δ r s r_obs η ρ C_shift C l hl E hN →
      0 ≤ C → 1 ≤ q_max → ∀ (d : ℕ), d ≤ m₀ → ∀ (i : ℕ), i ≤ 3 → ∀ (w : TwoHoleWeightW1),
    let S := Λ.supercell l hl
    let K := ColumnSpace' S (M.q * l ^ 3 - 2)
    let W := E.twoHoleWeightMul η c R Z ζ (r_obs + ρ) (1 + w.exponents.1) w.exponents.2
    let J := E.twoHoleDepthSmoothMask c R δ (i+1)
    ∃ u : List ConormalGenerator → List (Fin 3) → Phys × Phys → K,
      (∀ᵐ z ∂(volume : Measure (Phys × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
        u [] [] z = J (W (E.g1GaugedBand hN c R ζ d z))) ∧
      (∀ σ, σ.length ≤ j₀ → ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
        IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (fun wy y => u σ wy (x,y))) ∧
      (∀ σ wy, σ.length ≤ j₀ → wy.length ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ r / 2 → t ≤ 1 →
        let A : Set Phys := {x | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}
        MemLp (u σ wy) 2 (volume.restrict (A ×ˢ ball 0 s)) ∧
          t ^ (-(3 : ℝ)) * (∫ z in A ×ˢ ball 0 s, ‖u σ wy z‖ ^ 2) ≤
            ((2 * C) * t ^ ((d : ℝ) - ε)) ^ 2) ∧
      (∀ (σ : List ConormalGenerator) (wy : List (Fin 3)) (V : ConormalGenerator), σ.length < j₀ → wy.length ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ r / 2 →
        let A : Set Phys := {x | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}
        ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
          V.WeakDerivativeOn A (fun x => u σ wy (x,y)) (fun x => u (V::σ) wy (x,y)))

end ThermalCrystals.Ground
