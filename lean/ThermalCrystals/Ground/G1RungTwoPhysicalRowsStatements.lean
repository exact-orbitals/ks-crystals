import ThermalCrystals.Ground.G1PhysicalT2BandStatements

/-! # The actual conditional 2B (`twoHole_conormal_tail_2B_statement`) inputs for unit-weight G1 at depth two -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine

/-- The open physical annulus used by the frozen T2 estimates. -/
def g1RungTwoAnnulus (t : ℝ) : Set Phys := {x | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}

/-- A single input atom, with its original T2 conormal and receiver
representatives. The final degree-`k` atom is the whole unsubtracted tail,
not the degree-`k` band. -/
structure G1RungTwoRawRows {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (h : Phys × Phys → K) (j₀ d : ℕ) (r s ε C : ℝ) where
  row : List ConormalGenerator → List (Fin 3) → Phys × Phys → K
  base : ∀ᵐ z ∂(volume : Measure (Phys × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
    row [] [] z = h z
  receiver : ∀ σ, σ.length ≤ j₀ → ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
    IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (fun w y => row σ w (x,y))
  mass : ∀ σ w, σ.length ≤ j₀ → w.length ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ r / 2 → t ≤ 1 →
    let A := g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s
    MemLp (row σ w) 2 (volume.restrict A) ∧
      t ^ (-(3 : ℝ)) * (∫ z in A, ‖row σ w z‖ ^ 2) ≤ ((2 * C) * t ^ ((d : ℝ) - ε)) ^ 2
  conormal : ∀ (σ : List ConormalGenerator) (w : List (Fin 3)) (V : ConormalGenerator),
    σ.length < j₀ → w.length ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ r / 2 →
    ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
      V.WeakDerivativeOn (g1RungTwoAnnulus t) (fun x => row σ w (x,y)) (fun x => row (V::σ) w (x,y))

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S (M.q * l ^ 3 - 2)

end GroundCell
end ThermalCrystals.Ground
