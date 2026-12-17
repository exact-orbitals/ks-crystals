import ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedRows
import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputFamily

/-! The joint read and the weak row share the very same kinetic
column c σ w. The proof opens the selected output family once and
uses its own localized graph read on both sides of each edge. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {K F A V : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "H" => Lp K 2 μ

def PhysicalProjectedFamily (G : AngularChartDomain F A H 3)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (B : H →L[ℂ] H)
    (col : List ConormalGenerator → Lp F 2 μ) (j₀ m₀ : ℕ)
    (ev : V →L[ℂ] K) (r s ε price : ℝ) : Prop :=
  ∃ Z : List ConormalGenerator → Fin 3 → Lp F 2 μ,
    (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ i, ∀ᵐ x ∂μ,
      (G.kinetic.compLp (Z σ i)) x = χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (col σ)) x)) ∧
    ∀ k ≤ m₀ + 1,
      let c := fun σ => physicalKineticWord G (J 0).value B k (col σ) (Z σ)
      (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ w : List (Fin 3), w.length ≤ 2 →
        PhysicalStatementSlot ev (c σ w) r s (angularExponent k ε) price) ∧
      ∀ (σ : List ConormalGenerator) (X : ConormalGenerator) (w : List (Fin 3)),
        σ.length < j₀ → w.length ≤ 2 →
        X.WeakDerivativeOn (ball (0:Phys) r \ {0}) (c σ w) (c (X :: σ) w)

theorem physical_projected_family (G : AngularChartDomain F A H 3)
    {top : ℕ} {b t : ℝ} (p₀ : PhysicalPairScales top b t) (rows : PhysicalProjectedRows G p₀)
    {Ncol j₀ m₀ : ℕ} (Cr : ConormalChartColumns G.kinetic Ncol) (room : j₀ < Ncol)
    (J : ℕ → G.Mask) (B : H →L[ℂ] H)
    {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    {ev : V →L[ℂ] K} {r s ε E₁ C price : ℝ} (core : r ≤ t/(2*((top:ℝ)+2)))
    (paired : ∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ axis,
      PhysicalPairedSections G J p₀.χ B (Cr.column σ) axis mη p₀.step m₀ ε E₁ C)
    (output : PhysicalOutputFamily G J p₀.χ B Cr.column j₀ m₀ ev r s ε price) :
    PhysicalProjectedFamily G J p₀.χ B Cr.column j₀ m₀ ev r s ε price := by
  obtain ⟨Z, read, slots⟩ := output
  refine ⟨Z, read, ?_⟩
  intro k hk c
  exact ⟨slots k hk, rows Cr room J B mη paired Z read k r core⟩

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
