import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticRows
import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputChart
import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputSlot

/-! Regularized payments on all thirteen kinetic columns, for any
one conormal word. The supplied graphs are those used by the row
identities. Injectivity identifies them with the paid graphs. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {K F Q V : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "H" => Lp K 2 μ

def physicalOutputCap (E₀ E₁ C : ℝ) : ℝ :=
  max E₀ (max (5 * E₁) (5 * (5 * (C+1) + 1)))

private theorem output_enlarge {A : AngularEnergyFibre H Q 3}
    {J : H →L[ℂ] H} {χ : ℝ → ℝ} {u : Lp H 2 μ} {k : ℕ} {a c d : ℝ}
    (paid : PhysicalOutputSections A J χ u k a c) (bound : c ≤ d) :
    PhysicalOutputSections A J χ u k a d := by
  intro δ hd small
  obtain ⟨D, hu, hj, hc, he⟩ := paid δ hd small
  exact ⟨D, hu, hj, hc, he.trans bound⟩

theorem physical_output_words (G : AngularChartDomain F Q H 3)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (B : H →L[ℂ] H)
    (U : Lp F 2 μ) (Z : Fin 3 → Lp F 2 μ)
    {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ) (step : ℕ → ℝ)
    {k m₀ : ℕ} {ε E₀ E₁ C : ℝ} (slot : (ConormalStage.weighted k).slot ≤ m₀+2)
    (root : PhysicalOutputSections G.fibre (J 0).value (χ 0) (G.kinetic.compLp U)
      k (angularExponent k ε) E₀)
    (first : ∀ i, PhysicalOutputSections G.fibre (J 0).value (χ 0) ((G.dy i).compLp U)
      k (angularExponent k ε) (5 * E₁))
    (pair : ∀ i, PhysicalPairedSections G J χ B U i mη step m₀ ε E₁ C)
    (read : ∀ i, ∀ᵐ x ∂μ, (G.kinetic.compLp (Z i)) x =
      χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp U) x))
    (ev : V →L[ℂ] K) (r s price : ℝ)
    (liftSlot : ∀ u, PhysicalOutputSections G.fibre (J 0).value (χ 0) u
        k (angularExponent k ε) (physicalOutputCap E₀ E₁ C) →
      PhysicalStatementSlot ev ((J 0).value.compLp (angularTail k u)) r s (angularExponent k ε) price) :
    ∀ w : List (Fin 3), w.length ≤ 2 →
      PhysicalStatementSlot ev (physicalKineticWord G (J 0).value B k U Z w)
        r s (angularExponent k ε) price := by
  have h₀ : E₀ ≤ physicalOutputCap E₀ E₁ C := le_max_left _ _
  have h₁ : 5 * E₁ ≤ physicalOutputCap E₀ E₁ C := by
    unfold physicalOutputCap
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 5 * (5 * (C+1) + 1) ≤ physicalOutputCap E₀ E₁ C := by
    unfold physicalOutputCap
    exact (le_max_right _ _).trans (le_max_right _ _)
  intro w hw
  cases w with
  | nil => exact liftSlot _ (output_enlarge root h₀)
  | cons j u =>
    cases u with
    | nil => exact liftSlot _ (output_enlarge (first j) h₁)
    | cons i v =>
      cases v with
      | nil =>
        obtain ⟨P, _, got, sections⟩ := pair i
        have same : P = Z i := by
          apply Lp.ext
          filter_upwards [got, read i, G.kinetic.coeFn_compLp P, G.kinetic.coeFn_compLp (Z i)]
            with x hp hz ep ez
          apply (G.embed_inj.comp G.spec_inj : Function.Injective G.kinetic)
          change G.kinetic (P x) = G.kinetic (Z i x)
          rw [← ep, ← ez, hp, hz]
        subst P
        have paid : PhysicalOutputSections G.fibre (J 0).value (χ 0) (B.compLp ((G.dy j).compLp (Z i)))
            k (angularExponent k ε) (5 * (5 * (C+1) + 1)) :=
          fun δ hd small => (sections j δ hd small (.weighted k) slot).2.2.2
        exact liftSlot _ (output_enlarge paid h₂)
      | cons _ _ => simp only [List.length_cons] at hw; omega

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
