import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputWords
import ThermalCrystals.Ground.TwoHoleTailPhysicalSourceGrid

/-! Choose the three localized first graphs once per conormal word.
All angular orders use them in the same order as the derivative rows. -/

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

def PhysicalOutputFamily (G : AngularChartDomain F Q H 3)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (B : H →L[ℂ] H)
    (col : List ConormalGenerator → Lp F 2 μ) (j₀ m₀ : ℕ)
    (ev : V →L[ℂ] K) (r s ε price : ℝ) : Prop :=
  ∃ Z : List ConormalGenerator → Fin 3 → Lp F 2 μ,
    (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ i, ∀ᵐ x ∂μ,
      (G.kinetic.compLp (Z σ i)) x = χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (col σ)) x)) ∧
    ∀ k ≤ m₀ + 1, ∀ σ : List ConormalGenerator, σ.length ≤ j₀ →
      ∀ w : List (Fin 3), w.length ≤ 2 →
        PhysicalStatementSlot ev (physicalKineticWord G (J 0).value B k (col σ) (Z σ) w)
          r s (angularExponent k ε) price

theorem physical_output_family (G : AngularChartDomain F Q H 3)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (B : H →L[ℂ] H)
    (col : List ConormalGenerator → Lp F 2 μ)
    (S : Phys → F →L[ℂ] F) {η : Phys → ℝ}
    (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ) (step : ℕ → ℝ)
    {m₀ j₀ : ℕ} {ε E₀ E₁ C : ℝ} (hε : 0 < ε) (he : ε < 1/4)
    (lower : PhysicalLowerSections G (J 0) (χ 0) col S step j₀ m₀ ε E₀ E₁)
    (pair : ∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ i,
      PhysicalPairedSections G J χ B (col σ) i mη step m₀ ε E₁ C)
    (close : ∀ U k a, 0 ≤ a → PhysicalOutputPayments G (J 0) (χ 0) U S step k a E₀ E₁ →
      PhysicalOutputSections G.fibre (J 0).value (χ 0) (G.kinetic.compLp U) k a E₀ ∧
      ∀ i, PhysicalOutputSections G.fibre (J 0).value (χ 0) ((G.dy i).compLp U) k a (5 * E₁))
    (ev : V →L[ℂ] K) (r s price : ℝ)
    (liftSlot : ∀ k a u, PhysicalOutputSections G.fibre (J 0).value (χ 0) u k a
        (physicalOutputCap E₀ E₁ C) →
      PhysicalStatementSlot ev ((J 0).value.compLp (angularTail k u)) r s a price) :
    PhysicalOutputFamily G J χ B col j₀ m₀ ev r s ε price := by
  classical
  let Z := fun (σ : List ConormalGenerator) (i : Fin 3) =>
    if legal : σ.length ≤ j₀ then (pair σ legal i).choose else 0
  have read (σ : List ConormalGenerator) (legal : σ.length ≤ j₀) (i : Fin 3) :
      ∀ᵐ x ∂μ, (G.kinetic.compLp (Z σ i)) x =
        χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (col σ)) x) := by
    unfold Z
    rw [dif_pos legal]
    exact (pair σ legal i).choose_spec.2.1
  refine ⟨Z, read, ?_⟩
  intro k hk σ legal
  have slot : (ConormalStage.weighted k).slot ≤ m₀+2 := by
    simp only [ConormalStage.slot]
    omega
  have ha : 0 ≤ angularExponent k ε := (stage_hyps (.weighted k) hε he).1
  obtain ⟨root, first⟩ := close (col σ) k _ ha
    (fun δ hd small => lower δ hd small σ (.weighted k) legal slot)
  exact physical_output_words G J χ B (col σ) (Z σ) mη step slot root first
    (pair σ legal) (read σ legal) ev r s price (liftSlot k _)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
