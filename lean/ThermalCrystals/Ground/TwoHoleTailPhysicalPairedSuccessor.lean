import ThermalCrystals.Ground.TwoHoleTailPhysicalLiteralPaired

/-! Pass an x-successor through the second kinetic limit on the
output plateau. The two wider graphs may be extracted independently.
Only the fixed output gate is used on their limiting columns. -/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section localTest

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem plateau_test {Ω : Set Phys} {u v : Lp H 2 μ}
    (same : ∀ᵐ x ∂μ, x ∈ Ω → u x = v x) (φ : Phys → ℝ) (inside : tsupport φ ⊆ Ω) :
    (∫ x, φ x • u x) = ∫ x, φ x • v x := by
  apply integral_congr_ae
  filter_upwards [same] with x hx
  by_cases h : φ x = 0
  · rw [h, zero_smul, zero_smul]
  · rw [hx (inside (subset_tsupport _ h))]

private theorem plateau_successor {Ω : Set Phys} {u v z w : Lp H 2 μ} {X : ConormalGenerator}
    (same : ∀ᵐ x ∂μ, x ∈ Ω → u x = z x) (afterStep : ∀ᵐ x ∂μ, x ∈ Ω → v x = w x)
    (raw : X.WeakDerivativeOn Ω z w) : X.WeakDerivativeOn Ω u v := by
  intro φ sm cp inside
  have step : (∫ x, X.adjointTest φ x • z x) = -∫ x, φ x • w x := raw φ sm cp inside
  exact (plateau_test same _ ((X.adjointTest_support φ).trans inside)).trans
    (step.trans (congrArg Neg.neg (plateau_test afterStep φ inside).symm))

private theorem gate_on_plateau (J : H →L[ℂ] H) (χ : ℝ → ℝ) (R : ℝ)
    (core : ∀ r ≤ R, χ r = 1) {u v : Lp H 2 μ}
    (agree : ∀ᵐ x ∂μ, χ ‖x‖ • J (u x) = χ ‖x‖ • J (v x)) :
    ∀ᵐ x ∂μ, x ∈ ball (0:Phys) R → J.compLp v x = J.compLp u x := by
  filter_upwards [agree, J.coeFn_compLp v, J.coeFn_compLp u] with x hx hv hu inside
  rw [core _ (mem_ball_zero_iff.mp inside).le, one_smul, one_smul] at hx
  rw [hv, hu, hx]

/-- A different bounded second operator is permitted at every step.
Its norm never enters the passage to the limit. -/
theorem physical_paired_successor_limit (J : H →L[ℂ] H) (χ : ℝ → ℝ) (R : ℝ)
    (core : ∀ r ≤ R, χ r = 1) {X : ConormalGenerator} {u v : Lp H 2 μ}
    (raw : X.WeakDerivativeOn (ball (0:Phys) R) u v) (L : ℕ → H →L[ℂ] H)
    {a b : ℕ → Lp H 2 μ} {z w : Lp H 2 μ} (wa : WeakTo a z) (wb : WeakTo b w)
    (ha : ∀ n, ∀ᵐ x ∂μ, χ ‖x‖ • J (((L n).compLp u) x) = χ ‖x‖ • J (a n x))
    (hb : ∀ n, ∀ᵐ x ∂μ, χ ‖x‖ • J (((L n).compLp v) x) = χ ‖x‖ • J (b n x)) :
    X.WeakDerivativeOn (ball (0:Phys) R) (J.compLp z) (J.compLp w) := by
  refine physical_successor_weak_limit (wa.map (J.compLpL 2 μ)) (wb.map (J.compLpL 2 μ)) ?_
  intro n
  exact plateau_successor (gate_on_plateau J χ R core (ha n)) (gate_on_plateau J χ R core (hb n))
    (physical_successor_comp J (physical_successor_comp (L n) raw))

end localTest

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H₀" => Lp K 2 μ

/-- Recover the convergent sequence for the graph retained by the
statement readout. Its kinetic identity determines the graph uniquely. -/
theorem physical_paired_sequence (G : AngularChartDomain F Q H₀ 3)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (B : H₀ →L[ℂ] H₀)
    (U V : Lp F 2 μ) (i j : Fin 3) {η : Phys → ℝ}
    (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ) (step : ℕ → ℝ)
    {m₀ : ℕ} {ε E₁ C : ℝ}
    (paid : PhysicalPairedSections G J χ B U i mη step m₀ ε E₁ C)
    (read : ∀ᵐ x ∂μ, (G.kinetic.compLp V) x = χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp U) x)) :
    let s := fun n => B.compLp ((yQuot j (step n)).compLp (G.kinetic.compLp V))
    WeakTo s (B.compLp ((G.dy j).compLp V)) ∧
    ∀ n, ∀ᵐ x ∂μ, χ 0 ‖x‖ • (J 0).value
      (((physicalAxisOp (K := K) mη step j n).compLp ((G.dy i).compLp U)) x) =
        χ 0 ‖x‖ • (J 0).value (s n x) := by
  intro s
  obtain ⟨Z, _, got, sections⟩ := paid
  have eq : Z = V := by
    apply Lp.ext
    filter_upwards [got, read, G.kinetic.coeFn_compLp Z, G.kinetic.coeFn_compLp V]
      with x hz hv ez ev
    apply (G.embed_inj.comp G.spec_inj)
    change G.kinetic (Z x) = G.kinetic (V x)
    rw [← ez, ← ev, hz, hv]
  subst Z
  have atBase := sections j 1 zero_lt_one le_rfl .base (by simp [ConormalStage.slot])
  exact ⟨atBase.1, atBase.2.1⟩

end ThermalCrystals.Ground.ColumnEngine
