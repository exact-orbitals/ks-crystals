import ThermalCrystals.Ground.TwoHoleTailYWordStep

/-!
# The row of a y-quotient word column on masked tests (2B.Y)

`yquotient_word_equation` gives the quotient word column a row with three sources. When the base
source of the root vanishes on all chart tests at a test vector `a` and at its reverse shift
`S' a` (the root row is homogeneous at masked tests and at reverse-shifted masked tests), the
transported root source vanishes (`conormalTransportedSource_eq_zero`), and the row at `a` is the
quotient word sources plus the y-sources (`yquotient_word_row`): the row hypothesis of
`ConormalChartColumns.angular_energy_word_step` (y-sources as extra source).
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

omit [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- A source vanishing on every chart test at `a` transports to zero along any word. -/
theorem conormalTransportedSource_eq_zero {U : Set Phys} (S : (Phys → ℝ) → F → ℂ) (a : F)
    (zero : ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → S ψ a = 0)
    (word : List ConormalGenerator) :
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      conormalTransportedSource S word φ a = 0 := by
  induction word with
  | nil => intro φ hs hc hu; exact zero φ hs hc hu
  | cons v w ih =>
    intro φ hs hc hu
    have hc' : HasCompactSupport (v.adjointTest φ) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (v.adjointTest_support φ)
    simp only [conormalTransportedSource]
    rw [ih _ (v.adjointTest_smooth hs) hc' ((v.adjointTest_support φ).trans hu), neg_zero]

/-- **The y-quotient word row at a test vector.** If the base source of the root vanishes on
chart tests at `a` and at `S' a`, the quotient word column satisfies the original row at `a`
with the quotient word sources plus the y-sources. -/
theorem yquotient_word_row {E : F →L[ℂ] H} (inj : Function.Injective E) {N : ℕ} (C : ConormalChartColumns E N)
    {U : Set Phys} {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R) (Z c : ℝ) (Fm : ConormalChartForm F U)
    (S S' : F →L[ℂ] F) (L : H →L[ℂ] H) (hES : ∀ w, E (S w) = L (E w))
    (hk : ∀ a w, ⟪E a, E (S w)⟫_ℂ = ⟪E (S' a), E w⟫_ℂ) (hN : 0 < N)
    (S₀ : (Phys → ℝ) → F → ℂ) (base : TagFormEquation E U Z Fm.val (C.column []) S₀)
    (word : List ConormalGenerator) (legal : word.length ≤ N) (a : F)
    (zero : ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → S₀ ψ a = 0)
    (zero' : ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → S₀ ψ (S' a) = 0)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : tsupport φ ⊆ U) :
    tagFormRow E Z Fm.val ((C.quotient c S L hES).column word) φ a =
      ((conormalWordSources word).map (fun s => (C.quotient c S L hES).term Fm Z s φ a)).sum +
      ((ySources word).map (fun s => C.term (yQuotientChartForm ho Fm c S S') Z s φ a)).sum := by
  have eq := yquotient_word_equation inj C ho ball Z c Fm S S' L hES hk hN S₀ base word legal φ hs hc hu a
  have t0 := conormalTransportedSource_eq_zero (fun φ a => (c : ℂ) • (S₀ φ (S' a) - S₀ φ a)) a
    (fun ψ h1 h2 h3 => by simp only [zero ψ h1 h2 h3, zero' ψ h1 h2 h3, sub_self, smul_zero]) word φ hs hc hu
  have e : tagFormRow E Z Fm.val ((C.quotient c S L hES).column word) φ a =
      conormalTransportedSource (fun φ a => (c : ℂ) • (S₀ φ (S' a) - S₀ φ a)) word φ a +
      ((ySources word).map (fun s => C.term (yQuotientChartForm ho Fm c S S') Z s φ a)).sum +
      ((conormalWordSources word).map (fun s => (C.quotient c S L hES).term Fm Z s φ a)).sum := eq
  rw [e, t0, zero_add, add_comm]

end ThermalCrystals.Ground.ColumnEngine
