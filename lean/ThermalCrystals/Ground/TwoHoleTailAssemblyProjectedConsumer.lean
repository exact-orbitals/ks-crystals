import ThermalCrystals.Ground.TwoHoleTailAssemblyProjectedChain
import ThermalCrystals.Ground.TwoHoleTailAssemblyProjectedBounds

/-!
# Assemble the projected slots into the T1/T2 plateau interface

The kinetic column, both joint representatives, and the paid bound are
fixed before the angular regularizer. Their native root and local y-jet
identities are inputs on those representatives. No physical producer or
T3 construction is used.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "volX" => (volume : Measure Phys)
local notation "volXY" => (volume : Measure (Phys × Phys))

private theorem projected_shell_price {a price C t γ : ℝ} (ht : 0 < t)
    (hC : (4 * 2^(2*a)) * price ≤ C^2) :
    ENNReal.ofReal (4 * 2^(2*a) * t^(2*γ)) * ENNReal.ofReal price ≤
      ENNReal.ofReal ((C * t^γ)^2) := by
  let q := t^γ
  have hpow : t^(2*γ) = q^2 := by
    rw [mul_comm (2 : ℝ) γ, Real.rpow_mul ht.le]
    exact Real.rpow_natCast q 2
  have h0 : 0 ≤ 4 * 2^(2*a) * t^(2*γ) := by positivity
  rw [← ENNReal.ofReal_mul h0, hpow]
  apply ENNReal.ofReal_le_ofReal
  calc
    4 * 2^(2*a) * q^2 * price = (4 * 2^(2*a)) * price * q^2 := by ring
    _ ≤ C^2 * q^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg q)
    _ = (C * t^γ)^2 := by dsimp only [q]; ring

/-- The abstract projected kinetic and form data fill the existing
plateau interface. The numerical comparisons only choose a common
constant for the finite set of angular degrees. -/
theorem tailPlateauT12_of_projected_family {K Q : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (evaluation : Q →L[ℂ] K) (root : ℕ → ℕ → ℝ → ℝ → Phys × Phys → K)
    (m₀ j₀ : ℕ) (qmax ε r s price C : ℝ) (hε : 0 < ε) (hsmall : ε < 1/4)
    (hC : ∀ k : ℕ, k ≤ m₀+1 →
      price ≤ C^2 ∧ (4 * 2^(2 * angularExponent k ε)) * price ≤ C^2)
    (family : ∀ (k : ℕ), k ≤ m₀+1 → ∀ (i : ℕ), i ≤ 4 →
      ∀ (p q : ℝ), 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ qmax →
      ∃ (c : List ConormalGenerator → List (Fin 3) → Lp (Lp K 2 volX) 2 volX)
        (u : List ConormalGenerator → List (Fin 3) → Phys × Phys → K)
        (v : List ConormalGenerator → List (Fin 3) → Phys × Phys → Q),
        (∀ᵐ z ∂volXY, z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → u [] [] z = root k i p q z) ∧
        (∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 →
          MemLp (u σ w) 2 volXY ∧ MemLp (v σ w) 2 volXY) ∧
        (∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 →
          ∀ᵐ x ∂volX, (fun y => c σ w x y) =ᵐ[volX] fun y => u σ w (x,y)) ∧
        (∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 →
          ∀ᵐ z ∂volXY, z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → evaluation (v σ w z) = u σ w z) ∧
        (∀ (σ : List ConormalGenerator) (V : ConormalGenerator) (w : List (Fin 3)), σ.length < j₀ → w.length ≤ 2 →
          V.WeakDerivativeOn (ball (0 : Phys) r \ {0}) (c σ w) (c (V :: σ) w)) ∧
        (∀ (σ : List ConormalGenerator), σ.length ≤ j₀ → ∀ᵐ x ∂((volume : Measure Phys).restrict (ball 0 r)),
          IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (fun w y => u σ w (x,y))) ∧
        ∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 → ∀ n : ℕ,
          (∫⁻ z in ball (0 : Phys) r ×ˢ ball (0 : Phys) s,
            ENNReal.ofReal ((angularWeight (angularExponent k ε) (1 / ((n : ℝ)+1)) ‖z.1‖)^2 *
              (‖u σ w z‖^2 / ‖z.1‖^2 + ‖v σ w z‖^2))) ≤ ENNReal.ofReal price) :
    TailPlateauT12 evaluation root m₀ j₀ qmax ε r s C := by
  intro k hk i hi p q hp hp₂ hq hq₂
  obtain ⟨c, u, v, hbase, hmem, hread, heval, hrow, hjet, hpaid⟩ :=
    family k hk i hi p q hp hp₂ hq hq₂
  have ha : 0 ≤ angularExponent k ε := by
    unfold angularExponent
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have slot (σ : List ConormalGenerator) (w : List (Fin 3))
      (hσ : σ.length ≤ j₀) (hw : w.length ≤ 2) :=
    projected_slot_T12_of_regularized r s k ε ha (u σ w) (v σ w)
      ((hmem σ w hσ hw).1.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ))
      ((hmem σ w hσ hw).2.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ))
      (hpaid σ w hσ hw)
  have chain := projected_rows_word_chain r s j₀ c u
    (fun σ w hσ hw => (hmem σ w hσ hw).1) hread hrow
  refine ⟨u, v, hbase, heval, chain, hjet, hmem, ?_, ?_⟩
  · intro w hw
    exact (slot [] w (Nat.zero_le _) hw).1.trans (ENNReal.ofReal_le_ofReal (hC k hk).1)
  · intro σ w hσ hw t ht htr
    have hs := (slot σ w hσ hw).2 t ht htr
    rw [show 2 * (k : ℝ) - 2 * ε = 2 * ((k : ℝ) - ε) by ring] at hs
    exact hs.trans (projected_shell_price (a := angularExponent k ε)
      (γ := (k : ℝ) - ε) ht (hC k hk).2)

end ThermalCrystals.Ground.ColumnEngine
