import ThermalCrystals.SharedWardFoldedSobolev
import ThermalCrystals.SharedWardResidueCoordinates

/-! A folded signed-square trace, expressed in the original many-body Fourier
indices, has strong cubic density from first-order tagged kinetic control. -/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.SharedWard
local notation "Mode" => Fin 3 → ℤ

theorem folded_orbit_cubic :
    ∃ C > (0:ℝ), ∀ {I : Type*} [Countable I] (block : I → Mode) (shift : Mode → I → I)
    (zero : ∀ i, shift 0 i = i)
    (add : ∀ p q i, shift p (shift q i) = shift (p+q) i)
    (step : ∀ p i, block (shift p i) = block i+p) (a : I → ℂ) (D : Cell → ℂ) (hD : Integrable D μcell),
      let E := fun i => (1+∑ j,(block i j:ℝ)^2)*‖a i‖^2
      Summable E →
      (∀ k : Mode, HasSum (fun i => conj (a (shift k i))*a i) (coeff D (-k))) →
      MemLp D 3 μcell ∧ lpNorm D 3 μcell ≤ C*∑' i, E i := by
  obtain ⟨C,Cpos,all⟩ := folded_square_cubic
  refine ⟨C,Cpos,?_⟩
  intro I _ block shift zero add step a D hD E hs raw
  let R := {i : I // block i=0}
  let e := residueEquiv block shift zero add step
  let f (r : R) (n : Mode) := a (shift n r.val)
  have he (p : R×Mode) : E (e p) = (1+∑ j,(p.2 j:ℝ)^2)*‖f p.1 p.2‖^2 := by
    change (1+∑ j,(block (shift p.2 p.1.val) j:ℝ)^2)*_ = _
    rw [step,p.1.property,zero_add]
    rfl
  have summ := e.summable_iff.mpr hs
  change Summable (fun p => E (e p)) at summ
  simp_rw [he] at summ
  have read (k : Mode) : HasSum (fun p : R×Mode => conj (f p.1 (p.2+k))*f p.1 p.2) (coeff D (-k)) := by
    apply (e.hasSum_iff.mpr (raw k)).congr_fun
    intro p
    change conj (a (shift (p.2+k) p.1.val))*a (shift p.2 p.1.val) = conj (a (shift k (shift p.2 p.1.val)))*a (shift p.2 p.1.val)
    rw [add,add_comm k]
  obtain ⟨mem,bd⟩ := all f D hD summ read
  refine ⟨mem,?_⟩
  rw [← e.tsum_eq E]
  exact bd.trans_eq (congrArg (C*·) (tsum_congr fun p => (he p).symm))

end ThermalCrystals.SharedWard
