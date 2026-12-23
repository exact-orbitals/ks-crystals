module

public import ThermalCrystals.Defs

/-! # Coordinates on the orbits of the frequency shifts -/

@[expose] public noncomputable section
namespace ThermalCrystals.ForceBalance
local notation "Mode" => Fin 3 → ℤ

/-- The index set of an action of `ℤ³` with a component `block` that is shifted by the action is
the product of the indices with `block = 0` and `ℤ³`. -/
def residueEquiv {I : Type*} (block : I → Mode) (shift : Mode → I → I)
    (zero : ∀ i, shift 0 i = i)
    (add : ∀ p q i, shift p (shift q i) = shift (p+q) i)
    (step : ∀ p i, block (shift p i) = block i+p) :
    {i : I // block i=0} × Mode ≃ I where
  toFun p := shift p.2 p.1.1
  invFun i := (⟨shift (-(block i)) i,by rw [step,add_neg_cancel]⟩,block i)
  left_inv := by
    rintro ⟨⟨i,hi⟩,k⟩
    simp only [step,hi,zero_add,add,neg_add_cancel,zero]
  right_inv i := by
    change shift (block i) (shift (-block i) i) = i
    rw [add,add_neg_cancel,zero]

end ThermalCrystals.ForceBalance
