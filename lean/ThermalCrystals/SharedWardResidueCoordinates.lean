import ThermalCrystals.Defs

/-! Exact disjoint Fourier coordinates for primitive translations. The
residue labels retain every spin, spectator, band, and kinetic weight. -/
noncomputable section
namespace ThermalCrystals.SharedWard
local notation "Mode" => Fin 3 → ℤ

/-- Coordinates of the primitive translation orbits. The origin in each
orbit is characterized by vanishing block frequency. -/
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

end ThermalCrystals.SharedWard
