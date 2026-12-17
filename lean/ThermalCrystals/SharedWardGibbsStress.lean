import ThermalCrystals.SharedWardFoldMomentum
import ThermalCrystals.SharedWardKineticStress
import ThermalCrystals.SharedWardGibbsWeakForce

/-! # Exact finite Ewald Ward equation on the tagged physical Fourier modes -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

private theorem current_zero (B : GibbsCell M β l hl) (n : ℕ) (i : Fin (M.q*l^3)) (k : Fin 3 → ℤ) :
    let S := Λ.supercell l hl
    let u := B.ψ n
    let T := sectorKinOp S u (B.graph n)
    tagCross S i k u T - tagCross S i k T u = 0 := by
  intro S u T
  rw [sub_eq_zero,tagCross_integral,tagCross_integral]
  apply integral_congr_ae
  filter_upwards [B.eigen n] with x he
  have real : T x = ((B.levels.energy n - coulomb M l hl B.green x : ℝ):ℂ)*u x := by
    change T x + _ = _ at he
    push_cast
    linear_combination he
  rw [real]
  simp only [map_mul,Complex.conj_ofReal]
  ring

/-- The Fourier integral of the weak derivative of the full Ewald potential
equals the signed stress derivative plus the third density derivative. -/
theorem GibbsCell.weak_ward_stress (B : GibbsCell M β l hl) (n : ℕ) (i : Fin (M.q*l^3))
    (j : Fin 3) (k : Fin 3 → ℤ) :
    let S := Λ.supercell l hl
    let u := B.ψ n
    let D := WardPilot.first S u i j
    let q := S.momentum 0 k
    (∫ x, (coulomb M l hl B.green x : ℂ) * tagMode i k x *
      (I * (q j:ℂ) * (conj (u x)*u x) + conj (D x)*u x + conj (u x)*D x)
        ∂fermionConfigMeasure S _) =
      (∑ a : Fin 3, -(I * (q a:ℂ)) * tagStress S i k u j a) -
        (I * (q j:ℂ) * (S.kin 0 k : ℂ) / 2) * tagCross S i k u u := by
  intro S u D q
  rw [← B.weak_ward_readout n i j k]
  have e := centered_kinetic_stress S u (B.graph n) i j k
  simp only at e
  have z := current_zero B n i k
  simp only at z
  rw [z,mul_zero,add_zero] at e
  exact e

/-- Supercell character on a primitive Fourier test, with the physical
primitive argument after folding. -/
theorem folded_tag_mode {N : ℕ} (m : ℕ) (i : Fin N) (k : Fin 3 → ℤ) (x : SectorConfig N) :
    tagMode i (m • k) x = UnitAddTorus.mFourier k (m • (x i).1) := by
  have add (a b : Cell) : UnitAddTorus.mFourier k (a+b) =
      UnitAddTorus.mFourier k a * UnitAddTorus.mFourier k b := by
    simp [UnitAddTorus.mFourier,fourier_apply,AddCircle.toCircle_add,Finset.prod_mul_distrib]
  unfold tagMode
  induction m with
  | zero => simp [UnitAddTorus.mFourier,fourier_apply]
  | succ m ih => rw [succ_nsmul,succ_nsmul,UnitAddTorus.mFourier_add,add,ih]

end ThermalCrystals.PhysicalBoundary
