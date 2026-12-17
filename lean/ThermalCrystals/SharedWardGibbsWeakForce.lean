import ThermalCrystals.SharedWardSpectatorCancellation
import ThermalCrystals.SharedWardFourierTest
import ThermalCrystals.SharedWardGradientPair
import ThermalCrystals.PhysicalBoundary

/-! # Testing the distributional derivative of the actual Ewald potential

The force is read by integration by parts on the product of a Fourier test
and the squared Gibbs eigenfunction. Each resulting term is an L² pairing.
-/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Physical potential times the eigenfunction, as an L² equivalence class. -/
def GibbsCell.wardCoulombKet (B : GibbsCell M β l hl) (n : ℕ) : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3) :=
  (B.levels.energy n : ℂ) • B.ψ n - sectorKinOp _ (B.ψ n) (B.graph n)

theorem GibbsCell.wardCoulombKet_ae (B : GibbsCell M β l hl) (n : ℕ) :
    ⇑(B.wardCoulombKet n) =ᵐ[fermionConfigMeasure (Λ.supercell l hl) _] fun x =>
      (coulomb M l hl B.green x : ℂ) * B.ψ n x := by
  let T := sectorKinOp (Λ.supercell l hl) (B.ψ n) (B.graph n)
  filter_upwards [Lp.coeFn_sub ((B.levels.energy n : ℂ) • B.ψ n) T,
    Lp.coeFn_smul (B.levels.energy n : ℂ) (B.ψ n), B.eigen n] with x hd hs he
  change (((B.levels.energy n:ℂ) • B.ψ n - T) x) = _
  rw [hd,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul]
  change T x + _ = _ at he
  linear_combination -he

/-- The ordinary integral representation of the signed force against a Fourier
test, using the weak Cartesian derivative on the test times the density. -/
theorem GibbsCell.weak_force_readout (B : GibbsCell M β l hl) (n : ℕ) (i : Fin (M.q*l^3))
    (j : Fin 3) (k : Fin 3 → ℤ) :
    let S := Λ.supercell l hl
    let u := B.ψ n
    let D := WardPilot.first S u i j
    let V := fun x => (coulomb M l hl B.green x : ℂ)
    let f := fun x => V x * tagMode i k x *
      (I * (S.momentum 0 k j : ℂ) * (conj (u x)*u x) + conj (D x)*u x + conj (u x)*D x)
    Integrable f (fermionConfigMeasure S _) ∧
      testedCommutatorSlope S i j k u (B.wardCoulombKet n) = -(∫ x, f x ∂fermionConfigMeasure S _) := by
  exact scalar_force_readout _ i j k _ _ (B.graph n).memH1 _ (B.wardCoulombKet_ae n)

/-- Per eigenstate the signed kinetic commutator and the signed Coulomb
commutator cancel. This form uses only the physical eigen-equation and applies
to every spin sector in the definition of the canonical family. -/
theorem GibbsCell.weak_ward_commutator (B : GibbsCell M β l hl) (n : ℕ) (i : Fin (M.q*l^3))
    (j : Fin 3) (k : Fin 3 → ℤ) :
    let S := Λ.supercell l hl
    let u := B.ψ n
    let T := sectorKinOp S u (B.graph n)
    testedCommutatorSlope S i j k u T + testedCommutatorSlope S i j k u (B.wardCoulombKet n) = 0 := by
  intro S u T
  let Q := B.wardCoulombKet n
  let E := (B.levels.energy n : ℂ)
  let U t := sectorTranslate S (sectorAxis i j t)
  let G := tagModeKet S i (-k)
  have gate : G Q = E • G u - G T := by
    apply Lp.ext
    filter_upwards [tagModeKet_ae S i (-k) Q,tagModeKet_ae S i (-k) u,tagModeKet_ae S i (-k) T,
      Lp.coeFn_sub (E • G u) (G T),Lp.coeFn_smul E (G u),Lp.coeFn_sub (E • u) T,
      Lp.coeFn_smul E u] with x hQ hu ht hs hm hqs hqm
    change tagModeKet S i (-k) Q x = _
    rw [hQ,hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,
      show G u x = tagMode i (-k) x*u x from hu,show G T x = tagMode i (-k) x*T x from ht]
    change tagMode i (-k) x * ((E • u-T) x) = _
    rw [hqs,Pi.sub_apply,hqm,Pi.smul_apply,smul_eq_mul]
    ring
  let K (W : SpaceSpinL2 S (M.q*l^3)) t := inner ℂ (G u) (U t W) - inner ℂ (G W) (U t u)
  have D (W : SpaceSpinL2 S (M.q*l^3)) : HasDerivAt (K W) (testedCommutatorSlope S i j k u W) 0 :=
    tested_kinetic_deriv S i j k u W (B.graph n).memH1
  have zero : K T + K Q = fun _ => 0 := by
    funext t
    change (inner ℂ (G u) (U t T) - inner ℂ (G T) (U t u)) +
      (inner ℂ (G u) (U t Q) - inner ℂ (G Q) (U t u)) = 0
    rw [gate,show Q = E • u-T from rfl,map_sub,map_smul,inner_sub_right,inner_smul_right,
      inner_sub_left,inner_smul_left,show conj E = E from Complex.conj_ofReal _]
    abel
  have hd := (D T).add (D Q)
  rw [zero] at hd
  exact hd.unique (hasDerivAt_const (0:ℝ) (0:ℂ))

/-- Finite-volume signed Ward equation against a Fourier test on one physical
tag. The force side is an ordinary integral of the full Ewald multiplier
and the derivative of the tested density. -/
theorem GibbsCell.weak_ward_readout (B : GibbsCell M β l hl) (n : ℕ) (i : Fin (M.q*l^3))
    (j : Fin 3) (k : Fin 3 → ℤ) :
    let S := Λ.supercell l hl
    let u := B.ψ n
    let D := WardPilot.first S u i j
    testedCommutatorSlope S i j k u (sectorKinOp S u (B.graph n)) =
      ∫ x, (coulomb M l hl B.green x : ℂ) * tagMode i k x *
      (I * (S.momentum 0 k j : ℂ) * (conj (u x)*u x) + conj (D x)*u x + conj (u x)*D x)
        ∂fermionConfigMeasure S _ := by
  have h := B.weak_ward_commutator n i j k
  simp only at h
  rw [(B.weak_force_readout n i j k).2] at h
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)

end ThermalCrystals.PhysicalBoundary
