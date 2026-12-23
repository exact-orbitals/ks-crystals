module

public import ThermalCrystals.ForceBalanceEigenstateTerm
public import ThermalCrystals.ForceBalanceBareNuclearFold
public import ThermalCrystals.ForceBalanceSpectatorCancellation

/-! # The electron–electron pair energy

The Coulomb energy is the electron–electron energy minus the nuclear potential of the unit cell at
every electron. Its product with a Gibbs eigenfunction is in `L²` by the eigenvalue equation, so
its terms in the force balance are integrable. -/

@[expose] public noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance

/-- The electron–electron part of the Coulomb energy, with every pair once. -/
def electronPairEnergy {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (G : Cell → ℝ)
    (x : Fin (M.q * l ^ 3) → Cell × Fin 2) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1)

/-- The term of a function `W` in the force balance is integrable if `W u` is square integrable.
-/
theorem forceTerm_integrable {S : Lattice} {n : ℕ} (u D : SpaceSpinL2 S n)
    (W : SectorConfig n → ℝ) (hW : MemLp (fun x => (W x:ℂ) * u x) 2 (fermionConfigMeasure S n))
    (i : Fin n) (k : Fin 3 → ℤ) (a : ℂ) :
    Integrable (fun x => (W x:ℂ)*tagMode i k x*(a*(conj (u x)*u x) + conj (D x)*u x +
      conj (u x)*D x)) (fermionConfigMeasure S n) := by
  let μ := fermionConfigMeasure S n
  have hu : MemLp (fun x => u x) 2 μ := Lp.memLp u
  have hD : MemLp (fun x => D x) 2 μ := Lp.memLp D
  have hc : MemLp (fun x => a * conj (u x) + conj (D x)) 2 μ := (hu.star.const_mul a).add hD.star
  have i1 : Integrable (fun x => ((W x:ℂ)*u x) * (a*conj (u x) + conj (D x))) μ :=
    hW.integrable_mul hc
  have i2 : Integrable (fun x => conj ((W x:ℂ)*u x) * D x) μ := hW.star.integrable_mul hD
  have sum := (i1.add i2).bdd_mul (c := 1) (tagMode_continuous i k).aestronglyMeasurable
    (ae_of_all _ fun x => by simp [tagMode, norm_mFourier_apply])
  refine sum.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The position of one electron is a quasi measure preserving map to the unit cell. -/
theorem tag_qmp {T : Lattice} {n : ℕ} (i : Fin n) :
    QuasiMeasurePreserving (fun x : SectorConfig n => (x i).1) (fermionConfigMeasure T n) μcell := by
  have one : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure T) (cellMeasure T) :=
    Measure.quasiMeasurePreserving_fst
  exact (one.mono_right Measure.smul_absolutelyContinuous).comp
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => spaceSpinMeasure T) i)

variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl

/-- The electron–electron energy is the Coulomb energy plus the nuclear potential at every
electron. -/
theorem GibbsCell.coulomb_ae_split (B : GibbsCell M β l hl) {G : Cell → ℝ}
    (hG : IsPeriodicGreen L G) :
    ∀ᵐ x ∂fermionConfigMeasure S N, (electronPairEnergy M l B.green x : ℂ) =
      (coulomb M l hl B.green x : ℂ) + ∑ i' : Fin N, (nuclear L M G (l • (x i').1) : ℂ) := by
  classical
  have fold := bare_nuclear_fold M hl B.green_eq hG
  have each (i' : Fin N) := (tag_qmp (T := L.supercell l hl) i').ae_eq_comp fold
  filter_upwards [ae_all_iff.mpr each] with x hx
  have hx' (i' : Fin N) := hx i'
  simp only [Function.comp_apply] at hx'
  simp only [coulomb, electronPairEnergy, ← hx', Complex.ofReal_sub, Complex.ofReal_sum]
  ring

/-- The Coulomb energy times a Gibbs eigenfunction is square integrable. -/
theorem GibbsCell.coulomb_column (B : GibbsCell M β l hl) (t : ℕ) :
    MemLp (fun x => (coulomb M l hl B.green x : ℂ) * B.ψ t x) 2 (fermionConfigMeasure S N) := by
  have rhs : MemLp (fun x => (B.levels.energy t : ℂ) * B.ψ t x - sectorKinOp _ (B.ψ t) (B.graph t) x) 2
      (fermionConfigMeasure S N) := ((Lp.memLp (B.ψ t)).const_mul _).sub (Lp.memLp _)
  apply rhs.ae_eq
  filter_upwards [B.eigen t] with x hx
  rw [← hx]
  ring

end ThermalCrystals.Interacting
