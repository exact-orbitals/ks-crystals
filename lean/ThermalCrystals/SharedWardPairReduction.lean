import ThermalCrystals.SharedWardPhysicalPassage
import ThermalCrystals.SharedWardBareNuclearFold
import ThermalCrystals.SharedWardSpectatorCancellation
import ThermalCrystals.SharedWardMultiplierTrace

/-! # Reduction of the electronic force to the electron–electron pair force

Items (b) of the Ward passage. On every occupied column of the actual Gibbs
cell the bare nuclear part of the configuration Coulomb energy is, tag by tag,
the folded primitive nuclear multiplier (`bare_nuclear_fold`). For the moving
tag it cancels the positive nuclear row exactly; for every other tag it is a
spectator multiplier with zero weak force (`spectator_force_zero`). The
multiplication domain of each one-body Coulomb piece comes from the measured
density ceiling (`folded_complex_multiplier_column`) and the domain of the full
Coulomb energy from the eigen equation. What is left is the Ward row of the
electron–electron pair energy alone. -/
noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- The electron–electron part of the configuration Coulomb energy, every
unordered pair once, in the same orientation as `coulomb`. -/
def electronPairEnergy {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (G : Cell → ℝ)
    (x : Fin (M.q * l ^ 3) → Cell × Fin 2) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1)

/-- Item (b) proper: the Ward rows of the electron–electron pair energy of the
actual Gibbs columns, summed over the canonical levels, are minus the physical
Fourier coefficients of a strong `L^(3/2)` force with a size-independent bound. -/
def UniformPairForce (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    ∃ electronic : Fin 3 → Cell → ℂ, (∀ j, MemLp (electronic j) p₀ μcell) ∧
      (∑ j, lpNorm (electronic j) p₀ μcell) ≤ K ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j, HasSum (fun t =>
        B.wardLevelRow m j t (fun _ => electronPairEnergy M l B.green))
          (-((Λ.vol:ℂ) * coeff (electronic j) m))

/-- The Ward integrand of a real multiplier is integrable as soon as the
multiplier acts on the column in `L²`. -/
theorem ward_row_integrable {S : Lattice} {n : ℕ} (u D : SpaceSpinL2 S n)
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

/-- Plain tag projection is quasi measure preserving into the reduced cell. -/
theorem tag_qmp {T : Lattice} {n : ℕ} (i : Fin n) :
    QuasiMeasurePreserving (fun x : SectorConfig n => (x i).1) (fermionConfigMeasure T n) μcell := by
  have one : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure T) (cellMeasure T) :=
    Measure.quasiMeasurePreserving_fst
  exact (one.mono_right Measure.smul_absolutelyContinuous).comp
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => spaceSpinMeasure T) i)

variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl

/-- On the configuration space the full Coulomb energy is the pair energy minus,
for every tag, the folded primitive nuclear potential. -/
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

/-- The full Coulomb energy acts on every Gibbs column in `L²`, by the eigen equation. -/
theorem GibbsCell.coulomb_column (B : GibbsCell M β l hl) (t : ℕ) :
    MemLp (fun x => (coulomb M l hl B.green x : ℂ) * B.ψ t x) 2 (fermionConfigMeasure S N) := by
  have rhs : MemLp (fun x => (B.levels.energy t : ℂ) * B.ψ t x - sectorKinOp _ (B.ψ t) (B.graph t) x) 2
      (fermionConfigMeasure S N) := ((Lp.memLp (B.ψ t)).const_mul _).sub (Lp.memLp _)
  apply rhs.ae_eq
  filter_upwards [B.eigen t] with x hx
  rw [← hx]
  ring

/-- Ward integrand of a real multiplier on one tag of one column. -/
private def rowIntegrand (u : SpaceSpinL2 S N) (a : ℂ) (k : Fin 3 → ℤ) (j : Fin 3) (i : Fin N)
    (W : SectorConfig N → ℝ) (x : SectorConfig N) : ℂ :=
  (W x:ℂ)*tagMode i k x*(a*(conj (u x)*u x) + conj (WardPilot.first S u i j x)*u x +
    conj (u x)*WardPilot.first S u i j x)

/-- **Per-level reduction.** On each Gibbs column, the Ward row of the full
Coulomb energy plus the row of the positive folded nuclear multiplier equals
the Ward row of the electron–electron pair energy. -/
theorem GibbsCell.ward_row_pair_reduction (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {G : Cell → ℝ} (hG : IsPeriodicGreen L G)
    (hG2 : MemLp G 2 μcell) (m : Fin 3 → ℤ) (j : Fin 3) (t : ℕ) :
    B.wardLevelRow m j t (fun _ => coulomb M l hl B.green) +
      B.wardLevelRow m j t (fun i x => nuclear L M G (l • (x i).1)) =
    B.wardLevelRow m j t (fun _ => electronPairEnergy M l B.green) := by
  classical
  let μ := fermionConfigMeasure S N
  let u := B.ψ t
  let k := l • (-m)
  let a := I*(L.momentum 0 (-m) j:ℂ)
  let V := nuclear L M G
  have hV : MemLp (fun y => (V y : ℂ)) 2 μcell := (nuclear_l2 L M hG2).ofReal
  let W (i' : Fin N) (x : SectorConfig N) : ℝ := V (l • (x i').1)
  have hW (i' : Fin N) : MemLp (fun x => (W i' x : ℂ) * u x) 2 μ :=
    B.folded_complex_multiplier_column cap hV t i'
  have hC := B.coulomb_column t
  let F (i : Fin N) (Z : SectorConfig N → ℝ) := rowIntegrand u a k j i Z
  have intW (i i' : Fin N) : Integrable (F i (W i')) μ :=
    ward_row_integrable u _ (W i') (hW i') i k a
  have intC (i : Fin N) : Integrable (F i (coulomb M l hl B.green)) μ :=
    ward_row_integrable u _ _ hC i k a
  have split := B.coulomb_ae_split hG
  have each (i : Fin N) : (∫ x, F i (electronPairEnergy M l B.green) x ∂μ) =
      (∫ x, F i (coulomb M l hl B.green) x ∂μ) + ∑ i', ∫ x, F i (W i') x ∂μ := by
    rw [← integral_finsetSum _ (fun i' _ => intW i i'), ← integral_add (intC i)
      (integrable_finsetSum _ fun i' _ => intW i i')]
    apply integral_congr_ae
    filter_upwards [split] with x hx
    simp only [F, rowIntegrand, hx]
    simp only [W, V, Finset.sum_mul, add_mul]
  have mom : ((L.supercell l hl).momentum 0 k j : ℂ) = (L.momentum 0 (-m) j : ℂ) := by
    rw [show k = l • (-m) from rfl, folded_tag_momentum L l hl (-m)]
  have spect (i i' : Fin N) (ne : i' ≠ i) : (∫ x, F i (W i') x ∂μ) = 0 := by
    have hu : sectorMemH1 S u := (B.graph t).memH1
    have rep := B.foldedTestColumn_ae cap hV t i'
    have z := spectator_force_zero S i j k u (B.foldedTestColumn cap hV t i') hu (W i') rep
      (fun s => ae_of_all _ fun x => by
        simp only [W, sectorDisplace, sectorAxis, Pi.single_eq_of_ne ne, toCoord]
        congr 2
        ext c
        have z0 : (fun c => WithLp.ofLp (0:Phys) c) = (0 : Fin 3 → ℝ) := by ext; simp
        rw [z0, Matrix.mulVec_zero]
        simp [toCell])
    dsimp only at z
    rw [mom] at z
    exact z
  have diag (i : Fin N) : (∑ i', ∫ x, F i (W i') x ∂μ) = ∫ x, F i (W i) x ∂μ :=
    Finset.sum_eq_single i (fun i' _ ne => spect i i' ne) (by simp)
  simp only [GibbsCell.wardLevelRow]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e := each i
  rw [diag] at e
  exact e.symm

/-- A density ceiling turns the uniform pair force into the uniform electronic
force for every periodic Green function, with the same bound. -/
theorem GibbsCell.electronic_force_of_pair (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {G : Cell → ℝ} (hG : IsPeriodicGreen L G)
    (hG2 : MemLp G 2 μcell) (m : Fin 3 → ℤ) (j : Fin 3) {c : ℂ}
    (pair : HasSum (fun t => B.wardLevelRow m j t (fun _ => electronPairEnergy M l B.green)) c) :
    HasSum (fun t => B.wardLevelRow m j t (fun _ => coulomb M l hl B.green) +
      B.wardLevelRow m j t (fun i x => nuclear L M G (l • (x i).1))) c :=
  pair.congr_fun fun t => B.ward_row_pair_reduction cap hG hG2 m j t

end ThermalCrystals.PhysicalBoundary

namespace ThermalCrystals.PhysicalBoundary
open SharedWard
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- **Item (b) reduced to the pair force.** The intensive tagged Hessian gives
the density ceiling; with it the full electronic force for the bare nuclear
multiplier of every periodic Green function is the electron–electron pair force. -/
theorem uniformElectronicForce_of_pairForce {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hessian : UniformTaggedHessian Λ M β) (pair : UniformPairForce Λ M β) :
    ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
      UniformElectronicForce Λ M β (nuclear Λ M G) := by
  intro G hG hG2
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨K,hK⟩ := pair
  obtain ⟨U,_,reg⟩ := folded_density_of_intensive_hessian Λ M H
  refine ⟨K, (hH.and hK).mono fun l h hl B => ?_⟩
  obtain ⟨summ,bd⟩ := h.1 hl B
  obtain ⟨D,_,ae,bound,_⟩ := reg B summ bd
  have cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U :=
    ae.mono fun x hx => hx ▸ (le_abs_self _).trans (bound x)
  obtain ⟨E,hE,hEK,rows⟩ := h.2 hl B
  exact ⟨E,hE,hEK,fun m hm j => B.electronic_force_of_pair cap hG hG2 m j (rows m hm j)⟩

end ThermalCrystals.PhysicalBoundary
