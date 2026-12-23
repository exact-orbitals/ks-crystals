module

public import ThermalCrystals.ForceBalanceElementaryBounds
public import ThermalCrystals.FoldedDensityWeights
public import ThermalCrystals.StateMixture

/-! # The Fourier amplitudes of a mixture

The amplitudes are indexed by the eigenstate, the tagged electron, the spins and the frequencies.
The frequency of the tagged electron can be shifted by the frequencies of functions on the
primitive cell. The squares of the amplitudes sum to the number of electrons per primitive cell.
-/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl
local notation "Mode" => Fin 3 → ℤ
/-- The eigenstate, the tagged electron, the spins and the frequencies of all electrons. -/
abbrev TaggedCoefficientIndex (count : ℕ) := ℕ × Fin count × (SectorSpin count × SectorFreq count)

/-- The shift of the frequency of the tagged electron by `l m`. -/
def taggedFrequencyShift (l : ℕ) {count : ℕ} (m : Mode) :
    TaggedCoefficientIndex count ≃ TaggedCoefficientIndex count where
  toFun := fun ⟨t,i,s,n⟩ => (t,i,s,n+Pi.single i (l • m))
  invFun := fun ⟨t,i,s,n⟩ => (t,i,s,n-Pi.single i (l • m))
  left_inv := by rintro ⟨t,i,s,n⟩; simp
  right_inv := by rintro ⟨t,i,s,n⟩; simp

/-- The integer quotient by `l` of the frequency of the tagged electron. -/
def tagBlock (l : ℕ) {count : ℕ} (a : TaggedCoefficientIndex count) : Mode :=
  tagQuotient l (a.2.2.2 a.2.1)

theorem tagBlock_shift {count : ℕ} {l : ℕ} (hl : 1 ≤ l) (m : Mode) (a : TaggedCoefficientIndex count) :
    tagBlock l (taggedFrequencyShift l m a) = tagBlock l a + m := by
  rcases a with ⟨t,i,s,n⟩
  simp only [tagBlock,taggedFrequencyShift,Equiv.coe_fn_mk,Pi.add_apply,Pi.single_eq_same]
  exact tagQuotient_shift hl _ _

/-- The weight divided by the number `l³` of primitive cells. -/
def StateMixture.foldedWeight (B : StateMixture M β l hl) (t : ℕ) : ℝ :=
  ((l:ℝ)^3)⁻¹ * B.weight t

theorem StateMixture.foldedWeight_nonneg (B : StateMixture M β l hl) (t : ℕ) : 0 ≤ B.foldedWeight t :=
  mul_nonneg (by positivity) (B.weight_nonneg _)

/-- The Fourier coefficient of the eigenfunction, times the square root of the weight. -/
def StateMixture.tagFourierAmplitude (B : StateMixture M β l hl) (a : TaggedCoefficientIndex N) : ℂ :=
  (Real.sqrt (B.foldedWeight a.1):ℂ) * sectorCoeff S (B.ψ a.1) a.2.2.1 a.2.2.2

theorem StateMixture.tagFourierAmplitude_sq (B : StateMixture M β l hl) (t : ℕ) (i : Fin N)
    (p : SectorSpin N × SectorFreq N) :
    ‖B.tagFourierAmplitude (t,i,p)‖^2 =
      B.foldedWeight t * ‖sectorCoeff S (B.ψ t) p.1 p.2‖^2 := by
  simp only [StateMixture.tagFourierAmplitude,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (B.foldedWeight_nonneg t)]

/-- The squares of the amplitudes sum to the number `q` of electrons per primitive cell. -/
theorem StateMixture.tagFourierAmplitude_mass (B : StateMixture M β l hl) :
    HasSum (fun a : TaggedCoefficientIndex N => ‖B.tagFourierAmplitude a‖^2) (M.q:ℝ) := by
  let z (a : TaggedCoefficientIndex N) := ‖B.tagFourierAmplitude a‖^2
  have one (t : ℕ) (i : Fin N) : HasSum (fun p => z (t,i,p)) (B.foldedWeight t) := by
    simpa only [z,B.tagFourierAmplitude_sq,B.ortho.norm_eq_one t,one_pow,mul_one] using
      (hasSum_norm_sectorCoeff_sq S (B.ψ t)).mul_left (B.foldedWeight t)
  have tags (t : ℕ) : HasSum (fun a : Fin N × (SectorSpin N × SectorFreq N) => z (t,a))
      ((N:ℝ)*B.foldedWeight t) := by
    have ss := (summable_prod_of_nonneg (f:=fun a : Fin N × _ => z (t,a)) (fun _ => sq_nonneg _)).mpr
      ⟨fun i => (one t i).summable,(hasSum_fintype _).summable⟩
    apply ss.hasSum_iff.mpr
    rw [ss.tsum_prod' fun i => (one t i).summable,tsum_fintype]
    simp only [(one t _).tsum_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  have full : HasSum (fun t => (N:ℝ)*B.foldedWeight t) (M.q:ℝ) := by
    have h := B.weight_sum.mul_left (M.q:ℝ)
    rw [mul_one] at h
    apply h.congr_fun
    intro t
    dsimp only [StateMixture.foldedWeight]
    field_simp [show (l:ℝ) ≠ 0 by positivity]
  have ss := (summable_prod_of_nonneg (f:=z) (fun a => sq_nonneg _)).mpr
    ⟨fun t => (tags t).summable,by simpa only [(tags _).tsum_eq] using full.summable⟩
  apply ss.hasSum_iff.mpr
  rw [ss.tsum_prod' fun t => (tags t).summable]
  simpa only [(tags _).tsum_eq] using full.tsum_eq

end ThermalCrystals.Interacting
