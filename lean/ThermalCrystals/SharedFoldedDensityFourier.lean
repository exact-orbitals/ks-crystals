import ThermalCrystals.SharedWardW3Base
import ThermalCrystals.SharedWardCanonicalBalance
import ThermalCrystals.SharedFoldedDensityWeights

/-! The density matrix coefficient of the *measured* primitive cell. All
occupied energy labels, spin components and Fourier indices remain in one
absolutely summable correlation, including at the zero mode. -/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl
local notation "Mode" => Fin 3 → ℤ
abbrev TaggedCoefficientIndex (count : ℕ) := ℕ × Fin count × (SectorSpin count × SectorFreq count)

def taggedFrequencyShift (l : ℕ) {count : ℕ} (m : Mode) :
    TaggedCoefficientIndex count ≃ TaggedCoefficientIndex count where
  toFun := fun ⟨t,i,s,n⟩ => (t,i,s,n+Pi.single i (l • m))
  invFun := fun ⟨t,i,s,n⟩ => (t,i,s,n-Pi.single i (l • m))
  left_inv := by rintro ⟨t,i,s,n⟩; simp
  right_inv := by rintro ⟨t,i,s,n⟩; simp

def tagBlock (l : ℕ) {count : ℕ} (a : TaggedCoefficientIndex count) : Mode :=
  tagQuotient l (a.2.2.2 a.2.1)

theorem tagBlock_shift {count : ℕ} {l : ℕ} (hl : 1 ≤ l) (m : Mode) (a : TaggedCoefficientIndex count) :
    tagBlock l (taggedFrequencyShift l m a) = tagBlock l a + m := by
  rcases a with ⟨t,i,s,n⟩
  simp only [tagBlock,taggedFrequencyShift,Equiv.coe_fn_mk,Pi.add_apply,Pi.single_eq_same]
  exact tagQuotient_shift hl _ _

def GibbsCell.foldedGibbsWeight (B : GibbsCell M β l hl) (t : ℕ) : ℝ :=
  ((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t

private theorem weight_nn (B : GibbsCell M β l hl) (t : ℕ) : 0 ≤ B.foldedGibbsWeight t :=
  mul_nonneg (by positivity) (canonicalGibbs_pos _ _).le

def GibbsCell.tagFourierAmplitude (B : GibbsCell M β l hl) (a : TaggedCoefficientIndex N) : ℂ :=
  (Real.sqrt (B.foldedGibbsWeight a.1):ℂ) * sectorCoeff S (B.ψ a.1) a.2.2.1 a.2.2.2

theorem GibbsCell.tagFourierAmplitude_sq (B : GibbsCell M β l hl) (t : ℕ) (i : Fin N)
    (p : SectorSpin N × SectorFreq N) :
    ‖B.tagFourierAmplitude (t,i,p)‖^2 =
      B.foldedGibbsWeight t * ‖sectorCoeff S (B.ψ t) p.1 p.2‖^2 := by
  simp only [GibbsCell.tagFourierAmplitude,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (weight_nn B t)]

/-- The sum of squares of all tagged amplitudes is exactly the physical
particle number of the motif. -/
theorem GibbsCell.tagFourierAmplitude_mass (B : GibbsCell M β l hl) :
    HasSum (fun a : TaggedCoefficientIndex N => ‖B.tagFourierAmplitude a‖^2) (M.q:ℝ) := by
  let z (a : TaggedCoefficientIndex N) := ‖B.tagFourierAmplitude a‖^2
  have one (t : ℕ) (i : Fin N) : HasSum (fun p => z (t,i,p)) (B.foldedGibbsWeight t) := by
    simpa only [z,B.tagFourierAmplitude_sq,B.ortho.norm_eq_one t,one_pow,mul_one] using
      (diagonal_mass S (B.ψ t)).mul_left (B.foldedGibbsWeight t)
  have tags (t : ℕ) : HasSum (fun a : Fin N × (SectorSpin N × SectorFreq N) => z (t,a))
      ((N:ℝ)*B.foldedGibbsWeight t) := by
    have ss := (summable_prod_of_nonneg (f:=fun a : Fin N × _ => z (t,a)) (fun _ => sq_nonneg _)).mpr
      ⟨fun i => (one t i).summable,(hasSum_fintype _).summable⟩
    apply ss.hasSum_iff.mpr
    rw [ss.tsum_prod' fun i => (one t i).summable,tsum_fintype]
    simp only [(one t _).tsum_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  have full : HasSum (fun t => (N:ℝ)*B.foldedGibbsWeight t) (M.q:ℝ) := by
    have h := ((canonicalGibbs_summable B.levels).hasSum.mul_left (M.q:ℝ))
    rw [canonicalGibbs_sum_one,mul_one] at h
    apply h.congr_fun
    intro t
    dsimp only [GibbsCell.foldedGibbsWeight]
    push_cast
    field_simp [show (l:ℝ) ≠ 0 by positivity]
  have ss := (summable_prod_of_nonneg (f:=z) (fun a => sq_nonneg _)).mpr
    ⟨fun t => (tags t).summable,by simpa only [(tags _).tsum_eq] using full.summable⟩
  apply ss.hasSum_iff.mpr
  rw [ss.tsum_prod' fun t => (tags t).summable]
  simpa only [(tags _).tsum_eq] using full.tsum_eq

theorem GibbsCell.tagFourierAmplitude_density (B : GibbsCell M β l hl) (m : Mode) :
    HasSum (fun a : TaggedCoefficientIndex N =>
      conj (B.tagFourierAmplitude (taggedFrequencyShift l m a))*B.tagFourierAmplitude a)
      ((L.vol:ℂ)*coeff (fun y => (B.primitiveDensity y:ℂ)) (-m)) := by
  let e := taggedFrequencyShift (count:=N) l m
  let u := B.tagFourierAmplitude
  let c a := conj (u (e a))*u a
  have ss : Summable c := by
    apply (((e.summable_iff.mpr B.tagFourierAmplitude_mass.summable).add B.tagFourierAmplitude_mass.summable)).of_norm_bounded
    intro i
    simp only [c,norm_mul,norm_conj,u,Function.comp_apply]
    nlinarith [sq_nonneg (‖B.tagFourierAmplitude (e i)‖-‖B.tagFourierAmplitude i‖)]
  have tag (t : ℕ) (i : Fin N) :
      HasSum (fun p : SectorSpin N × SectorFreq N => c (t,i,p))
      ((B.foldedGibbsWeight t:ℂ)*tagCross S i (l • m) (B.ψ t) (B.ψ t)) := by
    apply ((tagCross_hasSum S i (l • m) (B.ψ t) (B.ψ t)).mul_left (B.foldedGibbsWeight t:ℂ)).congr_fun
    rintro ⟨s,n⟩
    dsimp only [c,u,e,taggedFrequencyShift,Equiv.coe_fn_mk,GibbsCell.tagFourierAmplitude]
    simp only [map_mul,Complex.conj_ofReal]
    have h := congrArg (fun r : ℝ => (r:ℂ)) (Real.sq_sqrt (weight_nn B t))
    push_cast at h
    linear_combination (conj (sectorCoeff S (B.ψ t) s (n+Pi.single i (l • m)))*sectorCoeff S (B.ψ t) s n)*h
  have one t : HasSum (fun a : Fin N × (SectorSpin N × SectorFreq N) => c (t,a))
        ((B.foldedGibbsWeight t:ℂ)*∑ i, tagCross S i (l • m) (B.ψ t) (B.ψ t)) := by
    have s := ss.prod_factor t
    apply s.hasSum_iff.mpr
    rw [s.tsum_prod' fun i => (tag t i).summable,tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (tag t i).tsum_eq
  apply ss.hasSum_iff.mpr
  rw [ss.tsum_prod' fun t => (one t).summable]
  convert (B.canonical_density_mode (-m)).tsum_eq using 1
  apply tsum_congr
  intro t
  simp only [(one t).tsum_eq,GibbsCell.foldedGibbsWeight,neg_neg,Complex.ofReal_mul,mul_assoc]

end ThermalCrystals.PhysicalBoundary
