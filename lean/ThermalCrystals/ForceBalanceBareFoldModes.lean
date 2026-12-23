module

public import ThermalCrystals.ClampedCopies
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Fourier coefficients of a function with the period of the unit cell

A function on the supercell with the period of the unit cell has nonzero Fourier coefficients only
at the frequencies `l k`. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.Interacting
local notation "Mode" => Fin 3 → ℤ

/-- The character of frequency `l k` on the supercell is the character of frequency `k` on the
unit cell. -/
theorem cell_character_fold (l : ℕ) (k : Mode) (x : Cell) :
    UnitAddTorus.mFourier (l • k) x = UnitAddTorus.mFourier k (l • x) := by
  induction l with
  | zero => simp [UnitAddTorus.mFourier,fourier_apply]
  | succ m ih => rw [succ_nsmul,succ_nsmul,UnitAddTorus.mFourier_add,mFourier_add,ih]

/-- The Fourier coefficient of the periodic function at `l k` is that of the function on the unit
cell at `k`. -/
theorem coeff_cell_fold (l : ℕ) (hl : 1 ≤ l) {f : Cell → ℂ} (hf : Integrable f μcell) (k : Mode) :
    coeff (fun x => f (l • x)) (l • k) = coeff f k := by
  have mp := cellFold_preserving l hl
  let h x := UnitAddTorus.mFourier (-k) x * f x
  have hm : AEStronglyMeasurable h μcell :=
    (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  unfold coeff
  rw [show -(l • k) = l • (-k) from (smul_neg l k).symm]
  simp only [cell_character_fold]
  change (∫ x, h (l • x) ∂μcell) = ∫ x, h x ∂μcell
  have hm' : AEStronglyMeasurable h (Measure.map (fun x : Cell => l • x) μcell) := by
    rw [mp.map_eq]
    exact hm
  have he := integral_map (μ:=μcell) (f:=h) mp.measurable.aemeasurable hm'
  rw [mp.map_eq] at he
  exact he.symm

/-- All other Fourier coefficients vanish. -/
theorem coeff_zero_outside_fold (l : ℕ) (hl : 1 ≤ l) {f : Cell → ℂ}
    (periodic : ∀ t : Cell, l • t = 0 → ∀ x, f (x+t) = f x)
    (n : Mode) (hn : ¬ ∃ k : Mode, n = l • k) : coeff f n = 0 := by
  classical
  have notAll : ¬ ∀ i, (l:ℤ) ∣ n i := by
    intro all
    choose k hk using all
    exact hn ⟨k,funext fun i => by simpa [nsmul_eq_mul] using hk i⟩
  obtain ⟨i,hi⟩ := not_forall.mp notAll
  let : NeZero l := ⟨by omega⟩
  let t : Cell := Pi.single i (((1:ℝ)/l : ℝ) : UnitAddCircle)
  have ht : l • t = 0 := by
    funext j
    by_cases he : i=j
    · subst j
      simp only [t,Pi.smul_apply,Pi.single_eq_same,Pi.zero_apply]
      rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (l:ℝ)≠0)]
      exact AddCircle.coe_period (1:ℝ)
    · simp [t,Pi.single_eq_of_ne (Ne.symm he)]
  have nz : UnitAddTorus.mFourier (-n) t ≠ 1 := by
    have ch : UnitAddTorus.mFourier (-n) t = ZMod.stdAddChar ((-(n i):ℤ) : ZMod l) := by
      change (∏ j, fourier ((-n) j) (t j)) = _
      rw [Finset.prod_eq_single i]
      · simp only [t,Pi.single_eq_same,Pi.neg_apply,fourier_coe_apply,ZMod.stdAddChar_coe]
        push_cast
        ring_nf
      · intro j _ hj
        simp [t,Pi.single_eq_of_ne hj]
      · simp
    rw [ch]
    intro h
    have e := ZMod.injective_stdAddChar (N:=l) (h.trans (AddChar.map_zero_eq_one _).symm)
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (-(n i)) l).mp e
    exact hi (dvd_neg.mp d)
  have per : (fun x => f (x-t)) = f := funext fun x => by
    simpa using (periodic t ht (x-t)).symm
  have hp := coeff_translate f t n
  rw [per] at hp
  by_contra h
  exact nz (mul_right_cancel₀ h (by simpa using hp.symm : UnitAddTorus.mFourier (-n) t * coeff f n = 1 * coeff f n))

end ThermalCrystals.Interacting
