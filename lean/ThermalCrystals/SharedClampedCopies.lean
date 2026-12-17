import ThermalCrystals.ClampedChargePeriodicity

/-! The copies of a primitive site in one supercell, including all cell seams. -/
noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalBoundary.ClampedCopies

def periods (l : ℕ) : AddSubgroup Cell where
  carrier := {t | l • t = 0}
  zero_mem' := nsmul_zero _
  add_mem' {a b} ha hb := by change l • (a+b) = 0; rw [nsmul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by change l • -a = 0; rw [smul_neg, ha, neg_zero]

def copyPoint (l : ℕ) (j : Fin 3 → Fin l) : Cell :=
  toCell (fun i => ((j i : ℕ) : ℝ) / l)

theorem copy_mem (l : ℕ) (hl : 1 ≤ l) (j : Fin 3 → Fin l) : copyPoint l j ∈ periods l := by
  change l • copyPoint l j = 0
  funext i
  apply (AddCircle.nsmul_eq_zero_iff (show 0 < l by omega)).2
  exact ⟨j i, (j i).isLt, by simp [copyPoint,toCell]⟩

def periodEquiv (l : ℕ) (hl : 1 ≤ l) : (Fin 3 → Fin l) ≃ periods l :=
  Equiv.ofBijective (fun j => ⟨copyPoint l j,copy_mem l hl j⟩) (by
    constructor
    · intro a b hab
      funext i
      apply Fin.ext
      have he := congrArg (fun u : periods l => (u : Cell) i) hab
      have hc (j : Fin 3 → Fin l) : copyPoint l j i =
          (j i : ℕ) • (((1:ℝ)/l : ℝ) : UnitAddCircle) := by
        simpa [copyPoint,toCell] using
          (AddCircle.natCast_div_mul_eq_nsmul (p := (1:ℝ)) (q := (l:ℝ)) (1:ℝ) (j i : ℕ))
      change copyPoint l a i = copyPoint l b i at he
      rw [hc,hc] at he
      refine nsmul_injOn_Iio_addOrderOf ?_ ?_ he <;>
        rw [AddCircle.addOrderOf_period_div (show 0 < l by omega)]
      exacts [(a i).isLt, (b i).isLt]
    · intro t
      have h (i) : l • (t : Cell) i = 0 := congrFun t.property i
      choose m hm he using fun i => (AddCircle.nsmul_eq_zero_iff (show 0 < l by omega)).1 (h i)
      refine ⟨fun i => ⟨m i,hm i⟩, Subtype.ext (funext fun i => ?_)⟩
      simpa [copyPoint,toCell] using he i)

theorem nuclear_copy_point {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (j : Fin 3 → Fin l) (a : M.Site) :
    let S := Λ.supercell l hl
    toCell (toCoord S (M.nuclearPosition l j a)) = toCell (toCoord S (M.site a)) + copyPoint l j := by
  intro S
  let r := fun i => ((j i : ℕ) : ℝ) / l
  have sc : fromCoord S r = fromCoord Λ (fun i => ((j i : ℕ) : ℝ)) := by
    rw [← fromCoord_toCoord Λ (fromCoord S r), toCoord_supercell_fromCoord]
    congr 1
    funext i
    change (l : ℝ)*(((j i : ℕ) : ℝ)/l) = _
    field_simp [show (l : ℝ) ≠ 0 by exact_mod_cast (show l ≠ 0 by omega)]
  change toCell (toCoord S (M.site a + fromCoord Λ (fun i => ((j i : ℕ) : ℝ)))) = _
  rw [← sc, show toCoord S (M.site a + fromCoord S r) = toCoord S (M.site a) + toCoord S (fromCoord S r)
    from Matrix.mulVec_add _ _ _, toCoord_fromCoord]
  rfl

theorem sum_translate (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ) (t : Cell)
    (ht : l • t = 0) (z p : Cell) : (∑ j : Fin 3 → Fin l, G (z+t-(p+copyPoint l j))) =
      ∑ j : Fin 3 → Fin l, G (z-(p+copyPoint l j)) := by
  classical
  let E := periodEquiv l hl
  let _ : Fintype (periods l) := Fintype.ofEquiv _ E
  let s : periods l := ⟨t,ht⟩
  let f := fun u : periods l => G (z-(p+(u : Cell)))
  have eqn (u : periods l) : G (z+t-(p+(u : Cell))) = f (u + -s) := by
    apply congrArg G; change z+t-(p+(u : Cell)) = z-(p+((u : Cell)+ -t)); abel
  change (∑ j, G (z+t-(p+(E j : Cell)))) = ∑ j, f (E j)
  simp_rw [eqn]
  rw [E.sum_comp (fun u => f (u + -s)), E.sum_comp f]
  exact Equiv.sum_comp (Equiv.addRight (-s)) f

end ThermalCrystals.PhysicalBoundary.ClampedCopies
