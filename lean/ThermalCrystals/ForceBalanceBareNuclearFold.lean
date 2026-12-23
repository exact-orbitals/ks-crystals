module

public import ThermalCrystals.ForceBalanceBareFoldModes
public import ThermalCrystals.ForceBalanceFoldMomentum
public import ThermalCrystals.GridCoefficientSeries
public import ThermalCrystals.NuclearPotential

/-! # The nuclear potential of the supercell has the period of the unit cell

The sum over the lattice translates of the periodic Green function of the supercell is the
periodic Green function of the unit cell. The two functions are given up to null sets. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.Interacting
open ClampedCopies
local notation "Mode" => Fin 3 → ℤ

/-- The sum of `G` over the lattice translates in the supercell. -/
def greenCopySum (l : ℕ) (G : Cell → ℝ) (x : Cell) :=
  ∑ j : Fin 3 → Fin l, G (x-copyPoint l j)

private theorem greenCopySum_integrable (l : ℕ) {G : Cell → ℝ} (hG : Integrable G μcell) :
    Integrable (greenCopySum l G) μcell :=
  integrable_finsetSum _ fun j _ => (measurePreserving_sub_right μcell (copyPoint l j)).integrable_comp_of_integrable hG

private theorem coeff_greenCopySum (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ} (hG : Integrable G μcell) (k : Mode) :
    coeff (fun x => (greenCopySum l G x : ℂ)) (l • k) =
      (l:ℂ)^3 * coeff (fun x => (G x : ℂ)) (l • k) := by
  classical
  have hphase j : UnitAddTorus.mFourier (-(l • k)) (copyPoint l j) = 1 := by
    rw [← smul_neg,cell_character_fold, show l • copyPoint l j = 0 from copy_mem l hl j]
    simp [UnitAddTorus.mFourier]
  have he j := coeff_translate (fun x => (G x : ℂ)) (copyPoint l j) (l • k)
  have hi j : Integrable (fun x => (G (x-copyPoint l j):ℂ)) μcell :=
    (measurePreserving_sub_right μcell _).integrable_comp_of_integrable hG.ofReal
  have hsum : coeff (fun x => (greenCopySum l G x : ℂ)) (l • k) =
      ∑ j, coeff (fun x => (G (x-copyPoint l j):ℂ)) (l • k) := by
    unfold coeff greenCopySum
    simp only [Complex.ofReal_sum,Finset.mul_sum]
    apply integral_finsetSum
    exact fun j _ => (hi j).bdd_mul (UnitAddTorus.mFourier _).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_mFourier_apply _ x).le)
  rw [hsum]
  calc
    _ = ∑ _j : Fin 3 → Fin l, coeff (fun x => (G x : ℂ)) (l • k) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (he j).trans (by rw [hphase,one_mul])
    _ = _ := by simp [nsmul_eq_mul]

/-- The sum over the lattice translates of the Green function of the supercell is that of the unit
cell. -/
theorem bare_green_copy_fold {L : Lattice} {l : ℕ} (hl : 1 ≤ l) {G H : Cell → ℝ}
    (hG : IsPeriodicGreen (L.supercell l hl) G) (hH : IsPeriodicGreen L H) :
    greenCopySum l G =ᵐ[μcell] fun x => H (l • x) := by
  have hf := (cellFold_preserving l hl).integrable_comp_of_integrable hH.1
  apply Hydrodynamic.eq_ae_of_mode (greenCopySum_integrable l hG.1) hf
  intro n
  by_cases h : ∃ k : Mode, n = l • k
  · obtain ⟨k,rfl⟩ := h
    change coeff (fun x => (greenCopySum l G x:ℂ)) (l • k) =
      coeff (fun x => ((fun y => (H y:ℂ)) (l • x))) (l • k)
    rw [coeff_greenCopySum l hl hG.1,coeff_cell_fold l hl (f:=fun y => (H y:ℂ)) hH.1.ofReal,
      periodicGreen_coeff hG, periodicGreen_coeff hH]
    have hs : (L.supercell l hl).lapSymbol (l • k) = L.lapSymbol k := by
      simp only [Lattice.lapSymbol,Lattice.kin,folded_tag_momentum]
    have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast (show l≠0 by omega)
    by_cases hk : k=0
    · simp [hk]
    have hn : l • k ≠ 0 := by
      intro eq
      apply hk
      ext i
      have hi := congrFun eq i
      simp at hi
      exact hi.resolve_left (by omega)
    simp only [ite_eq_right hn,ite_eq_right hk,hs,supercell_volume]
    by_cases hzero : L.lapSymbol k = 0
    · simp [hzero]
    have hℓ : (l:ℂ) ≠ 0 := by exact_mod_cast hl'
    have hV : (L.vol:ℂ) ≠ 0 := by exact_mod_cast (vol_pos L).ne'
    have hS : (L.lapSymbol k:ℂ) ≠ 0 := by exact_mod_cast hzero
    push_cast
    field_simp [hℓ,hV,hS]
  · have left (t : Cell) (ht : l • t = 0) (x : Cell) :
        (greenCopySum l G (x+t):ℂ) = (greenCopySum l G x:ℂ) := by
      congr 1
      simpa [greenCopySum] using sum_translate l hl G t ht x 0
    exact (coeff_zero_outside_fold l hl left n h).trans
      (coeff_zero_outside_fold l hl (f:=fun x => (H (l • x):ℂ)) (fun t ht x => by
        rw [nsmul_add,ht,add_zero]) n h).symm

/-- The nuclear potential of the supercell is the nuclear potential of the unit cell. -/
theorem bare_nuclear_fold {L : Lattice} (M : NeutralMotif L) {l : ℕ} (hl : 1 ≤ l) {G H : Cell → ℝ}
    (hG : IsPeriodicGreen (L.supercell l hl) G) (hH : IsPeriodicGreen L H) :
    letI := M.fintypeSite
    (fun x => ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a *
      G (x-toCell (toCoord (L.supercell l hl) (M.nuclearPosition l j a)))) =ᵐ[μcell]
      fun x => nuclear L M H (l • x) := by
  classical
  let := M.fintypeSite
  let S := L.supercell l hl
  have hsite (a : M.Site) : l • toCell (toCoord S (M.site a)) = toCell (toCoord L (M.site a)) := by
    rw [fold_toCell,← toCoord_supercell_fromCoord L l hl,fromCoord_toCoord]
  have folded := bare_green_copy_fold hl hG hH
  have he (a : M.Site) := (measurePreserving_sub_right μcell (toCell (toCoord S (M.site a)))).quasiMeasurePreserving.ae folded
  filter_upwards [ae_all_iff.mpr he] with x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  congr 1
  have e := hx a
  change greenCopySum l G (x - toCell (toCoord S (M.site a))) = _ at e
  rw [nsmul_sub,hsite] at e
  simpa [greenCopySum,nuclear_copy_point,sub_sub, S] using e

end ThermalCrystals.Interacting
