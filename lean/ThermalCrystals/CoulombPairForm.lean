import ThermalCrystals.PeriodicGreenSymbol
import ThermalCrystals.SectorKinetic

/-!
# Point-charge form on a physical supercell

Both terms of the Hamiltonian use the physical volume × counting measure.
The periodic kernel is evaluated once for each pair of sites in the supercell.
-/

open MeasureTheory Filter Set Topology Complex
open scoped ComplexConjugate ENNReal ContDiff Classical

noncomputable section

namespace ThermalCrystals

/-- Pointwise data for a real even periodic pair kernel. Nuclear differences use these
values on the punctured cell. -/
structure CoulombPairKernel where
  value : Cell → ℝ
  measurable : Measurable value
  even : ∀ x, value (-x) = value x
  continuous_off_pole : ContinuousOn value ({0}ᶜ : Set Cell)

/-- The finite, noncoincident nuclear sites of a supercell, in its reduced coordinates. -/
structure CoulombNuclei (ι : Type*) where
  site : ι → Cell
  distinct : Function.Injective site
  charge : ι → ℝ
  charge_pos : ∀ a, 0 < charge a

theorem pair_toCoord_add (Λ : Lattice) (x y : Phys) :
    toCoord Λ (x + y) = toCoord Λ x + toCoord Λ y := by
  change Λ.A⁻¹.mulVec ((fun i => x i) + (fun i => y i)) = _
  rw [Matrix.mulVec_add]
  rfl

private theorem neutralNuclearToCoord {Λ : Lattice} (M : NeutralMotif Λ) {L : ℕ}
    (j : Fin 3 → Fin L) (a : M.Site) :
    toCoord Λ (M.nuclearPosition L j a) = toCoord Λ (M.site a) + fun i => ((j i : ℕ) : ℝ) := by
  have h : M.nuclearPosition L j a = M.site a + fromCoord Λ (fun i => ((j i : ℕ) : ℝ)) := by
    ext i
    rfl
  rw [h, pair_toCoord_add, toCoord_fromCoord]

private theorem neutralSupercellNuclei_injective {Λ : Lattice} (M : NeutralMotif Λ)
    (L : ℕ) (hL : 1 ≤ L) :
    Function.Injective fun p : (Fin 3 → Fin L) × M.Site =>
      toCell (toCoord (Λ.supercell L hL) (M.nuclearPosition L p.1 p.2)) := by
  intro p q hpq
  obtain ⟨j, a⟩ := p
  obtain ⟨k, b⟩ := q
  let A := Λ.supercell L hL
  let X := M.nuclearPosition L j a
  let Y := M.nuclearPosition L k b
  have hscale (x : Phys) : toCoord Λ x = (L : ℝ) • toCoord A x := by
    have h := toCoord_supercell_fromCoord Λ L hL (toCoord A x)
    rwa [fromCoord_toCoord] at h
  have hcoord (i : Fin 3) : ∃ n : ℤ, (n : ℝ) = toCoord A Y i - toCoord A X i := by
    have h : ((toCoord A X i : ℝ) : UnitAddCircle) = (toCoord A Y i : UnitAddCircle) :=
      congrFun hpq i
    have hzero : ((toCoord A Y i - toCoord A X i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, ← h, sub_self]
    simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
  choose n hn using hcoord
  have hdiff (i : Fin 3) : toCoord Λ (M.site b) i - toCoord Λ (M.site a) i =
      ((j i : ℕ) : ℝ) + (L : ℝ) * (n i : ℝ) - ((k i : ℕ) : ℝ) := by
    have hX := congrFun ((neutralNuclearToCoord M j a).symm.trans (hscale X)) i
    have hY := congrFun ((neutralNuclearToCoord M k b).symm.trans (hscale Y)) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hX hY
    rw [hn i]
    linarith
  let m (i : Fin 3) : ℤ := ((j i : ℕ) : ℤ) + (L : ℤ) * n i - ((k i : ℕ) : ℤ)
  have hab : a = b := by
    by_contra hne
    apply M.site_distinct hne
    refine ⟨m, ?_⟩
    have hi : Function.Injective (toCoord Λ) := fun x y h => by
      simpa only [fromCoord_toCoord] using congrArg (fromCoord Λ) h
    have hphysical : M.site b = M.site a + fromCoord Λ (fun i => (m i : ℝ)) := by
      apply hi
      rw [pair_toCoord_add, toCoord_fromCoord]
      ext i
      simp only [Pi.add_apply, m, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      linarith [hdiff i]
    exact congrArg WithLp.ofLp hphysical
  subst b
  have hjk : j = k := by
    funext i
    apply Fin.ext
    have he : ((k i : ℕ) : ℤ) - ((j i : ℕ) : ℤ) = (L : ℤ) * n i := by
      exact_mod_cast (show ((k i : ℕ) : ℝ) - ((j i : ℕ) : ℝ) = (L : ℝ) * (n i : ℝ) by
        linarith [hdiff i])
    have hJ : ((j i : ℕ) : ℤ) < L := by exact_mod_cast (j i).isLt
    have hK : ((k i : ℕ) : ℤ) < L := by exact_mod_cast (k i).isLt
    have hJ0 : 0 ≤ ((j i : ℕ) : ℤ) := by positivity
    have hK0 : 0 ≤ ((k i : ℕ) : ℤ) := by positivity
    have hL0 : 0 ≤ (L : ℤ) := by positivity
    have hz : n i = 0 := by
      rcases lt_trichotomy (n i) 0 with hn | hn | hn
      · have hm := mul_le_mul_of_nonneg_left (show n i ≤ -1 by omega) hL0
        rw [mul_neg_one, ← he] at hm
        omega
      · exact hn
      · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ n i by omega) hL0
        rw [mul_one, ← he] at hm
        omega
    rw [hz, mul_zero] at he
    omega
  exact Prod.ext hjk rfl

/-- The finite list of nuclei, projected into the physical supercell's reduced
torus. The labels are precisely one motif site per primitive translate in the supercell. -/
def NeutralMotif.coulombNuclei {Λ : Lattice} (M : NeutralMotif Λ) (L : ℕ) (hL : 1 ≤ L) :
    CoulombNuclei ((Fin 3 → Fin L) × M.Site) where
  site p := toCell (toCoord (Λ.supercell L hL) (M.nuclearPosition L p.1 p.2))
  distinct := neutralSupercellNuclei_injective M L hL
  charge p := M.charge p.2
  charge_pos p := M.charge_pos p.2

end ThermalCrystals
