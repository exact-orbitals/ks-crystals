import ThermalCrystals.Ground.TheoremJBSourcePair
import ThermalCrystals.Ground.TheoremJGreenRepresentative

/-!
# Theorem J (R-inst-B): the first-tag increment does not see the Green representative

`twoHoleFirstTagIncrement_changeGreen`: two local representatives `g, g'` of the supercell Green
function give the same first-tag increment `B(x, y; q)` when the first tag is displaced (`x ≠ 0`
inside the injectivity ball), the displaced tag sits on no nucleus, and every Green argument of
the spectators and of the selected pair is off the pole. The representatives differ only at the
pole; the nuclear term at the undisplaced centre and the pole correction at `x = 0` carry the
same pole difference `twoHoleSiteCharge · (g(0) − g'(0))` with opposite signs.
-/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

section
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem tagged_sub {G₁ G₂ : Cell → ℝ} (hG : EqOn G₁ G₂ ({0}ᶜ : Set Cell)) {n : ℕ}
    (q : Fin n → Cell × Fin 2) (z : Cell) (hq : ∀ i, (q i).1 - z ≠ 0) :
    twoHoleTaggedPotential M l hl G₁ q z - twoHoleTaggedPotential M l hl G₂ q z =
      -(twoHoleSiteCharge M l hl z * (G₁ 0 - G₂ 0)) := by
  classical
  letI := M.fintypeSite
  unfold twoHoleTaggedPotential twoHoleSiteCharge
  have e1 : (∑ i, G₁ ((q i).1 - z)) = ∑ i, G₂ ((q i).1 - z) :=
    Finset.sum_congr rfl fun i _ => hG (hq i)
  rw [e1, Finset.sum_mul]
  have e2 : (∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G₁ (z - nucleusCell M l hl j a)) -
      ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G₂ (z - nucleusCell M l hl j a) =
      ∑ j : Fin 3 → Fin l, (∑ a : M.Site,
        if nucleusCell M l hl j a = z then M.charge a else 0) * (G₁ 0 - G₂ 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : nucleusCell M l hl j a = z
    · simp [h]; ring
    · rw [if_neg h, zero_mul, ← mul_sub, hG (sub_ne_zero.mpr (Ne.symm h)), sub_self, mul_zero]
  linear_combination -e2

/-- **Green-representative independence of the one-tag increment.** -/
theorem twoHoleOneTagIncrement_changeGreen
    (g g' : GreenLocalRepresentative (Λ.supercell l hl) G) (X : Cell) {x : Phys}
    (hx0 : x ≠ 0) (hxr : x ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)))
    {n : ℕ} (q : SectorConfig n)
    (hq : ∀ i, (q i).1 - (X + greenProjection (Λ.supercell l hl) x) ≠ 0)
    (hq0 : ∀ i, (q i).1 - X ≠ 0)
    (hnuc : twoHoleSiteCharge M l hl (X + greenProjection (Λ.supercell l hl) x) = 0) :
    twoHoleOneTagIncrement M l hl g X x q = twoHoleOneTagIncrement M l hl g' X x q := by
  have hG : EqOn g.value g'.value ({0}ᶜ : Set Cell) := g.value_eqOn g'
  have h1 := tagged_sub (M := M) (hl := hl) hG q _ hq
  have h2 := tagged_sub (M := M) (hl := hl) hG q X hq0
  have hp0 := twoHolePoleCorrection_zero_sub g g'
  have hpx : twoHolePoleCorrection g x = twoHolePoleCorrection g' x := by
    rw [twoHolePoleCorrection_offSite g hxr hx0, twoHolePoleCorrection_offSite g' hxr hx0]
  rw [hnuc, zero_mul, neg_zero] at h1
  unfold twoHoleOneTagIncrement
  rw [hpx]
  linear_combination h1 - h2 - twoHoleSiteCharge M l hl X * hp0

/-- **Green-representative independence of the first-tag increment.** -/
theorem GroundCell.twoHoleFirstTagIncrement_changeGreen (E : GroundCell M l hl)
    (hN : 2 ≤ M.q * l ^ 3) (g g' : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c R : Phys) {x : Phys} (y : Phys) (hx0 : x ≠ 0)
    (hxr : x ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)))
    (q : SectorConfig (M.q * l ^ 3 - 2))
    (hq : ∀ i, (q i).1 - (cellPoint (Λ.supercell l hl) c + greenProjection (Λ.supercell l hl) x) ≠ 0)
    (hq0 : ∀ i, (q i).1 - cellPoint (Λ.supercell l hl) c ≠ 0)
    (hnuc : twoHoleSiteCharge M l hl
      (cellPoint (Λ.supercell l hl) c + greenProjection (Λ.supercell l hl) x) = 0)
    (hpx : cellPoint (Λ.supercell l hl) (R - c + y - x) ≠ 0)
    (hp0 : cellPoint (Λ.supercell l hl) (R - c) ≠ 0)
    (hpy : cellPoint (Λ.supercell l hl) (R - c + y - 0) ≠ 0) :
    E.twoHoleFirstTagIncrement hN g c R x y q = E.twoHoleFirstTagIncrement hN g' c R x y q := by
  rw [E.twoHoleFirstTagIncrement_eq_bSource, E.twoHoleFirstTagIncrement_eq_bSource,
    twoHoleOneTagIncrement_changeGreen g g' _ hx0 hxr q hq hq0 hnuc,
    twoHoleSelectedPairIncrement_eq_lift, twoHoleSelectedPairIncrement_eq_lift,
    twoHoleSelectedPairIncrement_eq_lift g', twoHoleSelectedPairIncrement_eq_lift g']
  have hG : EqOn g.value g'.value ({0}ᶜ : Set Cell) := g.value_eqOn g'
  have e1 : (Λ.supercell l hl).lift g.value (R - c + y - x) =
      (Λ.supercell l hl).lift g'.value (R - c + y - x) := hG hpx
  have e2 : (Λ.supercell l hl).lift g.value (R - c) =
      (Λ.supercell l hl).lift g'.value (R - c) := hG hp0
  have e3 : (Λ.supercell l hl).lift g.value (R - c + y - 0) =
      (Λ.supercell l hl).lift g'.value (R - c + y - 0) := hG hpy
  rw [e1, e2, e3]

end

end ThermalCrystals.Ground
