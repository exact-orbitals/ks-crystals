module

public import ThermalCrystals.LocalBumpCellWindow
public import ThermalCrystals.ClampedChargePeriodicity

/-! # Points of the supercell modulo primitive translations, and the norm of periodized functions -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff
namespace ThermalCrystals.Spectator
open Interacting

/-- The closed primitive cell in `ℝ³`. -/
def orbitalPrimitiveCentres (Λ : Lattice) : Set Phys :=
  fromCoord Λ '' Set.Icc (0 : Fin 3 → ℝ) 1

theorem orbitalPrimitiveCentres_compact (Λ : Lattice) : IsCompact (orbitalPrimitiveCentres Λ) :=
  isCompact_Icc.image (continuous_fromCoord Λ)

/-- Every point of the supercell is a translate, by a primitive lattice vector, of a point of the
closed primitive cell. -/
theorem orbitalCentre_representative (Λ : Lattice) (l : ℕ) (hl : 1≤l) (y : Cell) :
    ∃ x∈orbitalPrimitiveCentres Λ, ∃ t : Cell, l • t=0 ∧ y-t=greenProjection (Λ.supercell l hl) x := by
  let z := l • y
  let r i : ℝ := AddCircle.equivIco 1 0 (z i)
  let x := fromCoord Λ r
  have red : greenProjection Λ x=z := by
    change toCell (toCoord Λ (fromCoord Λ r)) = z
    rw [toCoord_fromCoord]
    funext i
    exact AddCircle.coe_equivIco
  have compact : x∈orbitalPrimitiveCentres Λ := by
    refine ⟨r,⟨fun i => (AddCircle.equivIco 1 0 (z i)).2.1,fun i => ?_⟩,rfl⟩
    change (AddCircle.equivIco 1 0 (z i)).1 ≤ (1:ℝ)
    simpa only [zero_add] using (AddCircle.equivIco 1 0 (z i)).2.2.le
  let q := greenProjection (Λ.supercell l hl) x
  have eqn : l • q = z := by
    exact (congrFun (primitive_lift_fold Λ l hl id) x).trans red
  exact ⟨x,compact,y-q,by rw [nsmul_sub,eqn]; exact sub_self _,by abel⟩

private theorem squared_pointwise (S : Lattice) {f : Phys → ℝ} {a : ℝ} (ha : a < greenInjectivityRadius S)
    (supp : Function.support f ⊆ closedBall 0 a) (θ : Cell) :
    (periodizedSmear S f θ)^2 = periodizedSmear S (fun x=> f x^2) θ := by
  classical
  obtain ⟨v,rfl⟩ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
    ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective θ
  change (periodizedSmear S f (toCell v))^2 = periodizedSmear S (fun x => f x^2) (toCell v)
  simp only [periodizedSmear_toCell]
  let x (m : Fin 3 → ℤ) := fromCoord S (v + fun i => (m i : ℝ))
  let u m := f (x m)
  have distinct {m n} (hm : u m ≠ 0) (hn : u n ≠ 0) : m=n := by
    by_contra h
    have e : x m-x n = greenLatticeVector S (m-n) := by
      change fromCoord S _-fromCoord S _ = fromCoord S _
      simp only [fromCoord,←WithLp.toLp_sub,←Matrix.mulVec_sub]
      congr 1
      ext i
      simp
      rfl
    have lower := (greenInjectivityRadius_spec S).2.2 (m-n) (sub_ne_zero.mpr h)
    rw [←e,←dist_eq_norm] at lower
    have h₁ := mem_closedBall.mp (supp hm)
    have h₂ := mem_closedBall.mp (supp hn)
    linarith [dist_triangle_right (x m) (x n) 0]
  change (∑' m, u m)^2 = ∑' m, u m^2
  by_cases hit : ∃ m, u m ≠ 0
  · obtain ⟨m,hm⟩ := hit
    have out n (hn : n≠m) : u n=0 := by_contra fun h => hn (distinct h hm)
    rw [tsum_eq_single m out,tsum_eq_single m (fun n hn => by rw [out n hn]; norm_num)]
  · push Not at hit
    simp [hit]

/-- A function supported in a ball below the injectivity radius has the same L² norm as its
periodization. -/
theorem orbital_periodized_squared (S : Lattice) {f : Phys → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {a : ℝ} (ha : a < greenInjectivityRadius S)
    (supp : Function.support f ⊆ closedBall 0 a) :
    (∫ θ, (periodizedSmear S f θ)^2 ∂cellMeasure S) = ∫ x, f x^2 := by
  simp_rw [squared_pointwise S ha supp]
  exact periodizedSmear_mass S (hs.pow 2) (hc.comp_left (g:=fun t : ℝ => t^2) (by norm_num))

end ThermalCrystals.Spectator
