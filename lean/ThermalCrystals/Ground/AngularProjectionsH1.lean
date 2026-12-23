module

public import ThermalCrystals.Ground.AngularDomain
public import ThermalCrystals.Ground.PartialWaveGradientLinearity

/-! # Invariance of the H¹ domain under the angular projections -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.ColumnRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem weakGrad_zero :
    HasHilbertWeakGradient (0 : Lp H 2 (volume : Measure Phys))
      (fun _ => (0 : Lp H 2 (volume : Measure Phys))) := by
  apply weakGrad_congr (u := fun _ => (0:H)) (g := fun _ _ => (0:H)) _ (Lp.coeFn_zero _ _ _).symm
    (fun _ => (Lp.coeFn_zero _ _ _).symm)
  intro φ hd hc x
  simp

/-- The H¹ form domain as a subspace of L². Membership exhibits the
three L² representatives of the distributional gradient. -/
def spaceH1 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (Lp H 2 (volume : Measure Phys)) where
  carrier := {u | ∃ g : Fin 3 → Lp H 2 (volume : Measure Phys), HasHilbertWeakGradient u (fun j => g j)}
  zero_mem' := ⟨fun _ => 0, by exact weakGrad_zero⟩
  add_mem' := by
    rintro u v ⟨g,hg⟩ ⟨h,hh⟩
    refine ⟨fun i => g i+h i,?_⟩
    apply hasHilbertWeakGradientN_three_iff.mp
    simpa only [one_smul] using weakGradientN_add_smul (1:ℂ)
      (hasHilbertWeakGradientN_three_iff.mpr hg) (hasHilbertWeakGradientN_three_iff.mpr hh)
  smul_mem' := by
    rintro c v ⟨g,hg⟩
    refine ⟨fun i => c • g i,?_⟩
    apply hasHilbertWeakGradientN_three_iff.mp
    simpa only [zero_add] using weakGradientN_add_smul c
      (hasHilbertWeakGradientN_three_iff.mpr (weakGrad_zero (H := H))) (hasHilbertWeakGradientN_three_iff.mpr hg)

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

theorem angularProj_mem_spaceH1 (d : ℕ) {u : Lp H 2 (volume : Measure Phys)} (hu : u ∈ spaceH1 H) :
    angularProj d u ∈ spaceH1 H := by
  obtain ⟨g,wu⟩ := hu
  let hs (i : Fin (2*d+1)) := angularMode_memH1 ⟨d,i⟩ u g wu
  let w (i : Fin (2*d+1)) := (hs i).1.toLp _
  have hwi (i : Fin (2*d+1)) : w i ∈ spaceH1 H := by
    let vj (j : Fin 3) := ((hs i).2.1 j).toLp _
    refine ⟨vj, weakGrad_congr (hs i).2.2 (hs i).1.coeFn_toLp.symm ?_⟩
    exact fun j => ((hs i).2.1 j).coeFn_toLp.symm
  have e : angularProj d u = ∑ i, w i := by
    apply Lp.ext
    refine (coeFn_angularProj d u).trans ((Filter.EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum _ _).symm))
    have hi := ae_all_iff.mpr (fun i => (hs i).1.coeFn_toLp)
    filter_upwards [hi] with x hx
    change (∑ i, _) = ∑ i, w i x
    exact Finset.sum_congr rfl fun i _ => (hx i).symm
  rw [e]
  exact (spaceH1 H).sum_mem (fun i _ => hwi i)

/-- Removing finitely many angular degrees preserves the H¹ domain. -/
theorem angularTail_mem_spaceH1 (k : ℕ) {u : Lp H 2 (volume : Measure Phys)} (hu : u ∈ spaceH1 H) :
    angularTail k u ∈ spaceH1 H := by
  simp only [angularTail, sub_apply, one_apply_eq_self, sum_apply]
  exact (spaceH1 H).sub_mem hu ((spaceH1 H).sum_mem fun i _ => angularProj_mem_spaceH1 i hu)

end ThermalCrystals.Ground.ColumnRegularity
