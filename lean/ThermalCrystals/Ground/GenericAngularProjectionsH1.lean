import ThermalCrystals.Ground.GenericAngularDomain
import ThermalCrystals.Ground.PartialWaveGradientLinearity

/-! # Invariance of the physical H¹ domain under the angular projections -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.ColumnEngine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem weakGrad_congr {u v : Phys → H} {g h : Fin 3 → Phys → H}
    (wu : HasHilbertWeakGradient u g) (hu : u =ᵐ[(volume : Measure Phys)] v)
    (hg : ∀ j, g j =ᵐ[(volume : Measure Phys)] h j) : HasHilbertWeakGradient v h := by
  intro φ hd hc x
  have H₁ := integral_congr_ae (hu.symm.mono fun y eq => congrArg (fderiv ℝ φ y x • ·) eq)
  have H₂ : (∫ y : Phys, φ y • ∑ j, x j • g j y) = ∫ y : Phys, φ y • ∑ j, x j • h j y := integral_congr_ae ((ae_all_iff.mpr hg).mono fun y eq =>
    congrArg (φ y • ·) (Finset.sum_congr rfl fun j _ => congrArg (x j • ·) (eq j)))
  exact H₁.trans ((wu φ hd hc x).trans (congrArg Neg.neg H₂))

private theorem weakGrad_zero :
    HasHilbertWeakGradient (0 : Lp H 2 (volume : Measure Phys))
      (fun _ => (0 : Lp H 2 (volume : Measure Phys))) := by
  apply weakGrad_congr (u := fun _ => (0:H)) (g := fun _ _ => (0:H)) _ (Lp.coeFn_zero _ _ _).symm
    (fun _ => (Lp.coeFn_zero _ _ _).symm)
  intro φ hd hc x
  simp

/-- The genuine physical H¹ form domain as a subspace of L². Membership exhibits the
three L² representatives of the actual distributional gradient. -/
def physicalH1 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (Lp H 2 (volume : Measure Phys)) where
  carrier := {u | ∃ g : Fin 3 → Lp H 2 (volume : Measure Phys), HasHilbertWeakGradient u (fun j => g j)}
  zero_mem' := ⟨fun _ => 0, weakGrad_zero⟩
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

theorem angularProj_mem_physicalH1 (d : ℕ) {u : Lp H 2 (volume : Measure Phys)} (hu : u ∈ physicalH1 H) :
    angularProj d u ∈ physicalH1 H := by
  obtain ⟨g,wu⟩ := hu
  let hs (i : Fin (2*d+1)) := angularMode_memH1 ⟨d,i⟩ u g wu
  let w (i : Fin (2*d+1)) := (hs i).1.toLp _
  have hwi (i : Fin (2*d+1)) : w i ∈ physicalH1 H := by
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
  exact (physicalH1 H).sum_mem (fun i _ => hwi i)

theorem angularTail_mem_physicalH1 (k : ℕ) {u : Lp H 2 (volume : Measure Phys)} (hu : u ∈ physicalH1 H) :
    angularTail k u ∈ physicalH1 H := by
  simp only [angularTail, sub_apply, one_apply_eq_self, sum_apply]
  exact (physicalH1 H).sub_mem hu ((physicalH1 H).sum_mem fun i _ => angularProj_mem_physicalH1 i hu)

end ThermalCrystals.Ground.ColumnEngine
