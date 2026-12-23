module

public import ThermalCrystals.SpectatorOccupationBound
public import ThermalCrystals.GibbsShortRangeSlices
public import ThermalCrystals.L2Norm

/-! # Removing an electron from an orbital -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Spectator
open Interacting

theorem inner_test_square {X : Type*} [MeasurableSpace X] {P : Measure X} (f : Lp ℂ 2 P)
    (u : X → ℂ) (m : MemLp u 2 P) :
    ‖∫ x, inner ℂ (f x) (u x) ∂P‖^2 ≤ ‖f‖^2 * ∫ x, ‖u x‖^2 ∂P := by
  let h := m.toLp u
  have he : (∫ x, ⟪f x,u x⟫_ℂ ∂P) = ⟪f,h⟫_ℂ := integral_congr_ae (m.coeFn_toLp.symm.mono (fun x hx => congrArg (inner ℂ (f x)) hx))
  have hn : (∫ x, ‖u x‖^2 ∂P) = ‖h‖^2 :=
    (integral_congr_ae (m.coeFn_toLp.symm.mono (fun x hx => congrArg (fun w : ℂ => ‖w‖^2) hx))).trans (integral_norm_sq_Lp h)
  rw [he,hn,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm f h) 2

/-- Removing the first electron from the orbital `f` is the partial inner product with `f` in the
position and spin of this electron. -/
theorem removeMode_ae (S : Lattice) {n : ℕ} (f : SpinOrbital S) (u : SpaceSpinL2 S (n+1)) :
    ⇑((insertMode S n f).adjoint u) =ᵐ[fermionConfigMeasure S n] fun y =>
      ∫ t, inner ℂ (f t) (u (placeTag 0 y t)) ∂spaceSpinMeasure S := by
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SpaceSpin) 0).symm
  have he : MeasurePreserving e (μ.prod ν) (fermionConfigMeasure S (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  let v (p : SpaceSpin × SectorConfig n) := u (e p)
  let g (p : SpaceSpin × SectorConfig n) := inner ℂ (f p.1) (v p)
  let G y := ∫ t, g (t,y) ∂μ
  have mv := (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving he.quasiMeasurePreserving
  have mg : AEStronglyMeasurable g (μ.prod ν) := ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).inner mv
  have sg := he.integrable_comp_of_integrable (Lp.memLp u).norm.integrable_sq
  have gs : AEStronglyMeasurable G ν := mg.prod_swap.integral_prod_right'
  have normg : MemLp G 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm gs).mpr
    apply (sg.integral_prod_right.const_mul (‖f‖^2)).mono' (gs.norm.pow _) _
    filter_upwards [mv.prodMk_right,sg.prod_left_ae] with y hy hsq
    have h : MemLp (fun t => v (t,y)) 2 μ := (memLp_two_iff_integrable_sq_norm hy).mpr hsq
    change ‖‖G y‖^2‖ ≤ ‖f‖^2 * ∫ t, ‖v (t,y)‖^2 ∂μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact inner_test_square f (fun t => v (t,y)) h
  let b := normg.toLp G
  have eqn : (insertMode S n f).adjoint u = b := by
    apply ext_inner_left ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def,← he.integral_comp' (fun q => inner ℂ (insertMode S n f z q) (u q))]
    let k (p : SpaceSpin × SectorConfig n) := inner ℂ (f p.1*z p.2) (v p)
    have rep : (fun q => inner ℂ (insertMode S n f z q) (u q)) ∘ e =ᵐ[μ.prod ν] k := by
      filter_upwards [he.quasiMeasurePreserving.ae_eq_comp (insertMode_ae S f z)] with p hp
      have h0 : e p 0 = p.1 := by simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
      have ht : e p ∘ Fin.succ = p.2 := by funext i; change e (p.1,p.2) i.succ = p.2 i; simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
      change (insertMode S n f z) (e p) = f (e p 0) * z ((e p) ∘ Fin.succ) at hp
      change inner ℂ _ _ = inner ℂ _ _
      rw [hp,h0,ht]
    have integ : Integrable k (μ.prod ν) := (he.integrable_comp_of_integrable (L2.integrable_inner (𝕜:=ℂ) (insertMode S n f z) u)).congr rep
    change (∫ x, ((fun q => inner ℂ (insertMode S n f z q) (u q)) ∘ e) x ∂μ.prod ν) = _
    rw [integral_congr_ae rep,integral_prod_symm k integ]
    apply integral_congr_ae
    filter_upwards [normg.coeFn_toLp] with y hy
    change b y = G y at hy
    rw [hy]
    change (∫ t, inner ℂ (f t*z y) (v (t,y)) ∂μ) = inner ℂ (z y) (∫ t,g (t,y) ∂μ)
    simp only [g,RCLike.inner_apply,map_mul]
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact .of_forall fun _ => by ring
  rw [eqn]
  exact normg.coeFn_toLp

end ThermalCrystals.Spectator
