import ThermalCrystals.PhysicalSpectatorGibbsReadout
import ThermalCrystals.GibbsShortRangeSlices

/-! The labelled adjoint insertion in the actual space-spin product measure
is a partial inner product with the donor orbital. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Tag := Cell × Fin 2
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

theorem squared_norm_integral {X : Type*} [MeasurableSpace X] {P : Measure X} (u : Lp ℂ 2 P) :
    (∫ x, ‖u x‖^2 ∂P) = ‖u‖^2 := by
  calc
    _ = ∫ x, (inner ℂ (u x) (u x)).re ∂P :=
      integral_congr_ae (.of_forall (fun x => (inner_self_eq_norm_sq (𝕜:=ℂ) (u x)).symm))
    _ = (inner ℂ u u).re := integral_re (L2.integrable_inner (𝕜:=ℂ) u u)
    _ = _ := inner_self_eq_norm_sq (𝕜:=ℂ) u

theorem inner_test_square {X : Type*} [MeasurableSpace X] {P : Measure X} (f : Lp ℂ 2 P)
    (u : X → ℂ) (m : MemLp u 2 P) :
    ‖∫ x, inner ℂ (f x) (u x) ∂P‖^2 ≤ ‖f‖^2 * ∫ x, ‖u x‖^2 ∂P := by
  let h := m.toLp u
  have he : (∫ x, ⟪f x,u x⟫_ℂ ∂P) = ⟪f,h⟫_ℂ := integral_congr_ae (m.coeFn_toLp.symm.mono (fun x hx => congrArg (inner ℂ (f x)) hx))
  have hn : (∫ x, ‖u x‖^2 ∂P) = ‖h‖^2 :=
    (integral_congr_ae (m.coeFn_toLp.symm.mono (fun x hx => congrArg (fun w : ℂ => ‖w‖^2) hx))).trans (squared_norm_integral h)
  rw [he,hn,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm f h) 2

/-- Partial contraction of the labelled head, in its original volume and two-spin measure. -/
theorem removeMode_ae (S : Lattice) {n : ℕ} (f : Mode S) (u : SpaceSpinL2 S (n+1)) :
    ⇑((insertMode S n f).adjoint u) =ᵐ[fermionConfigMeasure S n] fun y =>
      ∫ t, inner ℂ (f t) (u (frozenTag 0 y t)) ∂spaceSpinMeasure S := by
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Tag) 0).symm
  have he : MeasurePreserving e (μ.prod ν) (fermionConfigMeasure S (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  let v (p : Tag × SectorConfig n) := u (e p)
  let g (p : Tag × SectorConfig n) := inner ℂ (f p.1) (v p)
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
    let k (p : Tag × SectorConfig n) := inner ℂ (f p.1*z p.2) (v p)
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

end ThermalCrystals.PhysicalSpectator
