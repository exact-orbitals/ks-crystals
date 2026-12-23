module

public import ThermalCrystals.Ground.TwoHoleRegularMultiplier
public import ThermalCrystals.Ground.TwoHoleMultiplierPairing

/-! # Coulomb multiplication jets on the common two-hole form domain -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ComplexConjugate Topology
namespace ThermalCrystals.Ground
open Interacting
namespace GroundCell

/-- The derivatives of positive order of the shifted form are matrix elements of
the ordinary pointwise derivatives of a single real Coulomb multiplier. Its zeroth-order
matrix element is the reference-subtracted form. -/
theorem exists_twoHole_multiplier_jets {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀≤l → ∀ (E : GroundCell M l hl) {n : ℕ}
      (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    ∀ u v : ColumnSpace' S n, TwoHoleFormDomain X Y (δ/(l:ℝ)) u → TwoHoleFormDomain X Y (δ/(l:ℝ)) v →
    let B (z : Phys × Phys) := E.twoHoleShiftedFormPair hN g X Y C z.1 z.2 u v
    let V := E.twoHolePotentialIncrement hN g X Y
    ∀ z : Phys × Phys, ‖z.1‖≤a → ‖z.2‖≤a →
      B z-B 0 = ∫ p : TwoColumnIndex n, (V z p.2.2.2:ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure S n ∧
      ∀ (d : ℕ) (t : Fin d → Phys × Phys),
      let W (p : TwoColumnIndex n) := ((iteratedFDeriv ℝ d (fun w => V w p.2.2.2) z t:ℝ):ℂ)*(conj (u p)*v p)
      Integrable W (twoTagColumnMeasure S n) ∧
      (0<d → iteratedFDeriv ℝ d B z t = ∫ p, W p ∂twoTagColumnMeasure S n) := by
  obtain ⟨δm,hm,Hm⟩ := exists_twoHole_compact_multiplier M hne
  obtain ⟨δc,hc,Hc⟩ := exists_twoHole_coercive_chart M hne
  obtain ⟨δb,hb,Hb⟩ := exists_twoHole_form_pair_derivatives M hne
  refine ⟨min δm (min δc δb),lt_min hm (lt_min hc hb),?_⟩
  intro δ hδ small
  obtain ⟨am,ham,Lm,model⟩ := Hm δ hδ (small.trans (min_le_left ..))
  obtain ⟨ac,hac,_,_,Lc,coerc⟩ := Hc δ hδ ((small.trans (min_le_right ..)).trans (min_le_left ..))
  obtain ⟨ab,hab,C,hC,Lb,bounds⟩ := Hb δ hδ ((small.trans (min_le_right ..)).trans (min_le_right ..))
  let b := min am (min ac ab)
  have pos : 0 < b := lt_min ham (lt_min hac hab)
  have bm : b ≤ am := min_le_left ..
  have bc : b ≤ ac := (min_le_right ..).trans (min_le_left ..)
  have bb : b ≤ ab := (min_le_right ..).trans (min_le_right ..)
  refine ⟨b/2,by positivity,C,hC,max Lm (max Lc Lb),?_⟩
  intro l hl large E n hN g S X Y u v hu hv B V z hx hy
  obtain ⟨F,hF,eF⟩ := model l hl ((le_max_left ..).trans large) E hN g
  have intg := coerc l hl ((le_max_left ..).trans ((le_max_right ..).trans large)) E hN g
  have smooth := ((bounds 0).choose_spec.2 l hl ((le_max_right ..).trans ((le_max_right ..).trans large)) E hN g u v hu hv z
    (hx.trans (by linarith)) (hy.trans (by linarith))).1
  have hz : z ∈ ball 0 b := mem_ball_zero_iff.mpr (max_lt_iff.mpr ⟨by linarith,by linarith⟩)
  have hzero : (0:Phys × Phys) ∈ ball 0 b := mem_ball_self pos
  have value (w : Phys × Phys) (hw : w ∈ ball 0 b) : B w-B 0 =
      ∫ p : TwoColumnIndex n, (V w p.2.2.2:ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure S n := by
    apply E.twoHoleShiftedFormPair_sub_reference
    intro t ht f h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht h
    have ht' : t∈ball 0 b := by rcases ht with rfl|rfl <;> assumption
    have hh := max_lt_iff.mp (mem_ball_zero_iff.mp ht')
    have hd : TwoHoleFormDomain X Y (δ/(l:ℝ)) f := by rcases h with rfl|rfl <;> assumption
    exact (intg t.1 t.2 (hh.1.le.trans bc) (hh.2.le.trans bc) f hd).1
  refine ⟨value z hz,?_⟩
  intro d t W
  have res := twoHole_integral_multiplier_derivative (u := u) hv isOpen_ball hF V eF (ball_subset_ball bm hz) d t
  have id : (fun w => B w-B 0) =ᶠ[𝓝 z] fun w => ∫ p : TwoColumnIndex n, (V w p.2.2.2:ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure S n := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using value w hw
  refine ⟨res.1,fun hd => ?_⟩
  have hh := (id.iteratedFDeriv ℝ d).eq_of_nhds
  have hBd : ContDiffAt ℝ d B z := smooth.of_le (by simp)
  change iteratedFDeriv ℝ d (B-(fun _ => B 0)) z = _ at hh
  rw [iteratedFDeriv_sub_apply hBd contDiffAt_const,iteratedFDeriv_const_of_ne hd.ne',Pi.zero_apply,sub_zero] at hh
  exact (congrArg (fun T : (Phys × Phys) [×d]→L[ℝ] ℂ => T t) hh).trans res.2

end GroundCell
end ThermalCrystals.Ground
