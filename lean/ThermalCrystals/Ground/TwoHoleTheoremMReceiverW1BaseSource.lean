import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Drift
import ThermalCrystals.Ground.LiftPrincipalSecondTag

/-! # The ordinary forcing derivative from the first receiver rows -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private drift_weak from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Drift
open private gradient_add gradient_smul gradient_sum from ThermalCrystals.Ground.LiftPhysicalDriftSource

variable {m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def x_component (hm : 2 < m) (κ : ℝ) (i : Fin m) : Column m H →L[ℝ] Column m H :=
  (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).holderL volume ∞ 2 2
    ((liftDriftComponent_memLp_top hm κ i).toLp _)

/-- The zero-source part of the original lifted X forcing is a fixed
operator in y, hence needs only a derivative of the old form row. -/
def m1XForce (I : F →L[ℝ] H) (hm : 2 < m) (κ : ℝ) :
    energyGraph m I →L[ℝ] Column m H :=
  (-1 : ℝ) • (∑ i, (x_component hm κ i).comp (energyGradient I i)) +
    (κ^2/2) • energyValue I

theorem m1_x_force_eq (I : F →L[ℝ] H) (hm : 2 < m) (κ : ℝ) (u : energyGraph m I) :
    m1XForce I hm κ u = originalDriftForcing I κ (fun _ => 0) u := by
  have zero : jetColumn (fun _ : Space m => (0 : H)) = 0 := by
    apply Lp.ext
    exact (jetColumn_ae (MemLp.zero (ε := H) (μ := volume) (p := 2))).trans (Lp.coeFn_zero H 2 volume).symm
  have hit (i : Fin m) : x_component hm κ i (energyGradient I i u) =
      jetColumn (fun x => liftDriftComponent κ i x • energyGradient I i u x) := by
    let h := liftDriftComponent_memLp_top hm κ i
    let v := energyGradient I i u
    have z := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).coeFn_holder (r := 2) (h.toLp _) v
    apply Lp.ext
    refine EventuallyEq.trans ?_ (jetColumn_ae (h.smul (Lp.memLp v))).symm
    filter_upwards [z,h.coeFn_toLp] with x hx hc
    exact hx.trans (congrArg (fun c : ℝ => c • v x) hc)
  simp only [m1XForce, originalDriftForcing, zero, zero_add, add_apply, smul_apply, sum_apply,
    comp_apply, hit]

def m1YForceDerivative (V : F →L[ℝ] H) (ζ c : ℝ)
    (dw : Fin 3 → energyGraph 3 V) (k : Fin 3) : Column 3 H :=
  (c + ζ^2/2) • energyValue V (dw k) - ∑ t, m1DriftStep V ζ t k (dw t)

/-- The derivative of the radial product is a genuine ordinary L²
column. Differentiating the singular coefficient twice is unnecessary. -/
theorem m1_y_force_weak (V : F →L[ℝ] H) (ζ c : ℝ) (w : energyGraph 3 V)
    (dw : Fin 3 → energyGraph 3 V) (read : ∀ t, energyValue V (dw t) = energyGradient V t w) :
    HasHilbertWeakGradientN (principalSecondTag V ζ c w) (fun k => m1YForceDerivative V ζ c dw k) := by
  let u := fun t => secondTagDriftMap ζ t [] (energyGradient V t w)
  let du := fun t k => m1DriftStep V ζ t k (dw t)
  have wu (t : Fin 3) : HasHilbertWeakGradientN (u t) (fun k => du t k) := by
    have e : ⇑(u t) =ᵐ[volume] fun y => liftDriftComponent ζ t y • energyValue V (dw t) y := by
      rw [read]
      simpa only [u, List.length_nil, pow_zero, mul_one, hardyCartesianDerivative] using
        secondTagDriftMap_ae ζ t [] (energyGradient V t w)
    exact weakGradient_congr_ae (drift_weak V ζ t (dw t)) e.symm (fun _ => .rfl)
  have add := gradient_add (gradient_smul (c + ζ^2/2) (energyValue_gradient V w))
    (gradient_smul (-1) (gradient_sum Finset.univ u du (fun t _ => wu t)))
  simpa only [principalSecondTag, sub_apply, add_apply, neg_apply, smul_apply, sum_apply, comp_apply,
    m1YForceDerivative, u, du, read, neg_one_smul, sub_eq_add_neg] using add

end ThermalCrystals.Ground.LiftRegularity
