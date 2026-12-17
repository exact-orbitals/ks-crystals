import ThermalCrystals.Ground.TwoHoleTailYShift
import ThermalCrystals.Ground.GenericAngularTransverseVelocity

/-!
# The transverse form under the cut-off y-shift

For the cut-off shift `S = M_η ∘ τ_h` on the y-H¹ graph and its reverse `S' = M_{η(·-h)} ∘ τ_{-h}`,
each piece of the transverse form `½ Σ ⟪∂_i a, ∂_i w⟫ + ζ ⟪a, e·∇ w⟫ - κ ⟪a, w⟫` moves the shift
from the second argument to the first:

* `kinetic_inner_graphShift`: exactly;
* `dy_inner_graphShift`: up to the two Leibniz terms of the cutoff;
* `drift_inner_graphShift`: up to the commutator of the reverse shift with the unit direction
  `e = y/|y|` and a Leibniz term. The commutator is `O(|h|)` relative to the y-Hardy norm
  (`norm_drift_commutator_sq`).
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volY" => (volume : Measure Phys)

section real
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Real pointwise multipliers are self-adjoint on `L²`. -/
theorem inner_realMul {f : Phys → ℝ} {u v u' v' : Lp K 2 volY}
    (hu : ⇑u' =ᵐ[volY] fun y => f y • u y) (hv : ⇑v' =ᵐ[volY] fun y => f y • v y) :
    inner ℂ u' v = inner ℂ u v' := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with y a b
  rw [a,b,←Complex.coe_smul,←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

/-- Multiplication by one Cartesian component of the unit direction from the origin. -/
def radialObs (i : Fin 3) : Lp K 2 volY →L[ℂ] Lp K 2 volY :=
  observe (ContinuousLinearMap.id ℂ K) (radialComponent 0 i) (radialComponent_memLp 0 i)

theorem radialObs_ae (i : Fin 3) (u : Lp K 2 volY) :
    ⇑(radialObs i u) =ᵐ[volY] fun y => radialComponent 0 i y • u y :=
  observe_ae _ _ _ u

theorem inner_radialObs (i : Fin 3) (u v : Lp K 2 volY) :
    inner ℂ (radialObs i u) v = inner ℂ u (radialObs i v) :=
  inner_realMul (radialObs_ae i u) (radialObs_ae i v)

theorem radialVelocity_eq_sum [CompleteSpace K] (d : Fin 3 → Lp K 2 volY) :
    radialVelocity 0 d = ∑ i, radialObs i (d i) := by
  simp only [radialVelocity,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rfl

end real


section commutator
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem norm_sq_eq_integral (v : Lp K 2 volY) : ‖v‖^2=∫ y, ‖v y‖^2 := by
  rw [←@inner_self_eq_norm_sq ℂ _ _ _ _ v,L2.inner_def,←integral_re (L2.integrable_inner (𝕜:=ℂ) v v)]
  exact integral_congr_ae (.of_forall fun y => @inner_self_eq_norm_sq ℂ _ _ _ _ (v y))

/-- Unit directions move by at most twice the relative displacement. -/
theorem norm_unit_sub_le {p z : Phys} (hz : z ≠ 0) :
    ‖‖p‖⁻¹ • p - ‖z‖⁻¹ • z‖ ≤ 2*‖p-z‖/‖z‖ := by
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hp : p = 0
  · subst hp
    rw [norm_zero,inv_zero,zero_smul,zero_sub,norm_neg,norm_smul,zero_sub,norm_neg,norm_inv,norm_norm,
      inv_mul_cancel₀ nz.ne',mul_div_assoc,div_self nz.ne']
    norm_num
  have np : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have e : ‖p‖⁻¹ • p - ‖z‖⁻¹ • z = ‖z‖⁻¹ • (p-z) + (‖p‖⁻¹-‖z‖⁻¹) • p := by
    rw [smul_sub,sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_inv,norm_norm,Real.norm_eq_abs]
  have q : |‖p‖⁻¹-‖z‖⁻¹| * ‖p‖ = |‖z‖-‖p‖| / ‖z‖ := by
    rw [inv_sub_inv np.ne' nz.ne',abs_div,abs_of_pos (mul_pos np nz)]
    field_simp
  rw [q]
  have t := abs_norm_sub_norm_le z p
  rw [norm_sub_rev z p] at t
  rw [show 2*‖p-z‖/‖z‖ = ‖z‖⁻¹ * ‖p-z‖ + ‖p-z‖/‖z‖ by ring]
  gcongr

theorem radialComponent_sub_le (i : Fin 3) {p z : Phys} (hz : z ≠ 0) :
    |radialComponent 0 i p - radialComponent 0 i z| ≤ 2*‖p-z‖/‖z‖ := by
  have e (y : Phys) : radialComponent 0 i y = (‖y‖⁻¹ • y) i := by
    simp [radialComponent,div_eq_inv_mul]
  rw [e,e,←PiLp.sub_apply,←Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ i).trans (norm_unit_sub_le hz)

/-- **The drift commutator is `O(|h|)` in the Hardy norm.** -/
theorem norm_drift_commutator_sq (i : Fin 3) (η : Phys → ℝ) (h : Phys) {Cη : ℝ} (hη : ∀ y, |η y| ≤ Cη)
    (mη' : MemLp (fun y => (η (y-h) : ℂ)) ∞ volY) (v : Lp K 2 volY)
    (hv : Integrable (fun z => ‖v z‖^2/‖z‖^2) volY) :
    ‖cutShift _ mη' (-h) (radialObs i v) - radialObs i (cutShift _ mη' (-h) v)‖^2 ≤
      4*Cη^2*‖h‖^2 * ∫ z, ‖v z‖^2/‖z‖^2 := by
  have tr := (measurePreserving_add_right volY (-h)).quasiMeasurePreserving.tendsto_ae
  have pt : ∀ᵐ y ∂volY, ‖(cutShift _ mη' (-h) (radialObs i v) - radialObs i (cutShift _ mη' (-h) v)) y‖^2 ≤
      4*Cη^2*‖h‖^2 * (‖v (y-h)‖^2/‖y-h‖^2) := by
    filter_upwards [Lp.coeFn_sub (cutShift _ mη' (-h) (radialObs i v)) (radialObs i (cutShift _ mη' (-h) v)),
      cutShift_ae _ mη' (-h) (radialObs i v), radialObs_ae i (cutShift _ mη' (-h) v),
      cutShift_ae _ mη' (-h) v, (radialObs_ae i v).comp_tendsto tr, (volume : Measure Phys).ae_ne h] with y e1 e2 e3 e4 e5 ne
    simp only [Function.comp_apply] at e5
    rw [e1,Pi.sub_apply,e2,e3,e4,e5,←sub_eq_add_neg,Complex.coe_smul,Complex.coe_smul,smul_smul,smul_smul,
      ←sub_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have z0 : y-h ≠ 0 := sub_ne_zero.mpr ne
    have nz : 0 < ‖y-h‖ := norm_pos_iff.mpr z0
    have d := radialComponent_sub_le i (p:=y) z0
    rw [sub_sub_cancel] at d
    have d' : |radialComponent 0 i (y-h) - radialComponent 0 i y| ≤ 2*‖h‖/‖y-h‖ := by
      rwa [abs_sub_comm]
    have c : (η (y-h)*radialComponent 0 i (y-h) - radialComponent 0 i y*η (y-h))^2 ≤
        Cη^2*(2*‖h‖/‖y-h‖)^2 := by
      rw [show η (y-h)*radialComponent 0 i (y-h) - radialComponent 0 i y*η (y-h) =
        η (y-h)*(radialComponent 0 i (y-h) - radialComponent 0 i y) by ring,mul_pow]
      have h1 : η (y-h)^2 ≤ Cη^2 := sq_le_sq' (by linarith [neg_abs_le (η (y-h)), hη (y-h)])
        (le_of_abs_le (hη (y-h)))
      have h2 : (radialComponent 0 i (y-h) - radialComponent 0 i y)^2 ≤ (2*‖h‖/‖y-h‖)^2 :=
        sq_le_sq' (by linarith [neg_abs_le (radialComponent 0 i (y-h) - radialComponent 0 i y)])
          (le_of_abs_le d')
      exact mul_le_mul h1 h2 (sq_nonneg _) ((sq_nonneg _).trans h1)
    calc _ ≤ Cη^2*(2*‖h‖/‖y-h‖)^2 * ‖v (y-h)‖^2 := by gcongr
      _ = _ := by field_simp; ring
  have sqI : Integrable (fun y => ‖(cutShift _ mη' (-h) (radialObs i v) - radialObs i (cutShift _ mη' (-h) v)) y‖^2) volY :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [norm_sq_eq_integral]
  refine (integral_mono_ae sqI ((hv.comp_sub_right h).const_mul _) pt).trans_eq ?_
  rw [integral_const_mul,integral_sub_right_eq_self (fun z => ‖v z‖^2/‖z‖^2) h]

end commutator

universe v

variable {Q : Type*} {K : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section graph

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
  (η : Phys → ℝ) (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) (off : ∀ y∉Y, η y=0) (h : Phys)
  (sη' : ContDiff ℝ ∞ (fun y => η (y-h))) (cη' : HasCompactSupport (fun y => η (y-h)))
  (off' : ∀ y∉Y, η (y-h)=0)

omit [CompleteSpace Q] in
/-- The kinetic pairing moves the shift exactly. -/
theorem kinetic_inner_graphShift (a w : graph (embed E mY)) :
    inner ℂ ((supportedChart E inj mY).kinetic a) ((supportedChart E inj mY).kinetic (graphShift E mY η sη cη off h w)) =
      inner ℂ ((supportedChart E inj mY).kinetic (graphShift E mY _ sη' cη' off' (-h) a)) ((supportedChart E inj mY).kinetic w) := by
  have e1 := graphShift_kinetic E mY η sη cη off h inj w
  have e2 := graphShift_kinetic E mY _ sη' cη' off' (-h) inj a
  refine (congrArg (inner ℂ _) e1).trans ((inner_cutShift η h (cutMul η sη cη) (cutMul _ sη' cη') _ _).trans ?_)
  exact congrArg (fun z => inner ℂ z _) e2.symm

omit [CompleteSpace Q] in
/-- The y-gradient pairing moves the shift up to the two Leibniz terms of the cutoff. -/
theorem dy_inner_graphShift (i : Fin 3) (a w : graph (embed E mY)) :
    inner ℂ ((supportedChart E inj mY).dy i a) ((supportedChart E inj mY).dy i (graphShift E mY η sη cη off h w)) =
      inner ℂ ((supportedChart E inj mY).dy i (graphShift E mY _ sη' cη' off' (-h) a)) ((supportedChart E inj mY).dy i w) +
      inner ℂ ((supportedChart E inj mY).dy i a) (scalarMul _ (cutDerivMul η sη cη i) (yShift h ((supportedChart E inj mY).kinetic w))) -
      inner ℂ (scalarMul _ (cutDerivMul _ sη' cη' i) (yShift (-h) ((supportedChart E inj mY).kinetic a))) ((supportedChart E inj mY).dy i w) := by
  have e1 := graphShift_dy E mY η sη cη off h inj w i
  have e2 := graphShift_dy E mY _ sη' cη' off' (-h) inj a i
  have l1 : inner ℂ ((supportedChart E inj mY).dy i a) ((supportedChart E inj mY).dy i (graphShift E mY η sη cη off h w)) =
      inner ℂ ((supportedChart E inj mY).dy i a) (cutShift _ (cutMul η sη cη) h ((supportedChart E inj mY).dy i w)) +
      inner ℂ ((supportedChart E inj mY).dy i a) (scalarMul _ (cutDerivMul η sη cη i) (yShift h ((supportedChart E inj mY).kinetic w))) :=
    (congrArg (inner ℂ _) e1).trans (inner_add_right _ _ _)
  have l2 : inner ℂ ((supportedChart E inj mY).dy i a) (cutShift _ (cutMul η sη cη) h ((supportedChart E inj mY).dy i w)) =
      inner ℂ (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).dy i a)) ((supportedChart E inj mY).dy i w) :=
    inner_cutShift η h (cutMul η sη cη) (cutMul _ sη' cη') _ _
  have l3 : inner ℂ ((supportedChart E inj mY).dy i (graphShift E mY _ sη' cη' off' (-h) a)) ((supportedChart E inj mY).dy i w) =
      inner ℂ (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).dy i a)) ((supportedChart E inj mY).dy i w) +
      inner ℂ (scalarMul _ (cutDerivMul _ sη' cη' i) (yShift (-h) ((supportedChart E inj mY).kinetic a))) ((supportedChart E inj mY).dy i w) :=
    (congrArg (fun z => inner ℂ z _) e2).trans (inner_add_left _ _ _)
  linear_combination l1 + l2 - l3

omit [CompleteSpace Q] in
/-- The drift pairing moves the shift up to the commutator of the reverse shift with the unit
direction and a Leibniz term of the cutoff. -/
theorem drift_inner_graphShift (a w : graph (embed E mY)) :
    inner ℂ ((supportedChart E inj mY).kinetic a) (radialVelocity 0 (fun i => (supportedChart E inj mY).dy i (graphShift E mY η sη cη off h w))) =
      inner ℂ ((supportedChart E inj mY).kinetic (graphShift E mY _ sη' cη' off' (-h) a)) (radialVelocity 0 (fun i => (supportedChart E inj mY).dy i w)) +
      (∑ i, inner ℂ (cutShift _ (cutMul _ sη' cη') (-h) (radialObs i ((supportedChart E inj mY).kinetic a)) -
          radialObs i (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).kinetic a))) ((supportedChart E inj mY).dy i w)) +
      ∑ i, inner ℂ ((supportedChart E inj mY).kinetic a)
        (radialObs i (scalarMul _ (cutDerivMul η sη cη i) (yShift h ((supportedChart E inj mY).kinetic w)))) := by
  have hL : inner ℂ ((supportedChart E inj mY).kinetic a) (radialVelocity 0 (fun i => (supportedChart E inj mY).dy i (graphShift E mY η sη cη off h w))) =
      ∑ i, inner ℂ ((supportedChart E inj mY).kinetic a) (radialObs i ((supportedChart E inj mY).dy i (graphShift E mY η sη cη off h w))) :=
    (congrArg (inner ℂ _) (radialVelocity_eq_sum _)).trans (inner_sum _ _ _)
  have hR : inner ℂ ((supportedChart E inj mY).kinetic (graphShift E mY _ sη' cη' off' (-h) a)) (radialVelocity 0 (fun i => (supportedChart E inj mY).dy i w)) =
      ∑ i, inner ℂ (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).kinetic a)) (radialObs i ((supportedChart E inj mY).dy i w)) :=
    (congrArg (fun z => inner ℂ z _) (graphShift_kinetic E mY _ sη' cη' off' (-h) inj a)).trans
      ((congrArg (inner ℂ _) (radialVelocity_eq_sum _)).trans (inner_sum _ _ _))
  have term (i : Fin 3) : inner ℂ ((supportedChart E inj mY).kinetic a) (radialObs i ((supportedChart E inj mY).dy i (graphShift E mY η sη cη off h w))) =
      inner ℂ (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).kinetic a)) (radialObs i ((supportedChart E inj mY).dy i w)) +
      inner ℂ (cutShift _ (cutMul _ sη' cη') (-h) (radialObs i ((supportedChart E inj mY).kinetic a)) -
          radialObs i (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).kinetic a))) ((supportedChart E inj mY).dy i w) +
      inner ℂ ((supportedChart E inj mY).kinetic a) (radialObs i (scalarMul _ (cutDerivMul η sη cη i) (yShift h ((supportedChart E inj mY).kinetic w)))) := by
    have e := graphShift_dy E mY η sη cη off h inj w i
    have t1 : inner ℂ ((supportedChart E inj mY).kinetic a) (radialObs i ((supportedChart E inj mY).dy i (graphShift E mY η sη cη off h w))) =
        inner ℂ ((supportedChart E inj mY).kinetic a) (radialObs i (cutShift _ (cutMul η sη cη) h ((supportedChart E inj mY).dy i w))) +
        inner ℂ ((supportedChart E inj mY).kinetic a) (radialObs i (scalarMul _ (cutDerivMul η sη cη i) (yShift h ((supportedChart E inj mY).kinetic w)))) :=
      (congrArg (fun z => inner ℂ ((supportedChart E inj mY).kinetic a) (radialObs i z)) e).trans
        ((congrArg (inner ℂ _) (map_add _ _ _)).trans (inner_add_right _ _ _))
    have t2 : inner ℂ ((supportedChart E inj mY).kinetic a) (radialObs i (cutShift _ (cutMul η sη cη) h ((supportedChart E inj mY).dy i w))) =
        inner ℂ (radialObs i ((supportedChart E inj mY).kinetic a)) (cutShift _ (cutMul η sη cη) h ((supportedChart E inj mY).dy i w)) :=
      (inner_radialObs i _ _).symm
    have t3 : inner ℂ (radialObs i ((supportedChart E inj mY).kinetic a)) (cutShift _ (cutMul η sη cη) h ((supportedChart E inj mY).dy i w)) =
        inner ℂ (cutShift _ (cutMul _ sη' cη') (-h) (radialObs i ((supportedChart E inj mY).kinetic a))) ((supportedChart E inj mY).dy i w) :=
      inner_cutShift η h (cutMul η sη cη) (cutMul _ sη' cη') _ _
    have t4 : inner ℂ (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).kinetic a)) (radialObs i ((supportedChart E inj mY).dy i w)) =
        inner ℂ (radialObs i (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).kinetic a))) ((supportedChart E inj mY).dy i w) :=
      (inner_radialObs i _ _).symm
    have t5 := inner_sub_left (𝕜 := ℂ) (cutShift _ (cutMul _ sη' cη') (-h) (radialObs i ((supportedChart E inj mY).kinetic a)))
      (radialObs i (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).kinetic a))) ((supportedChart E inj mY).dy i w)
    linear_combination t1 + t2 + t3 - t4 - t5
  refine hL.trans ((Finset.sum_congr rfl fun i _ => term i).trans ?_)
  refine (Finset.sum_add_distrib.trans (congrArg (· + _) Finset.sum_add_distrib)).trans ?_
  exact congrArg (fun z => z + _ + _) hR.symm

end graph

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
