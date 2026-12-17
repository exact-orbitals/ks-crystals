import ThermalCrystals.Ground.GenericAngularTransverseMask
import ThermalCrystals.Ground.GenericAngularExteriorPlateau

/-! # The nested mask identities on the original transverse Hilbert space -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

/-- Wherever the inner cutoff is nonzero, the outer cutoff is locally one. -/
theorem cutoffPartial_plateau {a b : Phys → ℝ} (hb : Continuous b)
    (fix : ∀ y, a y*b y=b y) (i : Fin 3) (y : Phys) : b y*cutoffPartial a i y=0 := by
  by_cases h : b y=0
  · simp [h]
  have near : a =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [hb.continuousAt.eventually_ne h] with z hz
    apply (mul_left_inj' hz).mp
    simpa only [one_mul] using fix z
  have e := near.fderiv_eq (𝕜 := ℝ)
  simp [cutoffPartial,e]

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace Q] in
/-- On the actual space of square-integrable transverse columns the outer mask
acts as the identity on inner-masked columns. Its three transverse derivatives
are killed by the inner mask. -/
theorem nested_mask_values (E : Q →L[ℂ] K) (inj : Function.Injective E)
    {Y : Set Phys} (mY : MeasurableSet Y) (P R : Q →L[ℂ] Q) (A B : K →L[ℂ] K)
    (p : ∀ q, E (P q)=A (E q)) (r : ∀ q, E (R q)=B (E q))
    (sa : A.adjoint=A) (sb : B.adjoint=B)
    (a b : Phys → ℝ) (da : ContDiff ℝ ∞ a) (db : ContDiff ℝ ∞ b)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b)
    (fix : ∀ y, a y*b y=b y) (ab : ∀ u, A (B u)=B u) :
    let O := mask E inj mY P A p sa a da ca
    let I := mask E inj mY R B r sb b db cb
    (∀ u, O.value (I.value u)=I.value u) ∧ (∀ i u, I.value (O.derivative i u)=0) := by
  intro O I
  constructor
  · intro u
    apply Lp.ext
    filter_upwards [mask_value_ae E inj mY P A p sa a da ca (I.value u),
      mask_value_ae E inj mY R B r sb b db cb u] with y out inn
    change (O.value (I.value u)) y = a y • A ((I.value u) y) at out
    change (I.value u) y=b y • B (u y) at inn
    rw [out,inn,ContinuousLinearMap.map_smul_of_tower,smul_smul,fix,ab]
  · intro i u
    apply Lp.ext
    filter_upwards [mask_value_ae E inj mY R B r sb b db cb (O.derivative i u),
      mask_derivative_ae E inj mY P A p sa a da ca i u,
      (Lp.coeFn_zero K 2 (volume : Measure Phys))] with y inn out hz
    change (I.value (O.derivative i u)) y=b y • B ((O.derivative i u) y) at inn
    change (O.derivative i u) y=cutoffPartial a i y • A (u y) at out
    rw [inn,out,hz,ContinuousLinearMap.map_smul_of_tower,smul_smul,
      cutoffPartial_plateau db.continuous fix,zero_smul]
    rfl

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
