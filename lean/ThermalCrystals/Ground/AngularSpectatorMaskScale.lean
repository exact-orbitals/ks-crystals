module

public import ThermalCrystals.Ground.MultiplierPeriodicSymbol
public import ThermalCrystals.Ground.TwoTagExteriorEnergy

/-! # Scaling of the spectator cutoff Hessian -/

@[expose] public noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Real
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier
/-- Subtracting one from the single-centre factor makes its reference profile
compactly supported on a fixed cube, before the radius and lattice map enter. -/
def holeProfile (z : CoordVector) : ℝ := Real.cos (π/2 * ∏ i, holeStep ((z i)^2))-1

theorem holeProfile_smooth : ContDiff ℝ ∞ holeProfile := by
  apply ContDiff.sub _ contDiff_const
  apply Real.contDiff_cos.comp
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  exact fun i _ => holeStep_contDiff.comp ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i).contDiff.pow 2)

theorem holeProfile_compact : HasCompactSupport holeProfile := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:CoordVector) 8) (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  by_contra! bad
  have high : 64≤(z i)^2 := by
    rw [←sq_abs]
    nlinarith [show 8 < |z i| from bad]
  have zero : (∏ k, holeStep ((z k)^2))=0 := Finset.prod_eq_zero (Finset.mem_univ i) (holeStep_of_ge high)
  exact hz (by simp [holeProfile,zero])

theorem exists_two_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ B ≥ (0:ℝ), ∀ z : E, ‖fderiv ℝ f z‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B := by
  let d := fderiv ℝ f
  let dd := fderiv ℝ d
  have ds : ContDiff ℝ ∞ d := hs.fderiv_right (by simp)
  have sc : HasCompactSupport d := hc.fderiv ℝ
  have scc : HasCompactSupport dd := sc.fderiv ℝ
  have boundedD : ∃ A : ℝ, ∀ z : E, ‖d z‖≤A := HasCompactSupport.exists_bound_of_continuous (f:=d) sc ds.continuous
  have boundedDD : ∃ B : ℝ, ∀ z : E, ‖dd z‖≤B := HasCompactSupport.exists_bound_of_continuous (f:=dd) scc (ContDiff.continuous_fderiv (f:=d) ds (by decide))
  obtain ⟨A,hA⟩ := boundedD
  obtain ⟨B,hB⟩ := boundedDD
  exact ⟨max (max A B) 0,le_max_right _ _,fun x => ⟨(hA x).trans ((le_max_left A B).trans (le_max_left _ 0)),
    (hB x).trans ((le_max_right A B).trans (le_max_left _ 0))⟩⟩

/-- The periodic sine coordinates along the displacement line. -/
def sineCoordinates (δ : ℝ) (u v : CoordVector) (t : ℝ) : CoordVector :=
  fun i => Real.sin (π*(u i+t*v i))/δ
/-- The first derivative of the sine coordinates along the displacement line. -/
private def oscD (δ : ℝ) (u v : CoordVector) (t : ℝ) : CoordVector :=
  fun i => Real.cos (π*(u i+t*v i))*(π*v i)/δ
/-- The second derivative of the sine coordinates along the displacement line. -/
private def oscDD (δ : ℝ) (u v : CoordVector) (t : ℝ) : CoordVector :=
  fun i => -Real.sin (π*(u i+t*v i))*(π*v i)^2/δ

private theorem osc_jets (δ : ℝ) (u v : CoordVector) (t : ℝ) :
    HasDerivAt (sineCoordinates δ u v) (oscD δ u v t) t ∧ HasDerivAt (oscD δ u v) (oscDD δ u v t) t := by
  have phase (i : Fin 3) : HasDerivAt (fun s => π*(u i+s*v i)) (π*v i) t := by
    simpa using ((((hasDerivAt_id t).mul_const (v i)).const_add (u i)).const_mul π)
  constructor
  · apply hasDerivAt_pi.mpr
    exact fun i => ((phase i).sin.div_const δ)
  · apply hasDerivAt_pi.mpr
    intro i
    simpa only [oscD,oscDD,pow_two,mul_assoc] using (((phase i).cos.mul_const (π*v i)).div_const δ)

private theorem osc_bounds {δ : ℝ} (hd : 0<δ) (u v : CoordVector) (t : ℝ) :
    ‖oscD δ u v t‖ ≤ π*‖v‖/δ ∧ ‖oscDD δ u v t‖ ≤ (π*‖v‖)^2/δ := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simp only [oscD,Real.norm_eq_abs,abs_div,abs_of_pos hd,abs_mul,abs_of_pos Real.pi_pos]
    calc _ ≤ 1*(π*‖v‖)/δ := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact norm_le_pi_norm v i
         _ = _ := by ring
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simp only [oscDD,Real.norm_eq_abs,abs_div,abs_of_pos hd,abs_mul,abs_neg,abs_pow,abs_of_pos Real.pi_pos]
    calc _ ≤ 1*(π*‖v‖)^2/δ := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact norm_le_pi_norm v i
         _ = _ := by ring

/-- The scaled spectator mask evaluated along a straight line. -/
def holeFactorAlong (δ : ℝ) (u v : CoordVector) (t : ℝ) := holeProfile (sineCoordinates δ u v t)+1

theorem holeFactorAlong_eq_zero {δ : ℝ} (hd : 1≤δ) (u v : CoordVector) (t : ℝ) :
    holeFactorAlong δ u v t=0 := by
  have he (i : Fin 3) : holeStep ((sineCoordinates δ u v t i)^2)=1 := by
    apply holeStep_of_le
    change (Real.sin _/δ)^2 ≤ _
    rw [div_pow,div_le_iff₀ (by positivity)]
    nlinarith [Real.sin_sq_le_one (π*(u i+t*v i)),sq_nonneg (δ-1)]
  simp [holeFactorAlong,holeProfile,he,Real.cos_pi_div_two]

theorem holeFactorAlong_derivatives {δ B : ℝ} (hd : 0<δ) (small : δ≤1)
    (bound : ∀ z, ‖fderiv ℝ holeProfile z‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ holeProfile) z‖ ≤ B)
    (u v : CoordVector) (t : ℝ) :
    let f := holeFactorAlong δ u v
    let ρ := π*‖v‖/δ
    |f t| ≤ 1 ∧ |deriv f t| ≤ B*ρ ∧ |deriv (deriv f) t| ≤ (2*B)*ρ^2 := by
  intro f ρ
  let z := sineCoordinates δ u v
  let d := oscD δ u v
  let dd := oscDD δ u v
  let A := fderiv ℝ holeProfile
  let H := fderiv ℝ A
  have DA (x : ℝ) : HasDerivAt f (A (z x) (d x)) x :=
    ((holeProfile_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x (osc_jets δ u v x).1).add_const 1
  have eqn : deriv f = fun x => A (z x) (d x) := funext fun x => (DA x).deriv
  have dA : HasDerivAt (fun x => A (z x)) (H (z t) (d t)) t :=
    (((holeProfile_smooth.fderiv_right (m:=1) (by simp)).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
      (osc_jets δ u v t).1
  have dh := (dA.clm_apply (osc_jets δ u v t).2).deriv
  have ds : ‖d t‖ ≤ ρ := (osc_bounds hd u v t).1
  have dds : ‖dd t‖ ≤ ρ^2 := by
    refine (osc_bounds hd u v t).2.trans ?_
    rw [show ρ^2=(π*‖v‖)^2/δ^2 by simp [ρ,div_pow]]
    gcongr
    nlinarith
  have B0 := (norm_nonneg _).trans (bound (z t)).1
  refine ⟨?_,?_,?_⟩
  · simpa only [f,holeFactorAlong,holeProfile,sub_add_cancel] using (Real.abs_cos_le_one (π/2*∏ i, holeStep ((z t i)^2)))
  · change ‖deriv f t‖ ≤ _
    rw [(DA t).deriv]
    exact ((A (z t)).le_opNorm _).trans (mul_le_mul (bound _).1 ds (norm_nonneg _) B0)
  · change ‖deriv (deriv f) t‖ ≤ _
    rw [eqn,dh]
    apply (norm_add_le ..).trans
    calc _ ≤ (B*ρ)*ρ+B*ρ^2 := by
            apply add_le_add
            · exact ((H (z t) (d t)).le_opNorm _).trans (mul_le_mul (((H (z t)).le_opNorm _).trans
                (mul_le_mul (bound _).2 ds (norm_nonneg _) B0)) ds (norm_nonneg _) (mul_nonneg B0 ((norm_nonneg _).trans ds)))
            · exact ((A (z t)).le_opNorm _).trans (mul_le_mul (bound _).1 dds (norm_nonneg _) B0)
         _ = _ := by ring


theorem holeFactor_eq_along (S : Lattice) (c θ : Cell) (δ : ℝ) (e : Phys) :
    ∃ u : CoordVector, ∀ t : ℝ, holeFactor c δ (greenProjection S (t • e)+θ) =
      holeFactorAlong δ u (toCoordCLM S e) t := by
  obtain ⟨x,rfl⟩ := (greenProjection_openQuotient S).surjective θ
  obtain ⟨a,rfl⟩ : ∃ a : CoordVector, (fun i => (a i : UnitAddCircle))=c :=
    ⟨fun i => Classical.choose (QuotientAddGroup.mk_surjective (c i)),
      funext fun i => Classical.choose_spec (QuotientAddGroup.mk_surjective (c i))⟩
  let u : CoordVector := fun k => toCoordCLM S x k-a k
  refine ⟨u,fun t => ?_⟩
  rw [←greenProjection_add]
  change Real.cos (π/2*holeBox _ δ (S.lift id (t • e+x)))=_
  rw [holeBox_lift]
  simp only [holeFactorAlong,holeProfile,sub_add_cancel]
  apply congrArg Real.cos
  apply congrArg ((π/2)*·)
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg holeStep
  simp only [sineCoordinates,div_pow,map_add,Pi.add_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  congr 3
  dsimp [u]
  ring

end ThermalCrystals.Ground
