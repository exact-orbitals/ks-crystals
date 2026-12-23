module

public import ThermalCrystals.Ground.RetainedLowerSource
public import ThermalCrystals.Ground.SupercellGreenHessian
public import ThermalCrystals.Ground.RadialTransfer
public import ThermalCrystals.Ground.AxisRescalingCriterion
public import ThermalCrystals.Ground.AxisRescalingGrowth
public import ThermalCrystals.Ground.CornerEvenAxis

/-! # The odd mode at `X = 0` after subtraction of the explicit solutions

The odd part of the mode of degree `q` vanishes at `X = 0`. After subtraction of the radial
primitive and of the particular solution, the remainder is a multiple of `(u · y) ‖y‖⁵` there. Since
this is not a polynomial, the remainder does not solve an equation with an error of order `o(T⁴)`.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport AxisBootstrap FactorizedCorner
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

/-- Every limit is radial in the first tag. -/
theorem value_radial (d : ℕ) (hd : d ≤ U.q + 2) (a : Fin (2*d+1)) (τ : TestIndex) :
    TagRadialOn (P.value d a τ) univ := by
  intro x x' y _ h
  have lim := tendstoLocallyUniformlyOn_univ.mpr (P.value_tendsto d hd a τ)
  apply tendsto_nhds_unique (lim.tendsto_at (mem_univ (x,y)))
  apply (lim.tendsto_at (mem_univ (x',y))).congr
  intro n
  apply congrArg (fun w => inner ℂ ((P.space n).evaluation (P.test n τ)) w)
  have J := P.jets n d hd a
  obtain ⟨p,hp⟩ := J.mode_radial
  obtain ⟨_,_,embed⟩ := mixed_pointValue (2*d+3) 3 (d+4) 2 (by omega) (by decide)
  obtain ⟨hc,hae,_⟩ := embed _ _ J.mode_jet
  have cont : Continuous (P.toModeChart.modeValue n d a) := hc
  refine eq_of_norm_eq_of_ae_radial (m := 2*d+3) (a := ‖x'‖+1) (b := ‖y‖+1)
    (z := (x',y)) (z' := (x,y)) cont.continuousOn p ?_
    ⟨mem_ball_zero_iff.mpr (by linarith),mem_ball_zero_iff.mpr (by linarith)⟩ h.symm rfl
  filter_upwards [hae,hp] with z hz he _
  exact hz.trans he

/-- The coefficient of `∂_j` of the harmonic polynomial with the traces of the leading degree, for
the norming component and without the exponential factor in `y`. -/
def projectedTrace (τ : TestIndex) (j : Fin 3) (y : Phys) : ℂ :=
  Real.exp (-centreCharge M U.nucleus * ‖y‖) •
    ∑ a, (harmonicGradCoeff U.q a P.component j : ℂ) * P.value (U.q+1) a τ (0,y)

/-- The Hessian of the pair potential applied to the projected trace at the second nucleus. -/
def dipole : Fin 3 → ℂ :=
  leadingTraceDipole (cartesianHessian (fun z : Phys => ‖z‖⁻¹) (c-U.nucleus))
    (P.projectedTrace ([],false))

/-- The component of the dipole in the norming direction is bounded below. -/
theorem dipole_lowerBound : P.lowerBound ≤ (P.dipole P.direction).re := by
  let i := P.direction
  let H := cartesianHessian (fun z : Phys => ‖z‖⁻¹) (c-U.nucleus)
  let h := fun n j => (U.seq.ensemble (P.index n)).twoHolePairHessian
    (P.green n) c U.nucleus i j
  let F := fun n j => inner ℂ ((P.space n).evaluation (P.test n ([],false)))
    (P.toModeChart.gradientValue n P.component j 0)
  obtain ⟨A,hA,agree⟩ := pairHessian_limit Λ c U.nucleus U.ne_centre.symm
  have size := U.seq.size_tendsto.comp P.index_mono.tendsto_atTop
  have hrow (j : Fin 3) : Tendsto (fun n => (h n j : ℂ)) atTop (𝓝 (H i j : ℂ)) := by
    have hc : Continuous (fun B : Matrix (Fin 3) (Fin 3) ℝ => B i j) :=
      (continuous_apply j : Continuous (fun v : Fin 3 → ℝ => v j)).comp (continuous_apply i)
    have hreal : Tendsto (fun n => h n j) atTop (𝓝 (H i j)) := by
      refine ((hc.tendsto H).comp (hA.comp size)).congr' ?_
      filter_upwards [size.eventually agree] with n hn
      exact hn (U.seq.size_pos (P.index n)) (U.seq.ensemble (P.index n)) (P.green n) i j
    exact (Complex.continuous_ofReal.tendsto (H i j)).comp hreal
  have hF (j : Fin 3) : Tendsto (fun n => F n j) atTop (𝓝 (P.projectedTrace ([],false) j 0)) := by
    simp only [F, ModeChart.gradientValue, inner_sum, inner_smul_right, projectedTrace,
      norm_zero, mul_zero, Real.exp_zero, one_smul]
    refine tendsto_finsetSum Finset.univ fun a _ => tendsto_const_nhds.mul ?_
    exact (tendstoLocallyUniformlyOn_univ.mpr
      (P.value_tendsto (U.q+1) (by omega) a ([],false))).tendsto_at (mem_univ (0,0))
  have hlim : Tendsto (fun n => ∑ j : Fin 3, (h n j : ℂ) * F n j) atTop (𝓝 (P.dipole i)) :=
    tendsto_finsetSum Finset.univ (fun j _ => (hrow j).mul (hF j))
  apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim)
  exact Eventually.of_forall fun n => by
    simpa only [inner_sum, inner_smul_right, Function.comp_apply, h, F, i] using P.norming n

/-- The coupling for the test `Ξ`: the force between the two held electrons times the projected
traces, plus the projected traces paired with `Ξ` times the derivatives of the potential of the
first tag. -/
def coupling (y : Phys) : ℂ :=
  ∑ j : Fin 3,
    ((fderiv ℝ (fun z : Phys => ‖z‖⁻¹) (c-U.nucleus-y) (EuclideanSpace.single j 1) : ℂ) *
      P.projectedTrace ([],false) j y +
      P.projectedTrace ([(false,⟨1,fun _ => j⟩)],false) j y)

/-- The odd part of the mode of degree `q` without its exponential factors, minus the radial
primitive times the odd coupling and minus the particular solution. -/
def axisRemainder (z : Chart U.q) : ℂ :=
  let Z := centreCharge M c
  let ζ := centreCharge M U.nucleus
  let n := 2*U.q+3
  let r := ‖z.1‖
  let s := ‖z.2‖
  let v := P.value U.q P.component ([],false)
  let a := Real.exp (-(twoHoleKappa Z U.q*r + ζ*s)) • ((v z - v (z.1,-z.2)) / 2)
  let D := (P.coupling z.2 - P.coupling (-z.2)) / 2
  let star := (ζ * (-(degreeFourCoeff n/2)*r^4*s + degreeTwoCoeff n/18*r^2*s^3 - s^5/360)) •
    corner_dipole P.dipole z.2
  a - solutionFactor n Z (twoHoleKappa Z (U.q+1)) r • D - star

/-- On the axis both the lower mode and the radial primitive vanish. -/
theorem axisRemainder_axis (y : Phys) (hy : y ∈ ball (0 : Phys) P.r) :
    P.axisRemainder (0,y) =
      (centreCharge M U.nucleus*‖y‖^5/360) • corner_dipole P.dipole y := by
  have hn : -y ∈ ball (0 : Phys) P.r := by simpa only [mem_ball_zero_iff,norm_neg] using hy
  have e (s : ℝ) (w : ℂ) : -((centreCharge M U.nucleus * (-(s ^ 5 / 360))) • w) =
      (centreCharge M U.nucleus * s ^ 5 / 360) • w := by module
  simpa [axisRemainder, solutionFactor, P.value_axis U.q le_rfl P.component ([],false) y hy,
    P.value_axis U.q le_rfl P.component ([],false) (-y) hn] using e ‖y‖ (corner_dipole P.dipole y)

theorem continuous_projectedTrace (τ : TestIndex) (j : Fin 3) :
    Continuous (P.projectedTrace τ j) := by
  unfold projectedTrace
  have hExp : Continuous (fun y : Phys => Real.exp (-centreCharge M U.nucleus * ‖y‖)) :=
    Real.continuous_exp.comp (continuous_norm.const_mul _)
  have hSum : Continuous (fun y : Phys => ∑ a : Fin (2*(U.q+1)+1),
      (harmonicGradCoeff U.q a P.component j : ℂ) * P.value (U.q+1) a τ (0,y)) :=
    continuous_finsetSum _ fun a _ => continuous_const.mul
      ((P.value_continuous (U.q+1) (by omega) a τ).comp (continuous_const.prodMk continuous_id))
  exact hExp.smul hSum

private theorem coupling_continuousAt (y : Phys) (hy : ‖y‖ < ‖c-U.nucleus‖) :
    ContinuousAt P.coupling y := by
  have ne : c-U.nucleus-y ≠ 0 := sub_ne_zero.mpr fun h => hy.ne (congrArg norm h.symm)
  have smooth : ContDiffAt ℝ ∞ (fun x : Phys => ‖x‖⁻¹) (c-U.nucleus-y) :=
    (contDiffAt_norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)
  unfold coupling ContinuousAt
  refine tendsto_finsetSum Finset.univ fun j _ => ?_
  have hpartial : ContinuousAt (fun x : Phys => fderiv ℝ (fun z : Phys => ‖z‖⁻¹)
      x (EuclideanSpace.single j 1)) (c-U.nucleus-y) :=
    ((smooth.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).continuousAt
  have hg : ContinuousAt (fun w : Phys => fderiv ℝ (fun z : Phys => ‖z‖⁻¹)
      (c-U.nucleus-w) (EuclideanSpace.single j 1)) y :=
    hpartial.comp (show ContinuousAt (fun w : Phys => c-U.nucleus-w) y by fun_prop)
  exact (((Complex.continuous_ofReal.continuousAt.comp hg).mul
    (P.continuous_projectedTrace ([],false) j).continuousAt).add
    (P.continuous_projectedTrace ([(false,⟨1,fun _ => j⟩)],false) j).continuousAt)

set_option maxHeartbeats 1000000 in
theorem axisRemainder_continuous {T : ℝ} (hT : T < ‖c-U.nucleus‖) :
    ContinuousOn P.axisRemainder (closedBall 0 T) := by
  intro z hz
  have hy : ‖z.2‖ < ‖c-U.nucleus‖ :=
    (norm_snd_le z).trans_lt ((mem_closedBall_zero_iff.mp hz).trans_lt hT)
  have hc := P.coupling_continuousAt z.2 hy
  have hn := P.coupling_continuousAt (-z.2) (by simpa using hy)
  let Z := centreCharge M c
  let ζ := centreCharge M U.nucleus
  let n := 2*U.q+3
  have hr : Continuous (fun w : Chart U.q => ‖w.1‖) := continuous_norm.comp continuous_fst
  have hs : Continuous (fun w : Chart U.q => ‖w.2‖) := continuous_norm.comp continuous_snd
  have hflip : Continuous (fun w : Chart U.q => (w.1,-w.2)) :=
    continuous_fst.prodMk continuous_snd.neg
  have hv : Continuous (fun w : Chart U.q => P.value U.q P.component ([],false) w) :=
    P.value_continuous U.q (by omega) P.component ([],false)
  have hGauge := Real.continuous_exp.comp ((hr.const_mul (twoHoleKappa Z U.q)).add
    (hs.const_mul ζ)).neg
  have hD : ContinuousAt (fun w : Chart U.q => (P.coupling w.2 - P.coupling (-w.2)) / 2) z :=
    ((hc.comp continuous_snd.continuousAt).sub (hn.comp_of_eq continuous_snd.neg.continuousAt rfl)).div_const 2
  have hRadial : Continuous (fun w : Chart U.q =>
      solutionFactor n Z (twoHoleKappa Z (U.q+1)) ‖w.1‖) := by
    unfold solutionFactor
    exact ((hr.pow 4).const_mul _).add ((hr.pow 5).const_mul _)
  have hStar : Continuous (fun w : Chart U.q => ζ * (-(degreeFourCoeff n/2)*‖w.1‖^4*‖w.2‖ +
      degreeTwoCoeff n/18*‖w.1‖^2*‖w.2‖^3 - ‖w.2‖^5/360)) :=
    (((((hr.pow 4).const_mul _).mul hs).add (((hr.pow 2).const_mul _).mul (hs.pow 3))).sub
      ((hs.pow 5).div_const 360)).const_mul ζ
  have hDipole : Continuous (fun w : Chart U.q => corner_dipole P.dipole w.2) :=
    (corner_dipole P.dipole).continuous.comp continuous_snd
  apply ContinuousAt.continuousWithinAt
  unfold axisRemainder
  exact ((hGauge.smul ((hv.sub (hv.comp hflip)).div_const 2)).continuousAt.sub
    (hRadial.continuousAt.smul hD)).sub (hStar.smul hDipole).continuousAt

theorem axisRemainder_radial (T : ℝ) : TagRadialOn P.axisRemainder (closedBall 0 T) := by
  intro x x' y _ he
  have hr := P.value_radial U.q (by omega) P.component ([],false)
  simp only [axisRemainder, he, hr x x' y (mem_univ _) he, hr x x' (-y) (mem_univ _) he]

private theorem sixth_scale {ζ : ℝ} {u : Fin 3 → ℂ}
    (y : Phys) {t : ℝ} (ht : 0 < t) :
    (ζ*‖t • y‖^5/360) • corner_dipole u (t • y) =
      t^6 • ((ζ*‖y‖^5/360) • corner_dipole u y) := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, map_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Along each ray the remainder at `X = 0`, divided by the sixth power of the distance, converges
to the value of `(ζ ‖y‖⁵ / 360) (u · y)`. -/
theorem axisRemainder_ray (y : Phys) :
    Tendsto (fun t : ℝ => (t^(6:ℝ))⁻¹ • P.axisRemainder (0,t • y))
      (𝓝[>] 0) (𝓝 ((centreCharge M U.nucleus*‖y‖^5/360) • corner_dipole P.dipole y)) := by
  have lim : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 (0 : Phys)) := by
    have hc : Continuous (fun t : ℝ => t • y) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [lim.eventually (ball_mem_nhds _ P.r_pos), self_mem_nhdsWithin] with t h ht
  change 0 < t at ht
  rw [P.axisRemainder_axis _ h, sixth_scale y ht,
    show t^(6:ℝ) = t^6 by exact_mod_cast Real.rpow_natCast t 6,
    inv_smul_smul₀ (pow_ne_zero 6 ht.ne')]

/-- The remainder does not solve an equation with two Coulomb poles and errors of order `o(T⁴)`:
its value at `X = 0` is odd and not zero, but it would have to be a polynomial of degree six. -/
theorem axisRemainder_not_weakPoisson
    {T : ℝ} (hT : 0 < T) (hsep : T < ‖c-U.nucleus‖)
    {g W : Chart U.q → ℂ}
    (hf : IntegrableOn (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
      P.axisRemainder g W) (ball 0 T))
    (hg : ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ᵐ z ∂volume.restrict (ball 0 r), ‖g z‖ ≤ δ*radius z^(4:ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (hW : ∃ r > (0 : ℝ), ∀ᵐ z ∂volume.restrict (ball 0 r),
      ‖W z‖ ≤ C*radius z^(6:ℝ)*poles z) :
    ¬ WeakPoissonOn (ball 0 T) P.axisRemainder
      (combinedSource (centreCharge M c) (centreCharge M U.nucleus) P.axisRemainder g W) := by
  intro eqn
  let ζ := centreCharge M U.nucleus
  have hζ : 0 < ζ := by
    change 0 < centreCharge M (crystalNucleus M U.p)
    rw [centreCharge_crystalNucleus]
    exact_mod_cast M.charge_pos _
  obtain ⟨⟨H,poly,trace⟩,_⟩ := axis_rescaling_criterion_with_polynomial
    (b := 6) (pax := fun y => (ζ*‖y‖^5/360) • corner_dipole P.dipole y)
    hT (by norm_num) (P.axisRemainder_continuous hsep) (P.axisRemainder_radial T)
    eqn hf (by rw [show (6:ℝ)-2 = 4 by norm_num]; exact hg) hC hW P.axisRemainder_ray
  rw [show ⌊(6 : ℝ)⌋₊ = 6 by norm_num] at poly
  have even : Function.Even (fun y : Phys => H (0,y)) := by
    intro y
    have he := HarmonicGrowth.finite_taylor_sixth_ray_even (u := H) poly (0,y) (by
      intro t ht
      change H (t • (0 : Dim (2*U.q+1)), t • y) = _
      rw [smul_zero, trace, trace, sixth_scale y ht, Complex.real_smul, Complex.ofReal_pow])
    change H (-(0 : Dim (2*U.q+1)), -y) = H (0,y) at he
    rwa [neg_zero] at he
  have zero := corner_dipole_eq_zero_of_even_axis hζ even trace
  have bound := P.dipole_lowerBound
  rw [zero, Pi.zero_apply, Complex.zero_re] at bound
  exact (not_lt_of_ge bound) P.lowerBound_pos

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
