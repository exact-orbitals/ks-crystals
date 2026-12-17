import ThermalCrystals.Ground.TwoHoleTailYShiftRow
import ThermalCrystals.Ground.GenericAngularTransverseMask

/-!
# The cutoff terms of the shifted transverse form vanish on masked tests

`dy_inner_graphShift` and `drift_inner_graphShift` move the cut-off y-shift `τ̃_h = M_η ∘ τ_h`
from the column `w` to the test `a` up to Leibniz terms that carry a partial derivative of the
shift cutoff `η`. If the test vanishes off a set `S` on which `η` is flat (`fderiv ℝ η = 0`), each
Leibniz term is zero, pointwise in `y`:

* `inner_scalarMul_eq_zero_of_vanish`, `inner_radialObs_scalarMul_eq_zero_of_vanish`,
  `inner_scalarMul_yShift_eq_zero_of_vanish`: the three generic `L²` facts;
* `dy_inner_graphShift_of_vanish`, `drift_inner_graphShift_of_vanish`: the shifted y-gradient and
  drift pairings move the shift exactly (the drift keeps its commutator term);
* `fderiv_eq_zero_of_eqOn_open`: `η` is flat on any open set where it is constant, so the flatness
  hypothesis holds when `η = 1` on an open neighbourhood of the support of the mask cutoff.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volY" => (volume : Measure Phys)

section generic
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A test vanishing off `S` is orthogonal to any real multiple of a vector by a function that
vanishes on `S`. -/
theorem inner_scalarMul_eq_zero_of_vanish (S : Set Phys) {f : Phys → ℝ}
    (mf : MemLp (fun y => (f y : ℂ)) ∞ volY) (hf : ∀ y ∈ S, f y = 0) {u : Lp K 2 volY}
    (hu : ∀ᵐ y ∂volY, y ∉ S → u y = 0) (v : Lp K 2 volY) :
    inner ℂ u (scalarMul _ mf v) = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu, scalarMul_ae _ mf v] with y h1 h2
  rw [h2]
  by_cases hy : y ∈ S
  · simp [hf y hy]
  · simp [h1 hy]

/-- A real multiplier vanishing off `S` keeps a vector vanishing off `S`. -/
theorem radialObs_vanish (S : Set Phys) (i : Fin 3) {u : Lp K 2 volY}
    (hu : ∀ᵐ y ∂volY, y ∉ S → u y = 0) : ∀ᵐ y ∂volY, y ∉ S → radialObs i u y = 0 := by
  filter_upwards [hu, radialObs_ae i u] with y h1 h2 hy
  rw [h2, h1 hy, smul_zero]

/-- The drift version of `inner_scalarMul_eq_zero_of_vanish`. -/
theorem inner_radialObs_scalarMul_eq_zero_of_vanish (S : Set Phys) (i : Fin 3) {f : Phys → ℝ}
    (mf : MemLp (fun y => (f y : ℂ)) ∞ volY) (hf : ∀ y ∈ S, f y = 0) {u : Lp K 2 volY}
    (hu : ∀ᵐ y ∂volY, y ∉ S → u y = 0) (v : Lp K 2 volY) :
    inner ℂ u (radialObs i (scalarMul _ mf v)) = 0 := by
  rw [← inner_radialObs]
  exact inner_scalarMul_eq_zero_of_vanish S mf hf (radialObs_vanish S i hu) v

/-- The reverse-shifted version: a function vanishing wherever `y - h ∈ S`, times the test
shifted by `-h`, is zero. -/
theorem inner_scalarMul_yShift_eq_zero_of_vanish (S : Set Phys) (h : Phys) {g : Phys → ℝ}
    (mg : MemLp (fun y => (g y : ℂ)) ∞ volY) (hg : ∀ y, y - h ∈ S → g y = 0) {u : Lp K 2 volY}
    (hu : ∀ᵐ y ∂volY, y ∉ S → u y = 0) (v : Lp K 2 volY) :
    inner ℂ (scalarMul _ mg (yShift (-h) u)) v = 0 := by
  have tr := (measurePreserving_add_right volY (-h)).quasiMeasurePreserving.tendsto_ae
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [scalarMul_ae _ mg (yShift (-h) u), yShift_ae (-h) u, tr.eventually hu] with y h1 h2 h3
  rw [h1, h2]
  by_cases hy : y - h ∈ S
  · simp [hg y hy]
  · rw [← sub_eq_add_neg] at h3 ⊢
    simp [h3 hy]

/-- A function constant on an open set is flat there. -/
theorem fderiv_eq_zero_of_eqOn_open {η : Phys → ℝ} {U : Set Phys} (hU : IsOpen U) {c : ℝ}
    (hη : EqOn η (fun _ => c) U) {y : Phys} (hy : y ∈ U) : fderiv ℝ η y = 0 := by
  have e : η =ᶠ[nhds y] fun _ => c := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hη
  rw [e.fderiv_eq, fderiv_const_apply]

end generic

section genericMask
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Twice-masked tests vanish off a set.** If the value of a mask `J` vanishes off `S` on every
vector, then the kinetic coordinate and every y-derivative of `J (J a)` vanish off `S`. -/
theorem mask_twice_vanish_of {F Q' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup Q'] [InnerProductSpace ℂ Q'] (G : AngularChartDomain F Q' (Lp K 2 volY) 3)
    (J : G.Mask) (S : Set Phys)
    (hv : ∀ u : Lp K 2 volY, ∀ᵐ y ∂volY, y ∉ S → (J.value u) y = 0) (a : F) :
    (∀ᵐ y ∂volY, y ∉ S →
      (G.kinetic ((J.full.comp J.full) a) : Lp K 2 volY) y = 0) ∧
    ∀ i, ∀ᵐ y ∂volY, y ∉ S →
      (G.dy i ((J.full.comp J.full) a) : Lp K 2 volY) y = 0 := by
  constructor
  · have e : G.kinetic ((J.full.comp J.full) a) =
        J.value (J.value (G.kinetic a)) := by
      have e0 := J.squared_kinetic a
      rwa [J.selfAdjoint] at e0
    have k := congrArg (fun z : Lp K 2 volY => (z : Phys → K)) e
    filter_upwards [hv (J.value (G.kinetic a))] with y hy hs
    exact (congrFun k y).trans (hy hs)
  · intro i
    have e : G.dy i ((J.full.comp J.full) a) =
        J.value (J.value (G.dy i a)) +
          (2:ℝ) • J.value (J.derivative i (G.kinetic a)) := by
      have e0 := J.squared_derivative i a
      rwa [J.selfAdjoint] at e0
    have k := congrArg (fun z : Lp K 2 volY => (z : Phys → K)) e
    filter_upwards [Lp.coeFn_add (J.value (J.value (G.dy i a)))
        ((2:ℝ) • J.value (J.derivative i (G.kinetic a))),
      Lp.coeFn_smul (2:ℝ) (J.value (J.derivative i (G.kinetic a))),
      hv (J.value (G.dy i a)),
      hv (J.derivative i (G.kinetic a))] with y e1 e2 z1 z2 hs
    refine (congrFun k y).trans ?_
    rw [e1, Pi.add_apply, e2, Pi.smul_apply, z1 hs, z2 hs, smul_zero, add_zero]

end genericMask

universe v

variable {Q : Type*} {K : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section graph

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
  (η : Phys → ℝ) (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) (off : ∀ y∉Y, η y=0) (h : Phys)
  (sη' : ContDiff ℝ ∞ (fun y => η (y-h))) (cη' : HasCompactSupport (fun y => η (y-h)))
  (off' : ∀ y∉Y, η (y-h)=0)

/-- The partial derivatives of the translated cutoff vanish where the cutoff is flat. -/
theorem shifted_partial_eq_zero (S : Set Phys) (flat : ∀ y ∈ S, fderiv ℝ η y = 0) (i : Fin 3) :
    ∀ y, y - h ∈ S → fderiv ℝ (fun z => η (z-h)) y (EuclideanSpace.single i 1) = 0 := by
  intro y hy
  rw [fderiv_comp_sub h, flat _ hy, zero_apply]

omit [CompleteSpace Q] in
/-- **The y-gradient pairing.** If the test vanishes off a set on which the shift cutoff is
flat, the y-gradient pairing moves the cut-off shift exactly. -/
theorem dy_inner_graphShift_of_vanish (S : Set Phys) (flat : ∀ y ∈ S, fderiv ℝ η y = 0) (i : Fin 3)
    (a w : graph (embed E mY))
    (ha : ∀ᵐ y ∂volY, y ∉ S → ((supportedChart E inj mY).kinetic a : Lp K 2 volY) y = 0)
    (hda : ∀ᵐ y ∂volY, y ∉ S → ((supportedChart E inj mY).dy i a : Lp K 2 volY) y = 0) :
    inner ℂ ((supportedChart E inj mY).dy i a) ((supportedChart E inj mY).dy i (graphShift E mY η sη cη off h w)) =
      inner ℂ ((supportedChart E inj mY).dy i (graphShift E mY _ sη' cη' off' (-h) a)) ((supportedChart E inj mY).dy i w) := by
  have e := dy_inner_graphShift E inj mY η sη cη off h sη' cη' off' i a w
  have z1 : inner ℂ ((supportedChart E inj mY).dy i a)
      (scalarMul _ (cutDerivMul η sη cη i) (yShift h ((supportedChart E inj mY).kinetic w))) = 0 :=
    inner_scalarMul_eq_zero_of_vanish S (cutDerivMul η sη cη i)
      (fun y hy => by simp [flat y hy]) hda _
  have z2 : inner ℂ (scalarMul _ (cutDerivMul _ sη' cη' i) (yShift (-h) ((supportedChart E inj mY).kinetic a)))
      ((supportedChart E inj mY).dy i w) = 0 :=
    inner_scalarMul_yShift_eq_zero_of_vanish S h (cutDerivMul _ sη' cη' i)
      (shifted_partial_eq_zero η h S flat i) ha _
  linear_combination e + z1 - z2

omit [CompleteSpace Q] in
/-- **The drift pairing.** If the test vanishes off a set on which the shift cutoff is flat,
the drift pairing moves the cut-off shift up to the commutator of the reverse shift with the unit
direction only. -/
theorem drift_inner_graphShift_of_vanish (S : Set Phys) (flat : ∀ y ∈ S, fderiv ℝ η y = 0)
    (a w : graph (embed E mY))
    (ha : ∀ᵐ y ∂volY, y ∉ S → ((supportedChart E inj mY).kinetic a : Lp K 2 volY) y = 0) :
    inner ℂ ((supportedChart E inj mY).kinetic a) (radialVelocity 0 (fun i => (supportedChart E inj mY).dy i (graphShift E mY η sη cη off h w))) =
      inner ℂ ((supportedChart E inj mY).kinetic (graphShift E mY _ sη' cη' off' (-h) a)) (radialVelocity 0 (fun i => (supportedChart E inj mY).dy i w)) +
      ∑ i, inner ℂ (cutShift _ (cutMul _ sη' cη') (-h) (radialObs i ((supportedChart E inj mY).kinetic a)) -
          radialObs i (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).kinetic a))) ((supportedChart E inj mY).dy i w) := by
  have e := drift_inner_graphShift E inj mY η sη cη off h sη' cη' off' a w
  have z : ∑ i, inner ℂ ((supportedChart E inj mY).kinetic a)
      (radialObs i (scalarMul _ (cutDerivMul η sη cη i) (yShift h ((supportedChart E inj mY).kinetic w)))) = 0 :=
    Finset.sum_eq_zero fun i _ => inner_radialObs_scalarMul_eq_zero_of_vanish S i (cutDerivMul η sη cη i)
      (fun y hy => by simp [flat y hy]) ha _
  linear_combination e + z

end graph

section mask

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
    (TQ : Q →L[ℂ] Q) (TK : K →L[ℂ] K) (same : ∀ q, E (TQ q)=TK (E q)) (self : TK.adjoint=TK)
    (f : Phys → ℝ) (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)

end mask

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
