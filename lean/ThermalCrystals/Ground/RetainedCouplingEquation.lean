module

public import ThermalCrystals.Ground.RetainedTraceGradient
public import ThermalCrystals.Ground.WeakPoissonProducts

/-! # The equation of the odd part of the leading coupling

The coupling is the function `y ↦ E(y) · π(y) + ∑ πⱼ(y)`, a sum of products of the pair field with
the projected traces and of further projected traces. On a small ball its odd part `D` satisfies
`-½ Δ D = (ζ / ‖y‖) D - (ζ / ‖y‖) u · y + o(1)` in the sense of distributions, where `u` is the
dipole.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open Interacting Transport ColumnRegularity CuspWeakLimit

private theorem pole_smul_locallyIntegrable (ζ : ℝ) {u : Phys → ℂ} (cu : Continuous u) :
    LocallyIntegrable fun y : Phys => (ζ / ‖y‖) • u y := by
  have hinv : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1) ?_ (by norm_num) ?_ ?_
    · simp
    · exact ae_of_all _ fun x => by simp [Real.rpow_neg_one]
    · exact (measurable_norm.inv).aestronglyMeasurable
  rw [locallyIntegrable_iff]
  intro K hK
  have a : IntegrableOn (fun y : Phys => ζ / ‖y‖) K :=
    (hinv.integrableOn_isCompact hK).const_mul ζ
  exact a.smul_continuousOn cu.continuousOn hK

/-- The equation of a sum of products of smooth functions with solutions and of solutions. -/
private theorem coupling_sum {n : ℕ} {ι : Type*} [Fintype ι] {ρ : ℝ}
    {E : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hE : ∀ j, ContDiff ℝ ∞ (E j))
    {u w a b : ι → EuclideanSpace ℝ (Fin n) → ℂ} {du : ι → Fin n → EuclideanSpace ℝ (Fin n) → ℂ}
    (cu : ∀ j, Continuous (u j)) (cw : ∀ j, Continuous (w j))
    (id : ∀ j i, LocallyIntegrable (du j i)) (grad : ∀ j, HasHilbertWeakGradientN (u j) (du j))
    (ia : ∀ j, LocallyIntegrable (a j)) (ib : ∀ j, LocallyIntegrable (b j))
    (hu : ∀ j, BallPoisson ρ (u j) (a j)) (hw : ∀ j, BallPoisson ρ (w j) (b j)) :
    LocallyIntegrable (fun y => ∑ j, ((E j y • a j y -
      (1 / 2 : ℝ) • coordinateLaplacian (E j) y • u j y -
        ∑ i, fderiv ℝ (E j) y (EuclideanSpace.single i 1) • du j i y) + b j y)) ∧
    BallPoisson ρ (fun y => ∑ j, (E j y • u j y + w j y)) (fun y => ∑ j, ((E j y • a j y -
      (1 / 2 : ℝ) • coordinateLaplacian (E j) y • u j y -
        ∑ i, fderiv ℝ (E j) y (EuclideanSpace.single i 1) • du j i y) + b j y)) := by
  have ip (j) := BallPoisson.smul_source (cu j) (ia j) (id j) (hE j)
  have cp (j) : Continuous fun y => E j y • u j y := (hE j).continuous.smul (cu j)
  exact ⟨locallyIntegrable_finsetSum _ fun j _ => (ip j).add (ib j),
    BallPoisson.sum _ (fun j => ((hu j).smul (cu j) (ia j) (id j) (grad j) (hE j)).add (hw j)
      (cp j) (cw j) (ip j) (ib j)) (fun j => (cp j).add (cw j)) fun j => (ip j).add (ib j)⟩

/-- A weak Coulomb equation with a continuous source, on a smaller ball and with a source defined
everywhere. -/
private theorem coulomb_ballPoisson {ζ ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ < r) {v h : Phys → ℂ}
    (cv : Continuous v) (ch : ContinuousOn h (ball 0 r))
    (eq : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
      (∫ y, weight ζ φ y • v y) = ∫ y, φ y • h y) :
    ∃ k : Phys → ℂ, LocallyIntegrable k ∧ ContinuousAt k 0 ∧
      BallPoisson ρ v fun y => (ζ / ‖y‖) • v y + k y := by
  let k := (ball (0 : Phys) ρ).indicator h
  have ih : IntegrableOn h (ball 0 ρ) :=
    ((ch.mono (closedBall_subset_ball hr)).integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall
  have ik : LocallyIntegrable k := (ih.integrable_indicator measurableSet_ball).locallyIntegrable
  have ip := pole_smul_locallyIntegrable ζ cv
  refine ⟨k, ik, ?_, ?_⟩
  · refine (ch.continuousAt (ball_mem_nhds _ (hρ.trans hr))).congr ?_
    filter_upwards [ball_mem_nhds (0 : Phys) hρ] with y hy
    exact (indicator_of_mem hy h).symm
  intro φ hφ hc hs
  have e := eq φ hφ hc (hs.trans (ball_subset_ball hr.le))
  have hk (y) : φ y • h y = φ y • k y := by
    by_cases hy : y ∈ tsupport φ
    · rw [show k y = h y from indicator_of_mem (hs hy) h]
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
  have il : Integrable fun y => coordinateLaplacian φ y • v y :=
    ((coordinateLaplacian_continuous hφ).smul cv).integrable_of_hasCompactSupport
      (coordinateLaplacian_compact hφ hc).smul_right
  have i₁ : Integrable fun y => φ y • ((ζ / ‖y‖) • v y) :=
    ip.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have i₂ : Integrable fun y => φ y • k y :=
    ik.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have hw (y) : weight ζ φ y • v y =
      (-(1 / 2) : ℝ) • (coordinateLaplacian φ y • v y) - φ y • ((ζ / ‖y‖) • v y) := by
    rw [weight, ← RetainedSequence.RetainedChart.coordinateLaplacian_eq_laplacian]
    module
  have il' : Integrable fun y => (-(1 / 2) : ℝ) • (coordinateLaplacian φ y • v y) :=
    il.smul (-(1 / 2) : ℝ)
  simp only [hw, hk] at e
  rw [integral_sub il' i₁, integral_smul] at e
  simp only [smul_add]
  rw [integral_add i₁ i₂, ← e]
  module

private theorem reflect_locallyIntegrable {h : Phys → ℂ} (ih : LocallyIntegrable h) :
    LocallyIntegrable fun y => h (-y) := by
  have e := (locallyIntegrable_map_homeomorph (Homeomorph.neg Phys) (f := h) (μ := volume)).mp
  rw [show Measure.map (Homeomorph.neg Phys) volume = volume from Measure.map_neg_eq_self _] at e
  exact e ih

/-- The odd part of `coupling_sum`, when every solution has the same Coulomb pole. The hypothesis
`trans` compares the odd part of the product of the gradients with a function `S`. -/
private theorem coupling_odd {ζ ρ : ℝ} {E : Fin 3 → Phys → ℝ} (hE : ∀ j, ContDiff ℝ ∞ (E j))
    {u w k l : Fin 3 → Phys → ℂ} {du : Fin 3 → Fin 3 → Phys → ℂ} {S : Phys → ℂ}
    (cu : ∀ j, Continuous (u j)) (cw : ∀ j, Continuous (w j))
    (id : ∀ j i, LocallyIntegrable (du j i)) (grad : ∀ j, HasHilbertWeakGradientN (u j) (du j))
    (ik : ∀ j, LocallyIntegrable (k j)) (il : ∀ j, LocallyIntegrable (l j))
    (ck : ∀ j, ContinuousAt (k j) 0) (cl : ∀ j, ContinuousAt (l j) 0)
    (hu : ∀ j, BallPoisson ρ (u j) fun y => (ζ / ‖y‖) • u j y + k j y)
    (hw : ∀ j, BallPoisson ρ (w j) fun y => (ζ / ‖y‖) • w j y + l j y)
    (trans : Tendsto (fun y => S y -
      (∑ j, ∑ i, fderiv ℝ (E j) y (EuclideanSpace.single i 1) • du j i y -
        ∑ j, ∑ i, fderiv ℝ (E j) (-y) (EuclideanSpace.single i 1) • du j i (-y)) / 2)
          (𝓝 0) (𝓝 0)) :
    ∃ h : Phys → ℂ, LocallyIntegrable h ∧
      BallPoisson ρ (fun y => (∑ j, (E j y • u j y + w j y) -
        ∑ j, (E j (-y) • u j (-y) + w j (-y))) / 2) h ∧
      Tendsto (fun y => h y - (ζ / ‖y‖) • ((∑ j, (E j y • u j y + w j y) -
        ∑ j, (E j (-y) • u j (-y) + w j (-y))) / 2) + S y) (𝓝 0) (𝓝 0) := by
  have ia (j) : LocallyIntegrable fun y => (ζ / ‖y‖) • u j y + k j y :=
    (pole_smul_locallyIntegrable ζ (cu j)).add (ik j)
  have ib (j) : LocallyIntegrable fun y => (ζ / ‖y‖) • w j y + l j y :=
    (pole_smul_locallyIntegrable ζ (cw j)).add (il j)
  obtain ⟨iH, hC⟩ := coupling_sum hE cu cw id grad ia ib hu hw
  set H : Phys → ℂ := fun y => ∑ j, ((E j y • ((ζ / ‖y‖) • u j y + k j y) -
      (1 / 2 : ℝ) • coordinateLaplacian (E j) y • u j y -
        ∑ i, fderiv ℝ (E j) y (EuclideanSpace.single i 1) • du j i y) +
          ((ζ / ‖y‖) • w j y + l j y)) with eH
  set C : Phys → ℂ := fun y => ∑ j, (E j y • u j y + w j y) with eC
  let K : Phys → ℂ := fun y => ∑ j, (E j y • k j y -
    (1 / 2 : ℝ) • coordinateLaplacian (E j) y • u j y + l j y)
  let T : Phys → ℂ := fun y => ∑ j, ∑ i, fderiv ℝ (E j) y (EuclideanSpace.single i 1) • du j i y
  have split (y) : H y = (ζ / ‖y‖) • C y + K y - T y := by
    simp only [eH, eC, K, T, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by module
  have cC : Continuous C := continuous_finsetSum _ fun j _ =>
    ((hE j).continuous.smul (cu j)).add (cw j)
  have cK : ContinuousAt K 0 := tendsto_finsetSum _ fun j _ =>
    (((hE j).continuous.continuousAt.smul (ck j)).sub (((coordinateLaplacian_continuous
      (hE j)).smul (cu j)).const_smul (1 / 2 : ℝ)).continuousAt).add (cl j)
  have iH' := reflect_locallyIntegrable iH
  have cC' : Continuous fun y => C (-y) := cC.comp continuous_neg
  refine ⟨fun y => (1 / 2 : ℝ) • (H y + (-1 : ℝ) • H (-y)), ?_, ?_, ?_⟩
  · exact (iH.add (iH'.smul (-1 : ℝ))).smul (1 / 2 : ℝ)
  · have e := (hC.add (hC.reflect.const_smul (-1)) cC (cC'.const_smul (-1 : ℝ)) iH
      (iH'.smul (-1 : ℝ))).const_smul (1 / 2)
    refine e.congr (fun y _ => ?_) fun y _ => rfl
    change (1 / 2 : ℝ) • (C y + (-1 : ℝ) • C (-y)) = (C y - C (-y)) / 2
    simp only [Complex.real_smul]
    push_cast
    ring
  have hn : Tendsto (fun y : Phys => -y) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : Phys))
  have odd := (cK.tendsto.sub (cK.tendsto.comp hn)).div_const (2 : ℂ)
  rw [sub_self, zero_div] at odd
  have total := odd.add trans
  rw [add_zero] at total
  refine total.congr fun y => ?_
  change (K y - K (-y)) / 2 + (S y - (T y - T (-y)) / 2) =
    (1 / 2 : ℝ) • (H y + (-1 : ℝ) • H (-y)) - (ζ / ‖y‖) • ((C y - C (-y)) / 2) + S y
  rw [split, split, norm_neg]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- A smooth function that agrees near the origin with a function that is smooth on a larger
ball. -/
private theorem exists_smooth_extension {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ < r) {f : Phys → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 r)) :
    ∃ F : Phys → ℝ, ContDiff ℝ ∞ F ∧ EqOn F f (ball 0 ρ) := by
  let B : ContDiffBump (0 : Phys) := ⟨ρ, (ρ + r) / 2, hρ, by linarith⟩
  refine ⟨fun y => B y * f y, contDiff_iff_contDiffAt.mpr fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ tsupport (⇑B)
    · rw [B.tsupport_eq] at hy
      have hy' : y ∈ ball (0 : Phys) r :=
        closedBall_subset_ball (show B.rOut < r by dsimp [B]; linarith) hy
      exact (show ContDiff ℝ ∞ (⇑B) from B.contDiff).contDiffAt.mul
        (hf.contDiffAt (isOpen_ball.mem_nhds hy'))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [hz]
  · change B y * f y = f y
    rw [B.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

namespace RetainedSequence.RetainedChart

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

private theorem trace_ballPoisson (τ : TestIndex) (j : Fin 3) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ρ < P.r) : ∃ k : Phys → ℂ, LocallyIntegrable k ∧ ContinuousAt k 0 ∧
      BallPoisson ρ (P.projectedTrace τ j)
        fun y => (centreCharge M U.nucleus / ‖y‖) • P.projectedTrace τ j y + k y := by
  obtain ⟨h, ch, eq⟩ := (P.projectedTrace_equation τ j).2
  exact coulomb_ballPoisson hρ hr (continuous_projectedTrace P τ j) ch eq

/-- The component `j` of the pair field at the point `y`. -/
def pairField (_ : U.RetainedChart) (j : Fin 3) (y : Phys) : ℝ :=
  fderiv ℝ (fun z : Phys => ‖z‖⁻¹) (c - U.nucleus - y) (EuclideanSpace.single j 1)

private theorem pairField_smooth (j : Fin 3) :
    ContDiffOn ℝ ∞ (P.pairField j) (ball 0 ‖c - U.nucleus‖) := by
  intro y hy
  have ne : c - U.nucleus - y ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [mem_ball_zero_iff, ← h] at hy
    exact lt_irrefl _ hy
  have smooth : ContDiffAt ℝ ∞ (fun x : Phys => ‖x‖⁻¹) (c - U.nucleus - y) :=
    (contDiffAt_norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)
  have d := (smooth.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := EuclideanSpace.single j (1 : ℝ)))
  exact (ContDiffAt.comp y d (contDiffAt_const.sub contDiffAt_id)).contDiffWithinAt

/-- The derivative of the pair field is minus the Hessian of the pair potential. -/
private theorem pairField_fderiv {y : Phys} (hy : y ∈ ball (0 : Phys) ‖c - U.nucleus‖)
    (i j : Fin 3) : fderiv ℝ (P.pairField j) y (EuclideanSpace.single i 1) =
      -cartesianHessian (fun x : Phys => ‖x‖⁻¹) (c - U.nucleus - y) i j := by
  have ne : c - U.nucleus - y ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [mem_ball_zero_iff, ← h] at hy
    exact lt_irrefl _ hy
  have smooth : ContDiffAt ℝ ∞ (fun x : Phys => ‖x‖⁻¹) (c - U.nucleus - y) :=
    (contDiffAt_norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)
  have d := ((smooth.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := EuclideanSpace.single j (1 : ℝ)))).differentiableAt (by simp)
  have h := d.hasFDerivAt.comp y ((hasFDerivAt_const (c - U.nucleus) y).sub (hasFDerivAt_id y))
  change fderiv ℝ ((fun z => fderiv ℝ (fun x : Phys => ‖x‖⁻¹) z (EuclideanSpace.single j 1)) ∘
    fun y => c - U.nucleus - y) y _ = _
  rw [h.fderiv]
  simp [cartesianHessian]

/-- The odd part of the coupling. -/
def oddCoupling (y : Phys) : ℂ := (P.coupling y - P.coupling (-y)) / 2

/-- **The equation of the odd coupling.** Near the second nucleus the odd part of the coupling
agrees with a continuous function that satisfies, in the sense of distributions, a Coulomb equation
whose source is the directional term of the dipole up to a function that tends to zero. -/
theorem oddCoupling_equation : ∃ ρ > (0 : ℝ), ∃ D h : Phys → ℂ, Continuous D ∧
    LocallyIntegrable h ∧ BallPoisson ρ D h ∧ EqOn D P.oddCoupling (ball 0 ρ) ∧
    Tendsto (fun y => h y - (centreCharge M U.nucleus / ‖y‖) • D y +
      (centreCharge M U.nucleus / ‖y‖) • corner_dipole P.dipole y) (𝓝 0) (𝓝 0) := by
  have sep : 0 < ‖c - U.nucleus‖ := norm_pos_iff.mpr (sub_ne_zero.mpr U.ne_centre.symm)
  let ρ := min (P.r / 4) (‖c - U.nucleus‖ / 2)
  have hρ : 0 < ρ := lt_min (by linarith [P.r_pos]) (half_pos sep)
  have h₁ : ρ < P.r / 2 := (min_le_left _ _).trans_lt (by linarith [P.r_pos])
  have h₂ : ρ < ‖c - U.nucleus‖ := (min_le_right _ _).trans_lt (half_lt_self sep)
  have h₃ : ρ < P.r := h₁.trans (half_lt_self P.r_pos)
  choose E sE eE using fun j => exists_smooth_extension hρ h₂ (P.pairField_smooth j)
  choose u du cu id grad eu using P.projectedTrace_gradient
  choose k ik ck hk using fun j => P.trace_ballPoisson ([],false) j hρ h₃
  choose l il cl hl using fun j => P.trace_ballPoisson ([(false,⟨1,fun _ => j⟩)],false) j hρ h₃
  have small : ball (0 : Phys) ρ ⊆ ball 0 (P.r / 2) := ball_subset_ball h₁.le
  have hu (j) : BallPoisson ρ (u j) fun y => (centreCharge M U.nucleus / ‖y‖) • u j y + k j y :=
    (hk j).congr (fun y hy => ((eu j y (small hy)).1).symm)
      fun y hy => by simp only [(eu j y (small hy)).1]
  have flip {y : Phys} (hy : y ∈ ball (0 : Phys) ρ) : -y ∈ ball (0 : Phys) ρ := by
    rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
  have T {y : Phys} (hy : y ∈ ball (0 : Phys) ρ) :
      ∑ j, ∑ i, fderiv ℝ (E j) y (EuclideanSpace.single i 1) • du j i y = -P.cuspTransport y := by
    rw [cuspTransport, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have near : E j =ᶠ[𝓝 y] P.pairField j :=
      (eE j).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
    rw [near.fderiv_eq, P.pairField_fderiv (ball_subset_ball h₂.le hy), (eu j y (small hy)).2 i,
      neg_smul]
  have near := ball_mem_nhds (0 : Phys) hρ
  obtain ⟨h, ih, eq, lim⟩ := coupling_odd (S := fun y =>
      (centreCharge M U.nucleus / ‖y‖) • corner_dipole P.dipole y) sE cu
    (fun j => continuous_projectedTrace P ([(false,⟨1,fun _ => j⟩)],false) j) id grad ik il ck cl
    hu hl (by
      refine P.cuspTransport_odd.congr' ?_
      filter_upwards [near] with y hy
      rw [T hy, T (flip hy)]
      ring)
  refine ⟨ρ, hρ, _, h, ?_, ih, eq, ?_, lim⟩
  · have cC : Continuous fun y => ∑ j, (E j y • u j y +
        P.projectedTrace ([(false,⟨1,fun _ => j⟩)],false) j y) := continuous_finsetSum _ fun j _ =>
      ((sE j).continuous.smul (cu j)).add (continuous_projectedTrace P _ j)
    exact (cC.sub (cC.comp continuous_neg)).div_const 2
  have value {y : Phys} (hy : y ∈ ball (0 : Phys) ρ) : ∑ j, (E j y • u j y +
      P.projectedTrace ([(false,⟨1,fun _ => j⟩)],false) j y) = P.coupling y := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eE j hy, (eu j y (small hy)).1, Complex.real_smul]
    rfl
  intro y hy
  simp only [oddCoupling]
  rw [value hy, value (flip hy)]

end RetainedSequence.RetainedChart

end ThermalCrystals.Ground
