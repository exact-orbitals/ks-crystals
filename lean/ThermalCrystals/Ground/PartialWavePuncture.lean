module

public import ThermalCrystals.Ground.PartialWaveRadialGradientBase

/-! # Removing the origin from a weak-gradient test

For each test direction `v`, cut off a thin slab around a hyperplane containing `v`.
The slab cutoff has zero derivative in direction `v`. Dominated convergence then
recovers the weak derivative across the origin without a boundary term.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Module
open scoped ContDiff Topology
namespace ThermalCrystals.Ground

/-- A smooth scalar bump equal to one on the unit interval and supported within radius two. -/
def slabBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The smooth cutoff excluding a slab of thickness proportional to 1/m around the kernel of L. -/
def slabCutoff {n} (L : Euclid n →L[ℝ] ℝ) (m : ℕ) (x : Euclid n) : ℝ :=
  1 - slabBump (((m:ℝ) • L) x)

theorem slab_smooth {n} (L : Euclid n →L[ℝ] ℝ) (m : ℕ) : ContDiff ℝ ∞ (slabCutoff L m) :=
  contDiff_const.sub (slabBump.contDiff.comp (((m:ℝ) • L).contDiff))

theorem slab_zero_near {n} (L : Euclid n →L[ℝ] ℝ) (m : ℕ) :
    slabCutoff L m =ᶠ[𝓝 0] 0 := by
  let M := (m:ℝ) • L
  have h := slabBump.eventuallyEq_one_of_mem_ball (mem_ball_self slabBump.rIn_pos)
  have ht : Tendsto M (𝓝 0) (𝓝 0) := by simpa only [map_zero] using M.continuous.tendsto (0 : Euclid n)
  filter_upwards [ht.eventually h] with x hx
  simp only [slabCutoff, Pi.one_apply, Pi.zero_apply, M] at hx ⊢
  rw [hx, sub_self]

theorem slab_derivative {n} (L : Euclid n →L[ℝ] ℝ) (m : ℕ) {v : Euclid n} (hv : L v = 0) (x : Euclid n) :
    fderiv ℝ (slabCutoff L m) x v = 0 := by
  let M := (m:ℝ) • L
  have h := (hasFDerivAt_const (1:ℝ) x).sub
    (((slabBump.contDiff : ContDiff ℝ ∞ (slabBump : ℝ → ℝ)).differentiable (by simp)).differentiableAt.hasFDerivAt.comp x M.hasFDerivAt)
  change (fderiv ℝ ((fun _ : Euclid n => (1:ℝ)) - (slabBump : ℝ → ℝ) ∘ M) x) v = 0
  rw [h.fderiv]
  simp [M, hv]

theorem slab_integral_tendsto {n} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : Euclid n →L[ℝ] ℝ) (hL : L.toLinearMap ≠ 0) {u : Euclid n → H} (hu : Integrable u) :
    Tendsto (fun m => ∫ x, slabCutoff L m x • u x) atTop (𝓝 (∫ x, u x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
    (fun m => (slab_smooth L m).continuous.aestronglyMeasurable.smul hu.aestronglyMeasurable) hu.norm
  · intro m
    apply ae_of_all
    intro x
    change ‖slabCutoff L m x • u x‖ ≤ ‖u x‖
    rw [norm_smul, Real.norm_eq_abs, slabCutoff, abs_of_nonneg (sub_nonneg.mpr slabBump.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ slabBump.nonneg)
  · have hnull := Measure.addHaar_submodule volume L.toLinearMap.ker (LinearMap.ker_eq_top.not.mpr hL)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    have hx' : L x ≠ 0 := hx
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge (2 / |L x|)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hb : slabBump.rOut ≤ dist (((m:ℝ) • L) x) 0 := by
      change (2:ℝ) ≤ dist ((m:ℝ) * L x) 0
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (div_le_iff₀ (abs_pos.mpr hx')).mp (hN.trans (by exact_mod_cast hm))
    change u x = (1 - slabBump (((m:ℝ) • L) x)) • u x
    rw [slabBump.zero_of_le_dist hb, sub_zero, one_smul]

/-- A Sobolev weak gradient tested away from the origin extends across the origin.
A single test direction always lies in a null hyperplane in dimension at least two. -/
theorem hasHilbertWeakGradientN_of_offZero {n : ℕ} (hn : 2 ≤ n) {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : Euclid n → H} {g : Fin n → Euclid n → H}
    (hf : MemLp f 2) (hg : ∀ j, MemLp (g j) 2) (hweak : HasHilbertWeakGradientOffZeroN f g) :
    HasHilbertWeakGradientN f g := by
  intro φ hd hc v
  let p := ℝ ∙ v
  have hp : p < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hdim : finrank ℝ p ≤ 1 := (finrank_span_le_card ({v} : Set (Euclid n))).trans (by simp)
    rw [he, finrank_top] at hdim
    simp only [finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨l, hne, hker⟩ := p.exists_le_ker_of_lt_top hp
  let L := LinearMap.toContinuousLinearMap l
  have hv : L v = 0 := hker (Submodule.subset_span (Set.mem_singleton v))
  let D (x : Euclid n) := fderiv ℝ φ x v
  let C (m : ℕ) (x : Euclid n) := slabCutoff L m x * φ x
  have hD : Integrable (fun x => D x • f x) := (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hd.continuous_fderiv (by simp))) (hc.fderiv_apply ℝ v)
  have hg' : MemLp (fun x => ∑ j, v j • g j x) 2 :=
    memLp_finsetSum _ (fun j _ => (hg j).const_smul (v j))
  have hG := (hg'.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd.continuous hc
  have hcut (m : ℕ) : (∫ x, slabCutoff L m x • (D x • f x)) = -∫ x, slabCutoff L m x • (φ x • ∑ j, v j • g j x) := by
    have hzero : 0 ∉ tsupport (C m) := notMem_tsupport_iff_eventuallyEq.mpr <|
      (slab_zero_near L m).mono (fun x hx => by simp [C, show slabCutoff L m x = 0 from hx])
    have hw := hweak (C m) ((slab_smooth L m).mul hd) hc.mul_left hzero v
    have hder (x : Euclid n) : fderiv ℝ (C m) x v = slabCutoff L m x * D x := by
      have h := (((slab_smooth L m).differentiable (by simp)).differentiableAt.hasFDerivAt).mul
        ((hd.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
      rw [show fderiv ℝ (C m) x = _ from h.fderiv]
      simp [slab_derivative L m hv, D]
    simpa only [hder, C, mul_smul] using hw
  exact tendsto_nhds_unique (slab_integral_tendsto L hne hD)
    ((slab_integral_tendsto L hne hG).neg.congr (fun m => (hcut m).symm))

end ThermalCrystals.Ground
