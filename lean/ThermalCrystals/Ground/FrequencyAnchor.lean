import ThermalCrystals.Ground.TagKineticUniform
import ThermalCrystals.Ground.ChartCentre
import ThermalCrystals.Ground.Contact
import ThermalCrystals.Ground.GroundTaggedHessian
import ThermalCrystals.Ground.AnchorPropagation
import ThermalCrystals.Ground.EmptyShellClearance
import ThermalCrystals.Ground.GaussianGreen

/-!
# The anchor from the frequency ceiling

* `FrequencyCeilingInput` and `AnchorConclusion` are the bodies of `frequency_ceiling_statement`
  and `anchor_statement`, copied character for
  character under new names, so that this module does not depend on the module that proves (F1).
* `anchor_of_frequency_ceiling : FrequencyCeilingInput → AnchorConclusion`.
* `freqAnchor_of_massLower`: the same conclusion for one ground sequence, from the polynomial
  mass lower bound (the third conjunct of (F1)) at every separated centre with an anchor.

Proof. Let `n` be the uniform limit of the densities, `F = motifSites M` and let `P z` be
`z ∈ tsupport n`. The limit `n` is continuous and nonnegative, and its cell integral is
`M.q / Λ.vol > 0` (the mass passes to the uniform limit). The preimage of `F` in physical space
is countable, so its complement is dense, and `n` is positive at the projection of some physical
point off that preimage: `P` holds at a point of the punctured cell.

* Closed: `tsupport n` is closed.
* Open: let `z = greenProjection Λ c ∉ F` be in the support. Then `c` is not a crystal nucleus,
  and `exists_crystalNucleus_clearance` gives `a₀ > 0` with every nucleus at distance at least
  `a₀` from `c`. With `a = a₀ / 2` every `c'` in `B(c, a/192)` satisfies `ChartSeparated M c' a`
  (with no nucleus at `c'`). Because `z` is in the support, `n ∘ greenProjection Λ` is positive at
  some point of `B(c, a/192) ⊂ B(c', a/96)`, so the limit mass of `B(c', a/96)` is positive and
  uniform convergence gives `G.Anchored c' (a/96)`. (F1) at `c'` gives `m r^D ≤ M_j(r)` for
  `r ≤ r₀`; with `GroundSequence.mass_eq_density` (from `gaussMass_eq_density`) and uniform
  convergence this passes to the Gaussian mass of `n` at fixed `r`. If `n` vanished near
  `greenProjection Λ c'`, the Gaussian mass of `n` about `c'` would be at most
  `C exp(-δ²/(4r²))`, which is smaller than `m r^D` for small `r`. So `greenProjection Λ c'` is
  in the support, and the open image `greenProjection Λ '' B(c, a/192)` is a neighbourhood of `z`
  inside the support.
* `interstitial_propagation` puts every point off the motif sites in the support. The motif
  sites are limit points of their complement (the dense set above), hence in the closed support
  as well.

Finally, for every ball `B(c, ρ)` the open image of the ball meets the support, the integral of
`n ∘ greenProjection Λ` over the ball is positive, and uniform convergence turns this positive
limit mass into `G.Anchored c ρ`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private greenProjection_openQuotient greenProjection_add greenProjection_eq_zero_iff from
  ThermalCrystals.GreenLocalRepresentative
open private countable_toCell_preimage from ThermalCrystals.Ground.AnchorPropagation

/-! ## The two statements -/

/-- The statement `frequency_ceiling_statement` (F1), copied
verbatim: along a ground sequence with an anchor in `B_{a/96}(c)` at a separated centre, the
frequency is eventually bounded, the Gaussian mass doubles at a polynomial rate and is bounded
below by `m r^(3 + 2 N*)`. -/
def FrequencyCeilingInput : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ), GroundCountExpMoment M → GroundUniformH2 M →
    GroundUniformTagKinetic M →
    ∀ (c : Phys) (a : ℝ), 0 < a → ChartSeparated M c a →
    ∀ G : GroundSequence M, G.Anchored c (a / 96) →
    ∃ Nstar ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ᶠ j in atTop,
      (∀ r, 0 < r → r ≤ r₀ → G.freq c j r ≤ Nstar) ∧
      (∀ r s, 0 < r → 1 ≤ s → s * r ≤ r₀ →
        G.mass c j (s * r) ≤ s ^ (3 + 2 * Nstar) * G.mass c j r) ∧
      (∀ r, 0 < r → r ≤ r₀ → m * r ^ (3 + 2 * Nstar) ≤ G.mass c j r)

/-- The statement `anchor_statement`, copied verbatim: along a
ground sequence with a uniform limit `n`, every physical ball has positive limit mass and is an
anchor of the sequence. -/
def AnchorConclusion : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ), GroundCountExpMoment M → GroundUniformH2 M →
    GroundUniformTagKinetic M →
    ∀ (G : GroundSequence M) (n : Cell → ℝ), TendstoUniformly G.density n atTop →
    ∀ (c : Phys) (ρ : ℝ), 0 < ρ →
      (0 < ∫ x in ball c ρ, n (greenProjection Λ x)) ∧ G.Anchored c ρ

variable {Λ : Lattice}

/-! ## The lattice projection -/

private theorem freqAnchor_continuous (Λ : Lattice) : Continuous (greenProjection Λ) :=
  (greenProjection_openQuotient Λ).continuous

private theorem freqAnchor_continuous_shift (Λ : Lattice) (c : Phys) :
    Continuous fun x : Phys => greenProjection Λ (c + x) :=
  (freqAnchor_continuous Λ).comp (continuous_const.add continuous_id)

/-- Every crystal nucleus projects to a motif site. -/
private theorem freqAnchor_greenProjection_crystalNucleus (M : NeutralMotif Λ)
    (p : (_ : M.Site) × (Fin 3 → ℤ)) : greenProjection Λ (crystalNucleus M p) ∈ motifSites M := by
  obtain ⟨s, v⟩ := p
  refine ⟨s, ?_⟩
  have h0 : greenProjection Λ (greenLatticeVector Λ v) = 0 :=
    (greenProjection_eq_zero_iff Λ _).2 ⟨v, rfl⟩
  change greenProjection Λ (M.site s) = greenProjection Λ (M.site s + greenLatticeVector Λ v)
  rw [greenProjection_add, h0, add_zero]

/-- The physical points off the preimage of the motif sites are dense. -/
private theorem freqAnchor_dense_compl (M : NeutralMotif Λ) :
    Dense (greenProjection Λ ⁻¹' motifSites M)ᶜ := by
  have hinj : Function.Injective (toCoord Λ) :=
    Function.LeftInverse.injective (fromCoord_toCoord Λ)
  have hc : (greenProjection Λ ⁻¹' motifSites M).Countable :=
    (countable_toCell_preimage (motifSites_finite M)).preimage hinj
  exact hc.dense_compl ℝ

/-! ## Uniform limits of the densities -/

/-- A continuous function on the cell is bounded by the sup norm of its continuous map. -/
private theorem freqAnchor_norm_le {v : Cell → ℝ} (hv : Continuous v) (z : Cell) :
    ‖v z‖ ≤ ‖(⟨v, hv⟩ : C(Cell, ℝ))‖ :=
  (⟨v, hv⟩ : C(Cell, ℝ)).norm_coe_le_norm z

/-- Uniform convergence on the cell passes to integrals against an integrable weight. -/
private theorem freqAnchor_tendsto_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → Cell → ℝ} {n : Cell → ℝ} (hun : TendstoUniformly u n atTop)
    (hu : ∀ j, Continuous (u j)) (hn : Continuous n) {g : X → Cell} (hg : Measurable g)
    {w : X → ℝ} (hw : Integrable w μ) :
    Tendsto (fun j => ∫ x, w x * u j (g x) ∂μ) atTop (𝓝 (∫ x, w x * n (g x) ∂μ)) := by
  have hbdd (v : Cell → ℝ) (hv : Continuous v) : Integrable (fun x => w x * v (g x)) μ :=
    hw.mul_bdd (hv.measurable.comp hg).aestronglyMeasurable
      (ae_of_all _ fun x => freqAnchor_norm_le hv (g x))
  rw [Metric.tendsto_atTop]
  intro ε hε
  set W := ∫ x, ‖w x‖ ∂μ
  have hW : 0 ≤ W := integral_nonneg fun x => norm_nonneg _
  have hδ : 0 < ε / (W + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hun _ hδ)
  refine ⟨N, fun j hj => ?_⟩
  rw [dist_eq_norm, ← integral_sub (hbdd _ (hu j)) (hbdd _ hn)]
  calc ‖∫ x, (w x * u j (g x) - w x * n (g x)) ∂μ‖
      ≤ ∫ x, ‖w x‖ * (ε / (W + 1)) ∂μ := by
        refine norm_integral_le_of_norm_le (hw.norm.mul_const _) (ae_of_all _ fun x => ?_)
        rw [← mul_sub, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h := hN j hj (g x)
        rw [dist_comm, dist_eq_norm] at h
        exact h.le
    _ = W * (ε / (W + 1)) := integral_mul_const _ _
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- The uniform limit of the densities of a ground sequence is continuous. -/
theorem freqAnchor_limit_continuous {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) : Continuous n :=
  hn.continuous (Frequently.of_forall fun j => (G.isDensity j).1)

/-- The uniform limit of the densities of a ground sequence is nonnegative. -/
theorem freqAnchor_limit_nonneg {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) (z : Cell) : 0 ≤ n z :=
  ge_of_tendsto' (hn.tendsto_at z) fun j => (G.isDensity j).2.1 z

/-- The mass passes to the uniform limit: `∫ n dμcell = M.q / Λ.vol`. -/
theorem freqAnchor_limit_integral {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) :
    ∫ x, n x ∂μcell = M.q / Λ.vol := by
  have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have hlim := freqAnchor_tendsto_integral (μ := μcell) hn (fun j => (G.isDensity j).1)
    (freqAnchor_limit_continuous hn) measurable_id (integrable_const (1 : ℝ))
  have hconst (j : ℕ) : ∫ x, (1 : ℝ) * G.density j (id x) ∂μcell = M.q / Λ.vol := by
    simp only [one_mul, id]
    rw [eq_div_iff (vol_pos Λ).ne', mul_comm]
    exact (G.isDensity j).mass
  simp only [hconst] at hlim
  simpa only [one_mul, id] using (tendsto_nhds_unique tendsto_const_nhds hlim).symm

/-- The uniform limit of the densities is positive somewhere. -/
theorem freqAnchor_exists_pos {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) : ∃ z, 0 < n z := by
  by_contra hcon
  push Not at hcon
  have h0 : ∫ x, n x ∂μcell ≤ 0 := integral_nonpos hcon
  have hq : (0 : ℝ) < M.q / Λ.vol := div_pos (by exact_mod_cast M.q_pos) (vol_pos Λ)
  rw [freqAnchor_limit_integral hn] at h0
  linarith

/-- The mass of a physical ball passes to the uniform limit. -/
theorem freqAnchor_tendsto_ball {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) (c : Phys) (ρ : ℝ) :
    Tendsto (fun j => ∫ x in ball c ρ, G.density j (greenProjection Λ x)) atTop
      (𝓝 (∫ x in ball c ρ, n (greenProjection Λ x))) := by
  have hone : Integrable (fun _ : Phys => (1 : ℝ)) ((volume : Measure Phys).restrict (ball c ρ)) :=
    integrableOn_const measure_ball_lt_top.ne
  simpa only [one_mul] using freqAnchor_tendsto_integral hn (fun j => (G.isDensity j).1)
    (freqAnchor_limit_continuous hn) (freqAnchor_continuous Λ).measurable hone

/-- The Gaussian mass about a fixed centre at a fixed radius passes to the uniform limit. -/
theorem freqAnchor_tendsto_densityGaussMass {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) (c : Phys) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => densityGaussMass Λ (G.density j) c r) atTop
      (𝓝 (densityGaussMass Λ n c r)) :=
  freqAnchor_tendsto_integral hn (fun j => (G.isDensity j).1) (freqAnchor_limit_continuous hn)
    (freqAnchor_continuous_shift Λ c).measurable (integrable_gaussKernel hr)

/-- Positive limit mass on a ball makes the ball an anchor of the sequence. -/
theorem freqAnchor_anchored_of_pos {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) {c : Phys} {ρ : ℝ}
    (hpos : 0 < ∫ x in ball c ρ, n (greenProjection Λ x)) : G.Anchored c ρ :=
  ⟨(∫ x in ball c ρ, n (greenProjection Λ x)) / 2, half_pos hpos,
    ((freqAnchor_tendsto_ball hn c ρ).eventually_const_lt (half_lt_self hpos)).mono
      fun _ hj => hj.le⟩

/-! ## Support of the limit -/

/-- A point of the support of `n`, read through an open ball about a lift, gives a point of the
ball where `n` does not vanish. -/
private theorem freqAnchor_exists_ne_zero {n : Cell → ℝ} {c : Phys}
    (hc : greenProjection Λ c ∈ tsupport n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ x ∈ ball c ρ, n (greenProjection Λ x) ≠ 0 := by
  have hU := (greenProjection_openQuotient Λ).isOpenMap.image_mem_nhds (ball_mem_nhds c hρ)
  obtain ⟨_, ⟨x, hx, rfl⟩, hxn⟩ := mem_closure_iff_nhds.1 hc _ hU
  exact ⟨x, hx, hxn⟩

/-- A continuous nonnegative cell function positive at one point of a ball has positive integral
over the ball. -/
private theorem freqAnchor_setIntegral_pos {n : Cell → ℝ} (hnc : Continuous n)
    (hn0 : ∀ z, 0 ≤ n z) {c x : Phys} {ρ : ℝ} (hx : x ∈ ball c ρ)
    (hxn : n (greenProjection Λ x) ≠ 0) : 0 < ∫ y in ball c ρ, n (greenProjection Λ y) := by
  have hf : Continuous fun y => n (greenProjection Λ y) := hnc.comp (freqAnchor_continuous Λ)
  have hint : IntegrableOn (fun y => n (greenProjection Λ y)) (ball c ρ) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall c ρ)).mono_set
      ball_subset_closedBall
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y => hn0 _) hint]
  exact (hf.isOpen_support.inter isOpen_ball).measure_pos _ ⟨x, hxn, hx⟩

/-- A function bounded below by `m r^D` on `(0, r₀]` is not bounded by `K exp(-δ²/(4r²))`. -/
private theorem freqAnchor_superpoly {m D K δ r₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hK : 0 ≤ K)
    (h : ∀ r, 0 < r → r ≤ r₀ → m * r ^ D ≤ K * Real.exp (-(δ ^ 2) / (4 * r ^ 2))) : False := by
  set k : ℕ := ⌈D⌉₊ + 1 with hk
  have hk1 : k ≠ 0 := by omega
  have hDk : D ≤ (k : ℝ) := by
    have := Nat.le_ceil D
    rw [hk]
    push_cast
    linarith
  set C : ℝ := K * k.factorial * (4 / δ ^ 2) ^ k with hC_def
  have hC : 0 ≤ C := by positivity
  set r : ℝ := min (min r₀ 1) (m / (2 * (C + 1))) with hr_def
  have hr : 0 < r := lt_min (lt_min hr₀ one_pos) (by positivity)
  have hrr₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrm : r ≤ m / (2 * (C + 1)) := min_le_right _ _
  have hpow : r ^ k ≤ r ^ D := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 hDk
  have hy : 0 < δ ^ 2 / (4 * r ^ 2) := by positivity
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hexp : Real.exp (-(δ ^ 2) / (4 * r ^ 2)) ≤
      k.factorial * (4 / δ ^ 2) ^ k * (r ^ k * r ^ k) := by
    have hf := Real.pow_div_factorial_le_exp _ hy.le k
    rw [neg_div, Real.exp_neg]
    calc (Real.exp (δ ^ 2 / (4 * r ^ 2)))⁻¹
        ≤ ((δ ^ 2 / (4 * r ^ 2)) ^ k / k.factorial)⁻¹ := inv_anti₀ (by positivity) hf
      _ = k.factorial * (4 / δ ^ 2) ^ k * (r ^ k * r ^ k) := by
        rw [inv_div, div_pow, div_pow, mul_pow, ← mul_pow, ← pow_two]
        field_simp
        ring
  have hmain : m * r ^ k ≤ C * r ^ k * r ^ k :=
    calc m * r ^ k ≤ m * r ^ D := mul_le_mul_of_nonneg_left hpow hm.le
      _ ≤ K * Real.exp (-(δ ^ 2) / (4 * r ^ 2)) := h r hr hrr₀
      _ ≤ K * (k.factorial * (4 / δ ^ 2) ^ k * (r ^ k * r ^ k)) :=
        mul_le_mul_of_nonneg_left hexp hK
      _ = C * r ^ k * r ^ k := by rw [hC_def]; ring
  have hrk : 0 < r ^ k := pow_pos hr k
  have hmC : m ≤ C * r ^ k := le_of_mul_le_mul_right (by linarith) hrk
  have hrk1 : r ^ k ≤ r := pow_le_of_le_one hr.le hr1 hk1
  have h1 : C * r ^ k ≤ C * r := mul_le_mul_of_nonneg_left hrk1 hC
  have h2 : C * r ≤ C * (m / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hrm hC
  have h3 : C * (m / (2 * (C + 1))) < m := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Gaussian tail.** If `n ∘ greenProjection Λ` vanishes on `B(c, δ)`, the Gaussian mass of `n`
about `c` is at most `B Q exp(-δ²/(4r²))` for `0 < r ≤ r₀`, with `B` the sup of `n` and `Q` the
integral of the Gaussian of width `2 r₀`. -/
private theorem freqAnchor_gauss_tail {n : Cell → ℝ} (hnc : Continuous n) {c : Phys} {δ r₀ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hrr₀ : r ≤ r₀)
    (hzero : ∀ x : Phys, ‖x‖ < δ → n (greenProjection Λ (c + x)) = 0) :
    densityGaussMass Λ n c r ≤
      ‖(⟨n, hnc⟩ : C(Cell, ℝ))‖ * (∫ x : Phys, gaussKernel (2 * r₀) x) *
        Real.exp (-(δ ^ 2) / (4 * r ^ 2)) := by
  set B := ‖(⟨n, hnc⟩ : C(Cell, ℝ))‖
  have hr₀ : 0 < r₀ := hr.trans_le hrr₀
  have hB : 0 ≤ B := norm_nonneg _
  unfold densityGaussMass
  calc ∫ x, gaussKernel r x * n (greenProjection Λ (c + x))
      ≤ ∫ x, B * Real.exp (-(δ ^ 2) / (4 * r ^ 2)) * gaussKernel (2 * r₀) x := by
        refine integral_mono (integrable_gaussKernel_mul_density hnc c hr)
          ((integrable_gaussKernel (by positivity)).const_mul _) fun x => ?_
        by_cases hx : ‖x‖ < δ
        · rw [hzero x hx, mul_zero]
          exact mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) (gaussKernel_pos _ _).le
        · push Not at hx
          have hnB : n (greenProjection Λ (c + x)) ≤ B :=
            (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (freqAnchor_norm_le hnc _))
          have hk : gaussKernel r x ≤
              Real.exp (-(δ ^ 2) / (4 * r ^ 2)) * gaussKernel (2 * r₀) x := by
            unfold gaussKernel
            rw [← Real.exp_add]
            apply Real.exp_le_exp.2
            have ht : δ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hδ.le hx 2
            have hr2 : 0 < r ^ 2 := by positivity
            have h1 : δ ^ 2 / (4 * r ^ 2) ≤ ‖x‖ ^ 2 / (4 * r ^ 2) :=
              div_le_div_of_nonneg_right ht (by positivity)
            have h2 : ‖x‖ ^ 2 / (2 * (2 * r₀) ^ 2) ≤ ‖x‖ ^ 2 / (4 * r ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
            have h3 : ‖x‖ ^ 2 / (2 * r ^ 2) = ‖x‖ ^ 2 / (4 * r ^ 2) + ‖x‖ ^ 2 / (4 * r ^ 2) := by
              field_simp
              ring
            rw [neg_div, neg_div, neg_div]
            linarith
          calc gaussKernel r x * n (greenProjection Λ (c + x))
              ≤ gaussKernel r x * B := mul_le_mul_of_nonneg_left hnB (gaussKernel_pos _ _).le
            _ ≤ (Real.exp (-(δ ^ 2) / (4 * r ^ 2)) * gaussKernel (2 * r₀) x) * B :=
                mul_le_mul_of_nonneg_right hk hB
            _ = B * Real.exp (-(δ ^ 2) / (4 * r ^ 2)) * gaussKernel (2 * r₀) x := by ring
    _ = B * (∫ x : Phys, gaussKernel (2 * r₀) x) * Real.exp (-(δ ^ 2) / (4 * r ^ 2)) := by
        rw [integral_const_mul]
        ring

/-- A polynomial lower bound on the Gaussian mass of `n` about `c` puts the projection of `c` in
the support of `n`. -/
private theorem freqAnchor_mem_tsupport {n : Cell → ℝ} (hnc : Continuous n) {c : Phys}
    {D r₀ m : ℝ} (hr₀ : 0 < r₀) (hm : 0 < m)
    (hlow : ∀ r, 0 < r → r ≤ r₀ → m * r ^ D ≤ densityGaussMass Λ n c r) :
    greenProjection Λ c ∈ tsupport n := by
  by_contra hns
  rw [notMem_tsupport_iff_eventuallyEq] at hns
  have hev : ∀ᶠ x in 𝓝 (0 : Phys), n (greenProjection Λ (c + x)) = 0 := by
    have ht := (freqAnchor_continuous_shift Λ c).tendsto 0
    simp only [add_zero] at ht
    exact ht.eventually hns
  obtain ⟨δ, hδ, hδn⟩ := Metric.eventually_nhds_iff.1 hev
  have hzero : ∀ x : Phys, ‖x‖ < δ → n (greenProjection Λ (c + x)) = 0 := fun x hx =>
    hδn (by rwa [dist_zero_right])
  have hQ : 0 ≤ ∫ x : Phys, gaussKernel (2 * r₀) x :=
    integral_nonneg fun x => (gaussKernel_pos _ _).le
  exact freqAnchor_superpoly hm hδ hr₀ (mul_nonneg (norm_nonneg _) hQ) fun r hr hrr₀ =>
    (hlow r hr hrr₀).trans (freqAnchor_gauss_tail hnc hδ hr hrr₀ hzero)

/-! ## The open step -/

/-- The mass lower bound of (F1) at every separated centre with an anchor in `B_{a/96}`. -/
def FreqAnchorMassLower {M : NeutralMotif Λ} (G : GroundSequence M) : Prop :=
  ∀ (c : Phys) (a : ℝ), 0 < a → ChartSeparated M c a → G.Anchored c (a / 96) →
    ∃ D : ℝ, ∃ r₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₀ →
      m * r ^ D ≤ G.mass c j r

/-- **Open step.** At an interstitial point of the support of the limit, the support is a
neighbourhood. -/
private theorem freqAnchor_open_step {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) (hlow : FreqAnchorMassLower G)
    {c : Phys} (hcF : greenProjection Λ c ∉ motifSites M) (hc : greenProjection Λ c ∈ tsupport n) :
    tsupport n ∈ 𝓝 (greenProjection Λ c) := by
  have hnc := freqAnchor_limit_continuous hn
  have hn0 := freqAnchor_limit_nonneg hn
  obtain ⟨a₀, ha₀, hcl⟩ := exists_crystalNucleus_clearance M c
  have hfar : ∀ p, a₀ ≤ ‖c - crystalNucleus M p‖ := fun p =>
    (hcl p).resolve_left fun h => hcF (h ▸ freqAnchor_greenProjection_crystalNucleus M p)
  set a := a₀ / 2 with ha_def
  have ha : 0 < a := by positivity
  obtain ⟨x, hx, hxn⟩ := freqAnchor_exists_ne_zero hc (show 0 < a / 192 by positivity)
  have hsub : greenProjection Λ '' ball c (a / 192) ⊆ tsupport n := by
    rintro _ ⟨c', hc', rfl⟩
    have hcc' : ‖c - c'‖ < a / 192 := by
      rw [← dist_eq_norm, dist_comm]
      exact hc'
    have hsep : ChartSeparated M c' a := fun p => Or.inr (by
      have h1 := hfar p
      have h3 : ‖c - crystalNucleus M p‖ ≤ ‖c - c'‖ + ‖c' - crystalNucleus M p‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith)
    have hxc' : x ∈ ball c' (a / 96) := by
      rw [mem_ball] at hx ⊢
      have h1 : dist c c' < a / 192 := by rw [dist_eq_norm]; exact hcc'
      calc dist x c' ≤ dist x c + dist c c' := dist_triangle _ _ _
        _ < a / 192 + a / 192 := add_lt_add hx h1
        _ = a / 96 := by ring
    have hanch : G.Anchored c' (a / 96) :=
      freqAnchor_anchored_of_pos hn (freqAnchor_setIntegral_pos hnc hn0 hxc' hxn)
    obtain ⟨D, r₀, hr₀, m, hm, hev⟩ := hlow c' a ha hsep hanch
    have hlim : ∀ r, 0 < r → r ≤ r₀ → m * r ^ D ≤ densityGaussMass Λ n c' r :=
      fun r hr hrr₀ => ge_of_tendsto (freqAnchor_tendsto_densityGaussMass hn c' hr)
        (hev.mono fun j hj => (hj r hr hrr₀).trans_eq (G.mass_eq_density c' j hr))
    exact freqAnchor_mem_tsupport hnc hr₀ hm hlim
  exact Filter.mem_of_superset
    ((greenProjection_openQuotient Λ).isOpenMap.image_mem_nhds (ball_mem_nhds c (by positivity)))
    hsub

/-- **Propagation.** Every point of the cell is in the support of the limit. -/
private theorem freqAnchor_mem_tsupport_all {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) (hlow : FreqAnchorMassLower G)
    (z : Cell) : z ∈ tsupport n := by
  have hnc := freqAnchor_limit_continuous hn
  have hD := freqAnchor_dense_compl (Λ := Λ) M
  have hsurj := (greenProjection_openQuotient Λ).surjective
  obtain ⟨z₀, hz₀⟩ := freqAnchor_exists_pos hn
  obtain ⟨y₀, rfl⟩ := hsurj z₀
  obtain ⟨x₀, hx₀U, hx₀F⟩ := hD.inter_open_nonempty {x | 0 < n (greenProjection Λ x)}
    (isOpen_lt continuous_const (hnc.comp (freqAnchor_continuous Λ))) ⟨y₀, hz₀⟩
  have hstart : greenProjection Λ x₀ ∈ tsupport n :=
    subset_tsupport _ (ne_of_gt (show 0 < n (greenProjection Λ x₀) from hx₀U))
  have hopen : IsOpen {p : {x : Cell // x ∉ motifSites M} | p.1 ∈ tsupport n} := by
    have heq : {p : {x : Cell // x ∉ motifSites M} | p.1 ∈ tsupport n} =
        Subtype.val ⁻¹' interior (tsupport n) := by
      ext ⟨w, hw⟩
      show w ∈ tsupport n ↔ w ∈ interior (tsupport n)
      constructor
      · intro hwt
        obtain ⟨c, rfl⟩ := hsurj w
        exact mem_interior_iff_mem_nhds.2 (freqAnchor_open_step hn hlow hw hwt)
      · exact fun h => interior_subset h
    rw [heq]
    exact isOpen_interior.preimage continuous_subtype_val
  have hclosed : IsClosed {p : {x : Cell // x ∉ motifSites M} | p.1 ∈ tsupport n} :=
    (isClosed_tsupport n).preimage continuous_subtype_val
  have hoff : ∀ w ∉ motifSites M, w ∈ tsupport n := fun w hw =>
    interstitial_propagation (motifSites_finite M) (P := fun w => w ∈ tsupport n) hopen hclosed
      hx₀F hstart hw
  have hA : IsClosed (greenProjection Λ ⁻¹' tsupport n) :=
    (isClosed_tsupport n).preimage (freqAnchor_continuous Λ)
  have hcl := closure_minimal (fun x (hx : x ∈ (greenProjection Λ ⁻¹' motifSites M)ᶜ) =>
    hoff _ hx) hA
  rw [hD.closure_eq] at hcl
  obtain ⟨c, rfl⟩ := hsurj z
  exact hcl (mem_univ c)

/-! ## The anchor -/

/-- **Anchor for one ground sequence.** If the Gaussian mass of the sequence obeys a polynomial
lower bound at every separated centre with an anchor in `B_{a/96}` (the third conjunct of (F1)),
then for a uniform limit `n` of the densities every physical ball has positive limit mass and is
an anchor. -/
theorem freqAnchor_of_massLower {M : NeutralMotif Λ} (G : GroundSequence M) {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) (hlow : FreqAnchorMassLower G) (c : Phys)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (0 < ∫ x in ball c ρ, n (greenProjection Λ x)) ∧ G.Anchored c ρ := by
  obtain ⟨x, hx, hxn⟩ := freqAnchor_exists_ne_zero (freqAnchor_mem_tsupport_all hn hlow _) hρ
  have hpos := freqAnchor_setIntegral_pos (freqAnchor_limit_continuous hn)
    (freqAnchor_limit_nonneg hn) hx hxn
  exact ⟨hpos, freqAnchor_anchored_of_pos hn hpos⟩

/-- (F1) gives the mass lower bound of `freqAnchor_of_massLower` (with `D = 3 + 2 N*`). -/
theorem freqAnchorMassLower_of_frequency_ceiling (hF1 : FrequencyCeilingInput)
    {M : NeutralMotif Λ} (hmom : GroundCountExpMoment M) (hH2 : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (G : GroundSequence M) : FreqAnchorMassLower G := by
  intro c a ha hsep hanch
  obtain ⟨Nstar, -, r₀, hr₀, m, hm, hev⟩ := hF1 M hmom hH2 hT c a ha hsep G hanch
  exact ⟨3 + 2 * Nstar, r₀, hr₀, m, hm, hev.mono fun _ hj => hj.2.2⟩

/-- **The anchor from (F1).** Along a ground sequence with a uniform limit `n`, every
physical ball has positive limit mass and is an anchor of the sequence, given the frequency
ceiling (F1). -/
theorem anchor_of_frequency_ceiling (hF1 : FrequencyCeilingInput) : AnchorConclusion := by
  intro Λ M hmom hH2 hT G n hn c ρ hρ
  exact freqAnchor_of_massLower G hn
    (freqAnchorMassLower_of_frequency_ceiling hF1 hmom hH2 hT G) c hρ

end ThermalCrystals.Ground
