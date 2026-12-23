module

public import ThermalCrystals.Ground.SmearPotentialAverage
public import ThermalCrystals.Ground.AveragedRotationContact

/-! # Spherical mean of the combined potential

The mean over all orientations of a displacement of the combined potential of the nuclei and the
held electron. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace ThermalCrystals.Ground.Transport
open Interacting

variable {Λ : Lattice} {A : Type*} [MeasurableSpace A]

/-- The potential of the nuclei minus the potential of an electron at `c`, in physical
coordinates. -/
def heldPotential (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (g : Cell → ℝ)
    (c x : Phys) : ℝ :=
  nuclearPotential M l hl g (reducePosition (Λ.supercell l hl) x) -
    g (reducePosition (Λ.supercell l hl) x - reducePosition (Λ.supercell l hl) c)

/-- The contact kernels of radius `s` at the nuclei of the supercell, weighted by the charges. -/
def nuclearContactKernels (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (s : ℝ) (x : Phys) : ℝ :=
  letI := M.fintypeSite
  ∑ j : Fin 3 → Fin l, ∑ σ : M.Site, M.charge σ *
    greenPeriodize (Λ.supercell l hl) (AveragedRotation.rotationContactKernel s)
      (reducePosition (Λ.supercell l hl) x - nucleusCell M l hl j σ)

/-- A family of isometries that is jointly measurable and whose law is invariant under changes of
variables that carry any vector to any other of the same length. -/
structure OrientationLaw (μ : Measure A) (Ω : A → Phys ≃ₗᵢ[ℝ] Phys) : Prop where
  meas : Measurable (fun p : A × Phys => Ω p.1 p.2)
  trans : ∀ v w : Phys, ‖v‖ = ‖w‖ → ∃ e : A ≃ᵐ A, MeasurePreserving e μ μ ∧
    ∀ a, Ω (e a) v = Ω a w

/-- The point `x` is not a nucleus, no image of a nucleus is at distance exactly `s`, and every
image of `c` is farther than `s`. -/
def IsRegularPoint (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (c x : Phys) (s : ℝ) : Prop :=
  let S := Λ.supercell l hl
  (∀ j σ, reducePosition S x ≠ nucleusCell M l hl j σ) ∧
  (∀ j σ y, reducePosition S y = reducePosition S x - nucleusCell M l hl j σ → ‖y‖ ≠ s) ∧
  (∀ y, reducePosition S y = reducePosition S x - reducePosition S c → s < ‖y‖)


variable {μ : Measure A} [IsProbabilityMeasure μ] {Ω : A → Phys ≃ₗᵢ[ℝ] Phys}

omit [IsProbabilityMeasure μ] in
private theorem orbit_eq (hΩ : OrientationLaw μ Ω) (f : Phys → ℝ)
    {v w : Phys} (h : ‖v‖ = ‖w‖) :
    (∫ a, f (Ω a v) ∂μ) = ∫ a, f (Ω a w) ∂μ := by
  obtain ⟨e, he, hv⟩ := hΩ.trans v w h
  rw [← he.integral_comp' (fun a => f (Ω a v))]
  simp only [hv]

private theorem orbit_integrable (hΩ : OrientationLaw μ Ω) {f : Phys → ℝ}
    (hm : Measurable f) (v : Phys)
    (hc : ∀ y, ‖y‖ = ‖v‖ → ContinuousAt f y) :
    Integrable (fun a => f (Ω a v)) μ := by
  have h : ContinuousOn f (sphere 0 ‖v‖) :=
    fun y hy => (hc y (by simpa using hy)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Phys) ‖v‖).exists_bound_of_continuousOn h
  refine (integrable_const C).mono' (hm.comp
    (hΩ.meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable ?_
  exact ae_of_all _ fun a => hC (Ω a v) (by simp)

/-- A continuous function is uniformly close to its values on the orbit at all neighbouring
radii. -/
private theorem orbit_near (hΩ : OrientationLaw μ Ω) {f : Phys → ℝ}
    (hm : Measurable f) (v : Phys) (hv : 0 < ‖v‖)
    (hc : ∀ y, ‖y‖ = ‖v‖ → ContinuousAt f y) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Phys, dist ‖y‖ ‖v‖ < δ →
      dist (∫ a, f (Ω a y) ∂μ) (∫ a, f (Ω a v) ∂μ) ≤ ε := by
  have h := (isCompact_sphere (0 : Phys) ‖v‖).uniformContinuousAt_of_continuousAt f
    (fun y hy => hc y (by simpa using hy)) (dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hclose⟩ := mem_uniformity_dist.mp h
  refine ⟨δ, hδ, fun y hy => ?_⟩
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
      inv_mul_cancel₀ hv.ne']
  have huv : ‖v‖ • u = v := by simp [u, smul_smul, hv.ne']
  let w := ‖y‖ • u
  have hw : ‖y‖ = ‖w‖ := by simp [w, norm_smul, hu]
  have hd : dist v w < δ := by
    calc
      _ = dist (‖v‖ • u) (‖y‖ • u) := by rw [huv]
      _ = dist ‖y‖ ‖v‖ := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, dist_comm, dist_eq_norm]
      _ < _ := hy
  have hb (a : A) : ‖f (Ω a w) - f (Ω a v)‖ ≤ ε := by
    have hd' : dist (Ω a v) (Ω a w) < δ := by rw [(Ω a).isometry.dist_eq]; exact hd
    have hh : dist (f (Ω a v)) (f (Ω a w)) < ε := hclose hd' (by simp)
    rw [← dist_eq_norm, dist_comm]
    exact hh.le
  have hi := orbit_integrable hΩ hm v hc
  have hdiff : Integrable (fun a => f (Ω a w) - f (Ω a v)) μ := by
    refine (integrable_const ε).mono' (AEStronglyMeasurable.sub ?_ hi.1) (ae_of_all _ hb)
    exact (hm.comp (hΩ.meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hw' : Integrable (fun a => f (Ω a w)) μ := by
    exact (hdiff.add hi).congr (ae_of_all _ fun a => sub_add_cancel (f (Ω a w)) (f (Ω a v)))
  rw [orbit_eq hΩ f hw, dist_eq_norm, ← integral_sub hw' hi]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)

/-- Averaging the orbit of a radial probability distribution preserves it. -/
private theorem orbit_smear (hΩ : OrientationLaw μ Ω) {f : Phys → ℝ}
    (hm : Measurable f) {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η)
    (hi : Integrable (fun y => η y * f y)) :
    Integrable (fun y => η y * ∫ a, f (Ω a y) ∂μ) ∧
      (∫ y, η y * ∫ a, f (Ω a y) ∂μ) = ∫ y, η y * f y := by
  let F : Phys → ℝ := fun y => η y * f y
  let H : A × Phys → ℝ := fun p => F (Ω p.1 p.2)
  have hH : Integrable H (μ.prod volume) := by
    refine (integrable_prod_iff
      (((hη.smooth.continuous.measurable.mul hm).comp hΩ.meas).aestronglyMeasurable)).mpr
      ⟨ae_of_all _ fun a => (Ω a).measurePreserving.integrable_comp_of_integrable hi, ?_⟩
    refine (integrable_const (∫ y, ‖F y‖)).congr (ae_of_all _ fun a => ?_)
    exact ((Ω a).measurePreserving.integral_comp (Ω a).toHomeomorph.measurableEmbedding
      (fun y => ‖F y‖)).symm
  have hfun : (fun y => η y * ∫ a, f (Ω a y) ∂μ) = fun y => ∫ a, H (a,y) ∂μ := by
    funext y
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a => by
      simp only [H, F, hη.radial (Ω a y) y ((Ω a).norm_map y)])
  rw [hfun]
  refine ⟨hH.integral_prod_right, ?_⟩
  rw [← integral_prod_symm H hH, integral_prod H hH]
  have he (a : A) : (∫ y, H (a,y)) = ∫ y, F y :=
    (Ω a).measurePreserving.integral_comp (Ω a).toHomeomorph.measurableEmbedding F
  simp only [he, integral_const, probReal_univ, one_smul, F]

private theorem shell_limit {s : ℝ} {r : ℕ → ℝ} {η : ℕ → Phys → ℝ}
    (hr : Tendsto r atTop (𝓝 s)) (hη : ∀ n, SmoothAnnularSmear (η n) (r n) s)
    {f : Phys → ℝ} {b : ℝ} (hi : ∀ n, Integrable (fun y => η n y * f y))
    (hf : ∀ ε > 0, ∃ δ > 0, ∀ y : Phys, dist ‖y‖ s < δ → dist (f y) b ≤ ε) :
    Tendsto (fun n => ∫ y, η n y * f y) atTop (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := hf (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp hr δ hδ] with n hn
  have ha := (hη n).annular
  have hiη := (hη n).green.integrable
  have hh : (∫ y, η n y * b) = b := by rw [integral_mul_const, ha.mass, one_mul]
  rw [dist_eq_norm, ← hh, ← integral_sub (hi n) (hiη.mul_const b)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hiη.mul_const (ε / 2))
    (ae_of_all _ fun y => ?_)) ?_
  · by_cases hy : η n y = 0
    · simp [hy]
    obtain ⟨hl, hu⟩ := ha.support y hy
    have hdist : dist ‖y‖ s < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu)]
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha.le)] at hn
      linarith
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (ha.nonneg y)]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact h y hdist) (ha.nonneg y)
  · rw [integral_mul_const, ha.mass, one_mul]
    exact half_lt_self hε

private theorem shell_radial_limit {s : ℝ} {r : ℕ → ℝ} {η : ℕ → Phys → ℝ}
    (hr : Tendsto r atTop (𝓝 s)) (hη : ∀ n, SmoothAnnularSmear (η n) (r n) s)
    (f : ℝ → ℝ) (hf : ContinuousAt f s)
    (hi : ∀ n, Integrable (fun y : Phys => η n y * f ‖y‖)) :
    Tendsto (fun n => ∫ y, η n y * f ‖y‖) atTop (𝓝 (f s)) := by
  refine shell_limit hr hη hi fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hf ε hε
  exact ⟨δ, hδ, fun y hy => (h hy).le⟩

private theorem shell_kernel_limit {s : ℝ} {r : ℕ → ℝ} {η : ℕ → Phys → ℝ}
    (hr : Tendsto r atTop (𝓝 s)) (hη : ∀ n, SmoothAnnularSmear (η n) (r n) s)
    (hs : 0 < s) (S : Lattice) {θ : Cell} (hθ : θ ≠ 0) :
    Tendsto (fun n => greenPeriodize S (smearKernel (η n)) θ) atTop
      (𝓝 (greenPeriodize S (contactKernel s) θ)) := by
  obtain ⟨x, rfl⟩ : ∃ x, greenProjection S x = θ :=
    ⟨chartPoint S 0 θ, reducePosition_chartPoint S 0 θ⟩
  obtain ⟨F, hF, -⟩ := greenPeriodize_eventually_eq_sum S (K := contactKernel s) (b := s)
    (fun _ hw => contactKernel_eq_zero hs hw) x
  have hne (m) : x + greenLatticeVector S m ≠ 0 := by
    intro h
    apply hθ
    have h1 := reducePosition_add S x (greenLatticeVector S m)
    rw [h, reducePosition_zero, reducePosition_latticeVector, add_zero] at h1
    exact h1.symm
  have hg0 : ∀ m ∉ F, contactKernel s (x + greenLatticeVector S m) = 0 :=
    fun m hm => hF m hm _ (mem_ball_self one_pos)
  have hf0 (n) : ∀ m ∉ F, smearKernel (η n) (x + greenLatticeVector S m) = 0 := by
    intro m hm
    obtain ⟨ha, hb⟩ := smearKernel_le_contactKernel s _ (hη n).green s le_rfl _ (hne m)
    exact le_antisymm (hb.trans (hg0 m hm).le) ha
  have hsums (n) : greenPeriodize S (smearKernel (η n)) (greenProjection S x) =
      ∑ m ∈ F, smearKernel (η n) (x + greenLatticeVector S m) := by
    rw [greenPeriodize_greenProjection, tsum_eq_sum (hf0 n)]
  simp only [hsums]
  rw [greenPeriodize_greenProjection, tsum_eq_sum hg0]
  refine tendsto_finsetSum F fun m _ => ?_
  let y := x + greenLatticeVector S m
  have hy : y ≠ 0 := hne m
  have hk (n) := smearKernel_eq_integral_of_greenSmear (hη n).green hy
  have ht := shell_radial_limit hr hη (fun t => 1 / ‖y‖ - 1 / max ‖y‖ t)
    (continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.max continuousAt_id) (ne_of_gt (lt_of_lt_of_le hs (le_max_right _ _)))))
    (fun n => (hk n).2)
  rw [← newtonBracket_eq_contactKernel hy hs]
  refine ht.congr' ?_
  filter_upwards with n
  exact (hk n).1.symm

theorem shell_green (hΩ : OrientationLaw μ Ω) {S : Lattice} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (g : GreenLocalRepresentative S G)
    (θ : Cell) (hθ : θ ≠ 0) (d : Phys) (hd : 0 < ‖d‖)
    (havoid : ∀ y, reducePosition S y = θ → ‖y‖ ≠ ‖d‖) :
    Integrable (fun a => g.value (θ - reducePosition S (Ω a d))) μ ∧
    (∫ a, g.value (θ - reducePosition S (Ω a d)) ∂μ) = g.value θ -
      greenPeriodize S (contactKernel ‖d‖) θ + 2 * Real.pi / 3 * ‖d‖ ^ 2 / S.vol := by
  let f (y : Phys) := g.value (θ - reducePosition S y)
  have hp : Continuous (reducePosition S) := (greenProjection_openQuotient S).continuous
  have hm : Measurable f := (measurable_greenRepresentative g).comp
    (continuous_const.sub hp).measurable
  have hc (y : Phys) (hy : ‖y‖ = ‖d‖) : ContinuousAt f y := by
    have hne : θ - reducePosition S y ≠ 0 :=
      sub_ne_zero.mpr (fun he => havoid y he.symm hy)
    have hcont : ContinuousAt (fun x => θ - reducePosition S x) y :=
      continuousAt_const.sub hp.continuousAt
    exact (g.continuous.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hne)).comp
      (f := fun x => θ - reducePosition S x) hcont
  refine ⟨orbit_integrable hΩ hm d hc, ?_⟩
  let r : ℕ → ℝ := fun n => ‖d‖ / (1 + 1 / ((n : ℝ) + 1))
  have hr : Tendsto r atTop (𝓝 ‖d‖) := by
    simpa [r, Pi.div_def] using (tendsto_const_nhds (x := ‖d‖) |>.div
      (tendsto_const_nhds (x := (1 : ℝ)) |>.add tendsto_one_div_add_atTop_nhds_zero_nat)
      (by norm_num))
  have hlt (n) : 0 < r n ∧ r n < ‖d‖ := by
    unfold r
    exact ⟨by positivity, div_lt_self hd (by simp; positivity)⟩
  choose η hη using fun n => exists_smoothAnnularSmear _ _ (hlt n).1 (hlt n).2
  have hv (n) := average_greenRepresentative_eq hG g (hη n).green θ
  have ho (n) := orbit_smear hΩ hm (hη n).green (hv n).1
  have hleft := shell_limit hr hη (fun n => (ho n).1) (orbit_near hΩ hm d hd hc)
  have hmass : Tendsto (fun n => smearSecondMoment (η n)) atTop (𝓝 (‖d‖ ^ 2)) := by
    have ht := shell_radial_limit hr hη (fun t => t ^ 2) (by fun_prop) (fun n =>
      ((hη n).green.smooth.continuous.mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport
        (hη n).green.hasCompactSupport.mul_right)
    refine ht.congr' ?_
    filter_upwards with n
    unfold smearSecondMoment
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm (η n y) (‖y‖ ^ 2))
  have hright := ((tendsto_const_nhds (x := g.value θ)).sub
    (shell_kernel_limit hr hη hd S hθ)).add ((hmass.const_mul (2 * Real.pi / 3)).div_const S.vol)
  apply tendsto_nhds_unique hleft
  refine hright.congr' ?_
  filter_upwards with n
  rw [(ho n).2, show (∫ y, η n y * f y) = _ from (hv n).2,
    green_smear S G hG g _ _ (hη n).green θ hθ, pointShortMass_greenSmear _ _ (hη n).green]

private theorem shell_translate (hΩ : OrientationLaw μ Ω) {S : Lattice} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (g : GreenLocalRepresentative S G)
    (x d : Phys) (hd : 0 < ‖d‖) (R : Cell) (hR : reducePosition S x ≠ R)
    (havoid : ∀ y, reducePosition S y = reducePosition S x - R → ‖y‖ ≠ ‖d‖) :
    Integrable (fun a => g.value (reducePosition S (x + Ω a d) - R)) μ ∧
    (∫ a, g.value (reducePosition S (x + Ω a d) - R) ∂μ) = g.value (reducePosition S x - R) -
      greenPeriodize S (contactKernel ‖d‖) (reducePosition S x - R) +
        2 * Real.pi / 3 * ‖d‖ ^ 2 / S.vol := by
  have he (a : A) : reducePosition S (x + Ω a d) - R =
      reducePosition S x - R - reducePosition S (Ω a (-d)) := by
    have hneg := reducePosition_add S (Ω a d) (-(Ω a d))
    rw [add_neg_cancel, reducePosition_zero] at hneg
    rw [reducePosition_add, map_neg, eq_neg_of_add_eq_zero_right hneg.symm]
    abel
  simp only [he]
  simpa only [norm_neg] using shell_green hΩ hG g _ (sub_ne_zero.mpr hR) (-d)
    (by simpa using hd) (by simpa only [norm_neg] using havoid)

private theorem heldPotential_far {S : Lattice} {θ : Cell} {s : ℝ} (hs : 0 < s)
    (h : ∀ y, reducePosition S y = θ → s < ‖y‖) :
    θ ≠ 0 ∧ greenPeriodize S (contactKernel s) θ = 0 := by
  constructor
  · rintro rfl
    have := h 0 (reducePosition_zero S)
    rw [norm_zero] at this
    exact (not_lt_of_ge hs.le) this
  · obtain ⟨x, rfl⟩ : ∃ x, greenProjection S x = θ :=
      ⟨chartPoint S 0 θ, reducePosition_chartPoint S 0 θ⟩
    rw [greenPeriodize_greenProjection]
    have hz (m : Fin 3 → ℤ) : contactKernel s (x + greenLatticeVector S m) = 0 := by
      apply contactKernel_eq_zero hs
      exact (h _ (by
        rw [reducePosition_add, reducePosition_latticeVector, add_zero]
        rfl)).le
    simp only [hz, tsum_zero]

/-- The orientation average of the increment of the combined potential is the background term
`(2 * π / 3) * λ * ‖d‖ ^ 2`, with `λ` the density of the spectators, minus the contact kernels at
the nuclei. For zero displacement no regularity of the point is needed. -/
theorem orientation_mean_increment (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    {μ : Measure A} [IsProbabilityMeasure μ] {Ω : A → Phys ≃ₗᵢ[ℝ] Phys}
    (hΩ : OrientationLaw μ Ω) (c x d : Phys)
    (hx : 0 < ‖d‖ → IsRegularPoint M l hl c x ‖d‖) :
    Integrable (fun a => heldPotential M l hl g.value c (x + Ω a d) -
      heldPotential M l hl g.value c x) μ ∧
    (∫ a, (heldPotential M l hl g.value c (x + Ω a d) -
      heldPotential M l hl g.value c x) ∂μ) =
      (2 * Real.pi / 3) * ((supercellCharge M l - 1) / (Λ.supercell l hl).vol) * ‖d‖ ^ 2 -
        nuclearContactKernels M l hl ‖d‖ x
    := by
  let := M.fintypeSite
  rcases (norm_nonneg d).eq_or_lt with hd | hd
  · have hd0 := norm_eq_zero.mp hd.symm
    subst d
    simp [nuclearContactKernels, AveragedRotation.rotationContactKernel, greenPeriodize]
  obtain ⟨hn, ha, hc⟩ := hx hd
  let S := Λ.supercell l hl
  let B := 2 * Real.pi / 3 * ‖d‖ ^ 2 / S.vol
  let V := fun y => nuclearPotential M l hl g.value (reducePosition S y)
  let W := fun y => g.value (reducePosition S y - reducePosition S c)
  obtain ⟨hc0, hcz⟩ := heldPotential_far hd hc
  obtain ⟨hiW, heW⟩ := shell_translate hΩ hG g x d hd (reducePosition S c)
    (sub_ne_zero.mp hc0) fun y hy => (hc y hy).ne'
  rw [hcz, sub_zero] at heW
  have hfk : AveragedRotation.rotationContactKernel ‖d‖ = contactKernel ‖d‖ := by
    funext y
    simp [AveragedRotation.rotationContactKernel, hd.ne']
  have hterm := fun j σ =>
    shell_translate hΩ hG g x d hd _ (hn j σ) (ha j σ)
  have hint := fun j σ => (hterm j σ).1.const_mul (M.charge σ)
  have hiV : Integrable (fun a => V (x + Ω a d)) μ :=
    integrable_finsetSum (Finset.univ : Finset (Fin 3 → Fin l)) fun j _ =>
      integrable_finsetSum (Finset.univ : Finset M.Site) fun σ _ => hint j σ
  have heV : (∫ a, V (x + Ω a d) ∂μ) =
      V x - nuclearContactKernels M l hl ‖d‖ x + supercellCharge M l * B := by
    simp only [V, nuclearPotential, nuclearContactKernels, supercellCharge, hfk,
      Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun σ _ => hint j σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun σ _ => hint j σ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, (hterm j σ).2, mul_add, mul_sub]
  change Integrable (fun a => V (x + Ω a d) - W (x + Ω a d) - (V x - W x)) μ ∧
    (∫ a, (V (x + Ω a d) - W (x + Ω a d) - (V x - W x)) ∂μ) = _
  change Integrable (fun a => W (x + Ω a d)) μ at hiW
  change (∫ a, W (x + Ω a d) ∂μ) = W x + B at heW
  have hiVW : Integrable (fun a => V (x + Ω a d) - W (x + Ω a d)) μ := hiV.sub hiW
  refine ⟨hiVW.sub (integrable_const _), ?_⟩
  rw [integral_sub hiVW (integrable_const (V x - W x)), integral_sub hiV hiW,
    integral_const, probReal_univ, one_smul, heV, heW]
  dsimp only [B, S]
  ring

end ThermalCrystals.Ground.Transport
