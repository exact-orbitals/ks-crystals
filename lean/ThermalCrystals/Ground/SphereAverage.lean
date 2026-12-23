module

public import ThermalCrystals.Ground.RotationGroup
public import ThermalCrystals.Ground.ChartCentre
public import ThermalCrystals.Uniqueness.Fatou

/-! # Averages over spheres

The average of the periodic potential over a sphere has Newton's contact correction, also when the
sphere passes through electrons or nuclei. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace ThermalCrystals.Ground
open Interacting

namespace Transport


variable {S : Lattice} {G : Cell → ℝ}

-- Only finitely many images can meet a bounded annulus.
private theorem isolated_radius (S : Lattice) (θ : Cell) (t : ℝ) :
    ∃ δ > (0 : ℝ), ∀ w, greenProjection S w = θ → |‖w‖ - t| < 2 * δ → ‖w‖ = t := by
  obtain ⟨x, rfl⟩ := greenProjection_surjective S θ
  obtain ⟨F, far⟩ := exists_finset_far S x (t + 2)
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ m ∈ F,
      |‖x + greenLatticeVector S m‖ - t| < 2 * δ → ‖x + greenLatticeVector S m‖ = t := by
    refine (eventually_all_finset F).mpr fun m _ => ?_
    by_cases h : ‖x + greenLatticeVector S m‖ = t
    · exact .of_forall fun _ _ => h
    have hp := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with δ hδ he
    change δ < |‖x + greenLatticeVector S m‖ - t| / 2 at hδ
    linarith
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have one : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  obtain ⟨δ, hδ, h1, gap⟩ := (pos.and (one.and small)).exists
  refine ⟨δ, hδ, fun w hw he => ?_⟩
  obtain ⟨m, hm⟩ := (greenProjection_eq_zero_iff S (w - x)).mp (by
    rw [greenProjection_sub, hw, sub_self])
  have e : w = x + greenLatticeVector S m := by rw [hm]; abel
  rw [e] at he ⊢
  refine gap m ?_ he
  by_contra hn
  linarith [far m hn, (abs_lt.mp he).2]

private theorem contact_limit (S : Lattice) (θ : Cell) {t : ℝ} (ht : 0 < t)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 t)) (hpos : ∀ n, 0 < r n) (hle : ∀ n, r n ≤ t) :
    Tendsto (fun n => greenPeriodize S (contactKernel (r n)) θ) atTop
      (𝓝 (greenPeriodize S (contactKernel t) θ)) := by
  obtain ⟨x, rfl⟩ := greenProjection_surjective S θ
  obtain ⟨F, far⟩ := exists_finset_far S x t
  have eq {s : ℝ} (hs : 0 < s) (h : s ≤ t) :
      greenPeriodize S (contactKernel s) (greenProjection S x) =
        ∑ m ∈ F, contactKernel s (x + greenLatticeVector S m) := by
    rw [greenPeriodize_greenProjection]
    exact tsum_eq_sum fun m hm => contactKernel_eq_zero hs (h.trans (far m hm).le)
  simp_rw [fun n => eq (hpos n) (hle n), eq ht le_rfl]
  unfold contactKernel
  exact tendsto_finsetSum F fun m _ =>
    ((tendsto_const_nhds (x := ‖x + greenLatticeVector S m‖⁻¹)).sub
      (hr.inv₀ ht.ne')).max tendsto_const_nhds

-- Along the inward radius the distance to a pole on the sphere decreases by at most
-- a factor of two. All other poles stay uniformly separated from this thin annulus.
private theorem inward_bound (g : GreenLocalRepresentative S G) (θ : Cell) (t : ℝ)
    {δ C : ℝ} (hδ : 0 < δ)
    (gap : ∀ w, greenProjection S w = θ → |‖w‖ - t| < 2 * δ → ‖w‖ = t)
    (near : ∀ x : Phys, 0 < ‖x‖ → ‖x‖ ≤ 2 * δ → |S.lift g.value x - ‖x‖⁻¹| ≤ C) :
    ∃ B : ℝ, ∀ u v : Phys, ‖v‖ = t → ‖v - u‖ = t - ‖u‖ → ‖v - u‖ < δ →
      greenProjection S u ≠ θ → greenProjection S v ≠ θ →
      ‖g.value (θ - greenProjection S u)‖ ≤ B + 2 * ‖g.value (θ - greenProjection S v)‖ := by
  let U := greenProjection S '' ball 0 δ
  have op : IsOpen U := (greenProjection_openQuotient S).isOpenMap _ isOpen_ball
  have hz : (0 : Cell) ∈ U := ⟨0, mem_ball_self hδ, greenProjection_zero S⟩
  obtain ⟨D, far⟩ := op.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (g.continuous.mono (fun y h e => h (e ▸ hz) : Uᶜ ⊆ ({0}ᶜ : Set Cell)))
  refine ⟨max D (3 * C), fun u v hv he hdist hu0 hv0 => ?_⟩
  by_cases hm : θ - greenProjection S u ∈ U
  · obtain ⟨w, hw, ew⟩ := hm
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr fun e => hu0 <| by
      rw [e, greenProjection_zero] at ew
      exact (sub_eq_zero.mp ew.symm).symm
    have hwδ := mem_ball_zero_iff.mp hw
    have ep : greenProjection S (w + u) = θ := by rw [greenProjection_add, ew, sub_add_cancel]
    have hrad : ‖w + u‖ = t := by
      apply gap _ ep
      have h := abs_norm_sub_norm_le (w + u) v
      rw [hv, add_sub_assoc] at h
      have hh := norm_add_le w (u - v)
      rw [norm_sub_rev u v] at hh
      linarith
    let z := w + u - v
    have ez : greenProjection S z = θ - greenProjection S v := by
      unfold z
      rw [greenProjection_sub, ep]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr fun e => hv0 <| by
      rw [e, greenProjection_zero] at ez
      exact (sub_eq_zero.mp ez.symm).symm
    have hz' : ‖z‖ ≤ 2 * ‖w‖ := by
      have hh := norm_add_le w (u - v)
      rw [norm_sub_rev u v] at hh
      unfold z
      rw [add_sub_assoc]
      linarith [norm_add_le w u]
    have hinv : ‖w‖⁻¹ ≤ 2 * ‖z‖⁻¹ := by
      field_simp
      linarith
    have bu := (abs_le.mp (near w hw0 (by linarith)))
    have bv := (abs_le.mp (near z hz0 (by linarith))).1
    rw [← ew, ← ez]
    change ‖S.lift g.value w‖ ≤ _ + 2 * ‖S.lift g.value z‖
    simp only [Real.norm_eq_abs]
    exact abs_le.mpr (by
      constructor <;> linarith [le_abs_self (S.lift g.value z), le_max_right D (3 * C),
        inv_pos.mpr hw0, abs_nonneg (S.lift g.value z), bu.1, bu.2])
  exact (far _ hm).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))

-- On a set of directions ending at a pole, the shifted integrand is at least
-- the reciprocal of the remaining distance, so bounded means force a null set.
private theorem null_of_bounded_means {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {J : Set A} (hJ : MeasurableSet J)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) {P : ℕ → A → ℝ}
    (hi : ∀ n, Integrable (P n) μ) {B : ℝ} (hb : ∀ n, (∫ a, P n a ∂μ) ≤ B)
    (hp : ∀ n, 0 < ε n) (hn : ∀ n a, 0 ≤ P n a)
    (hl : ∀ n a, a ∈ J → 1 / ε n ≤ P n a) :
    μ J = 0 := by
  have bound (n) : μ.real J ≤ ε n * B := by
    have h : J.indicator (fun _ => (1 : ℝ)) ≤ fun a => ε n * P n a := by
      intro a
      by_cases ha : a ∈ J
      · rw [indicator_of_mem ha]
        exact (div_le_iff₀' (hp n)).mp (hl n a ha)
      rw [indicator_of_notMem ha]
      exact mul_nonneg (hp n).le (hn n a)
    have hm := integral_mono ((integrable_const (1 : ℝ)).indicator hJ) ((hi n).const_mul (ε n)) h
    rw [integral_indicator_const _ hJ, smul_eq_mul, mul_one, integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (hb n) (hp n).le)
  have hz : μ.real J = 0 := le_antisymm
    (by simpa only [zero_mul] using ge_of_tendsto' (he.mul_const B) bound)
    measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
  exact hz.resolve_right (measure_ne_top μ J)

/-- Newton's spherical average of the canonical periodic Green function, also for
spheres that contain poles on their surface. -/
theorem green_sphere_average (hG : IsPeriodicGreen S G) (g : GreenLocalRepresentative S G)
    (θ : Cell) (hθ : θ ≠ 0) (d : Phys) (hd : 0 < ‖d‖) :
    Integrable (fun a => g.value (θ - greenProjection S (rotationAction a d))) rotationHaar ∧
    (∫ a, g.value (θ - greenProjection S (rotationAction a d)) ∂rotationHaar) =
      g.value θ - greenPeriodize S (contactKernel ‖d‖) θ + 2 * Real.pi / 3 * ‖d‖ ^ 2 / S.vol := by
  let t := ‖d‖
  have ht : 0 < t := hd
  obtain ⟨δ₀, h₀, gap₀⟩ := isolated_radius S θ t
  have hR := (greenInjectivityRadius_spec S).1
  let δ := min δ₀ (min (t / 2) (greenInjectivityRadius S / 4))
  have hδ : 0 < δ := lt_min h₀ (lt_min (by positivity) (by positivity))
  have hδt : δ < t := by
    have hs : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact hs.trans_lt (half_lt_self ht)
  have fit : 2 * δ < greenInjectivityRadius S := by
    have h : δ ≤ greenInjectivityRadius S / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have gap (w) (hw : greenProjection S w = θ) (he : |‖w‖ - t| < 2 * δ) : ‖w‖ = t :=
    gap₀ w hw (he.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))
  obtain ⟨C, hC, lower, near⟩ := g.base_bounds (by positivity : 0 < 2 * δ) fit
  obtain ⟨D, control⟩ := inward_bound g θ t hδ gap near
  let ε (n : ℕ) := δ / 2 * (1 / ((n : ℝ) + 1))
  have he : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2)
  have hp (n) : 0 < ε n := by unfold ε; positivity
  have hs (n) : ε n < δ := by
    unfold ε
    exact (mul_le_of_le_one_right (half_pos hδ).le
      ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by simp))).trans_lt (half_lt_self hδ)
  let d' (n : ℕ) := ((t - ε n) / t) • d
  have dp (n) : 0 < t - ε n := sub_pos.mpr ((hs n).trans hδt)
  have radius (n) : ‖d' n‖ = t - ε n := by
    rw [show d' n = ((t - ε n) / t) • d from rfl, norm_smul,
      Real.norm_of_nonneg (div_pos (dp n) ht).le]
    exact div_mul_cancel₀ _ ht.ne'
  have inward (n) : ‖d - d' n‖ = ε n := by
    have e : d - d' n = (ε n / t) • d := by
      rw [sub_eq_iff_eq_add]
      unfold d'
      rw [← add_smul, ← add_div, add_sub_cancel, div_self ht.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (div_pos (hp n) ht).le]
    exact div_mul_cancel₀ _ ht.ne'
  have hd' : Tendsto d' atTop (𝓝 d) := by
    simpa [d', ht.ne'] using
      (((tendsto_const_nhds (x := t)).sub he).div_const t).smul (tendsto_const_nhds (x := d))
  have avoid (n) (y) (hy : greenProjection S y = θ) : ‖y‖ ≠ ‖d' n‖ := by
    rw [radius]
    intro h
    have eq := gap y hy (abs_lt.mpr ⟨by linarith [hs n], by linarith [hp n]⟩)
    linarith [hp n]
  let u (n) (a) := rotationAction a (d' n)
  let v (a) := rotationAction a d
  have hu (n a) : ‖u n a‖ = t - ε n := ((rotationAction a).norm_map _).trans (radius n)
  have du (n a) : ‖v a - u n a‖ = ε n := by
    unfold v u
    rw [← map_sub, (rotationAction a).norm_map, inward]
  have off (n a) : greenProjection S (u n a) ≠ θ :=
    fun h => avoid n _ h ((rotationAction a).norm_map _)
  let F (n : ℕ) (a : RotationGroup) := g.value (θ - greenProjection S (u n a))
  let f (a) := g.value (θ - greenProjection S (v a))
  have avg (n) : Integrable (F n) rotationHaar ∧
      (∫ a, F n a ∂rotationHaar) = g.value θ - greenPeriodize S (contactKernel (t - ε n)) θ +
        2 * Real.pi / 3 * (t - ε n) ^ 2 / S.vol := by
    rw [← radius]
    exact shell_green rotationHaar_orientationLaw hG g θ hθ (d' n)
      (by rw [radius]; exact dp n) (avoid n)
  let P (n : ℕ) (a : RotationGroup) := F n a + C
  have hi (n) : Integrable (P n) rotationHaar := (avg n).1.add (integrable_const C)
  have hn (n a) : 0 ≤ P n a := by
    unfold P F
    linarith [lower _ (sub_ne_zero.mpr (off n a).symm)]
  have hb (n) : (∫ a, P n a ∂rotationHaar) ≤ g.value θ + 2 * Real.pi / 3 * t ^ 2 / S.vol + C := by
    unfold P
    rw [integral_add (avg n).1 (integrable_const C), (avg n).2,
      integral_const, probReal_univ, one_smul]
    have hK : 0 ≤ greenPeriodize S (contactKernel (t - ε n)) θ :=
      tsum_nonneg fun _ => contactKernel_nonneg _ _
    have hv := vol_pos S
    have h := dp n
    refine add_le_add (add_le_add (sub_le_self _ hK) ?_) le_rfl
    have hle := sub_le_self t (hp n).le
    gcongr
  have hpj := (greenProjection_openQuotient S).continuous
  have ha : ∀ᵐ a ∂rotationHaar, greenProjection S (v a) ≠ θ := by
    let J := {a | greenProjection S (v a) = θ}
    have hm : Measurable v := rotationHaar_orientationLaw.meas.comp
      (measurable_id.prodMk (measurable_const (a := d)))
    have hJ : MeasurableSet J := (hpj.measurable.comp hm) (measurableSet_singleton θ)
    refine measure_eq_zero_iff_ae_notMem.mp (null_of_bounded_means hJ he hi hb hp hn ?_)
    intro n a h
    have hnear := (abs_le.mp (near (v a - u n a) (by rw [du]; exact hp n)
      (by rw [du]; linarith [hs n]))).1
    change -C ≤ g.value (greenProjection S (v a - u n a)) - _ at hnear
    rw [greenProjection_sub, show greenProjection S (v a) = θ from h, du] at hnear
    change 1 / ε n ≤ g.value (θ - greenProjection S (u n a)) + C
    rw [one_div]
    linarith
  have lim : ∀ᵐ a ∂rotationHaar, Tendsto (fun n => F n a) atTop (𝓝 (f a)) := by
    filter_upwards [ha] with a h
    have hne : θ - greenProjection S (v a) ≠ 0 := sub_ne_zero.mpr h.symm
    have hc : ContinuousAt g.value (θ - greenProjection S (v a)) :=
      g.continuous.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hne)
    exact hc.tendsto.comp ((tendsto_const_nhds (x := θ)).sub
      ((hpj.tendsto _).comp (((rotationAction a).continuous.tendsto d).comp hd')))
  have hf : Integrable f rotationHaar := by
    have h := Uniqueness.integrable_nonneg_ae_limit_le rotationHaar
      (f := fun a => f a + C) hi hn (lim.mono fun _ h => h.add_const C) hb
    exact (h.1.sub (integrable_const C)).congr
      (.of_forall fun a => add_sub_cancel_right (f a) C)
  refine ⟨hf, ?_⟩
  have bound (n) : ∀ᵐ a ∂rotationHaar, ‖F n a‖ ≤ D + 2 * ‖f a‖ := by
    filter_upwards [ha] with a h
    exact control (u n a) (v a) ((rotationAction a).norm_map d) (by rw [du, hu]; ring)
      (by rw [du]; exact hs n) (off n a) h
  have conv := tendsto_integral_of_dominated_convergence (fun a => D + 2 * ‖f a‖)
    (fun n => (avg n).1.aestronglyMeasurable)
    ((integrable_const D).add (hf.norm.const_mul 2)) bound lim
  have hr : Tendsto (fun n => t - ε n) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub he
  have hk := contact_limit S θ ht hr dp fun n => sub_le_self _ (hp n).le
  refine tendsto_nhds_unique conv ?_
  exact (((tendsto_const_nhds (x := g.value θ)).sub hk).add
    (((hr.pow 2).const_mul (2 * Real.pi / 3)).div_const S.vol)).congr fun n => (avg n).2.symm

end Transport

open Transport

variable {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)

-- Here only the open ball about the tag must be free of other nuclei.
private theorem sphere_nuclear_contact {c x : Phys} {t : ℝ} (ht : 0 < t)
    (hclear : ∀ p, crystalNucleus M p ≠ c → t ≤ ‖x - crystalNucleus M p‖) :
    letI := M.fintypeSite
    ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        greenPeriodize (Λ.supercell l hl) (contactKernel t)
          (greenProjection (Λ.supercell l hl) x - nucleusCell M l hl j s) =
      centreCharge M c * contactKernel t (x - c) := by
  classical
  let _ := M.fintypeSite
  unfold centreCharge
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  simp only [greenPeriodize_sub_nucleusCell]
  split_ifs with hs
  · obtain ⟨n₀, hn₀⟩ := hs
    rw [sum_tsum_supercell_split hl (fun n => contactKernel t (x - crystalNucleus M ⟨s, n⟩))
      n₀, hn₀]
    intro n hn
    exact contactKernel_eq_zero ht (hclear _ fun he =>
      hn (crystalNucleus_shift_eq M (he.trans hn₀.symm)))
  · have hz : ∀ n : Fin 3 → ℤ, contactKernel t (x - crystalNucleus M ⟨s, n⟩) = 0 :=
      fun n => contactKernel_eq_zero ht (hclear _ fun he => hs ⟨n, he⟩)
    simp only [hz, tsum_zero, Finset.sum_const_zero, mul_zero, zero_mul]

/-- The uniform spherical average of the held-electron potential. The radius is the
length of the vector rotated by normalized Haar measure. Only the open ball about
the tag must exclude nuclei other than the possible centre charge. -/
theorem tagged_sphere_average {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c x d : Phys) (hd : 0 < ‖d‖)
    (hnuc : ∀ p, crystalNucleus M p ≠ x)
    (hclear : ∀ p, crystalNucleus M p ≠ c → ‖d‖ ≤ ‖x - crystalNucleus M p‖)
    (q : Fin (spectators M l) → Cell × Fin 2)
    (hq : ∀ k, (q k).1 ≠ greenProjection (Λ.supercell l hl) x) :
    let S := Λ.supercell l hl
    let z := greenProjection S x
    Integrable (fun a => tagPotential M l hl g.value (z + greenProjection S (rotationAction a d)) q)
      rotationHaar ∧
    (∫ a, tagPotential M l hl g.value (z + greenProjection S (rotationAction a d)) q ∂rotationHaar) =
      tagPotential M l hl g.value z q -
        ∑ k, greenPeriodize S (contactKernel ‖d‖) ((q k).1 - z) +
        centreCharge M c * contactKernel ‖d‖ (x - c) - 2 * Real.pi / 3 * ‖d‖ ^ 2 / S.vol := by
  intro S z
  let _ := M.fintypeSite
  let w (a) := greenProjection S (rotationAction a d)
  let K := greenPeriodize S (contactKernel ‖d‖)
  let m := 2 * Real.pi / 3 * ‖d‖ ^ 2 / S.vol
  have hs (k) := green_sphere_average hG g ((q k).1 - z) (sub_ne_zero.mpr (hq k)) d hd
  have hn (j : Fin 3 → Fin l) (s : M.Site) :
      Integrable (fun a => g.value (z - nucleusCell M l hl j s + w a)) rotationHaar ∧
      (∫ a, g.value (z - nucleusCell M l hl j s + w a) ∂rotationHaar) =
        g.value (z - nucleusCell M l hl j s) - K (z - nucleusCell M l hl j s) + m := by
    simpa only [map_neg, greenProjection_neg, sub_neg_eq_add, norm_neg] using
      green_sphere_average hG g _ (greenProjection_sub_nucleusCell_ne_zero M l hl hnuc j s)
        (-d) (by rwa [norm_neg])
  have e : (fun a => tagPotential M l hl g.value (z + w a) q) =
      fun a => (∑ k, g.value ((q k).1 - z - w a)) -
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
          g.value (z - nucleusCell M l hl j s + w a) := by
    funext a
    unfold tagPotential
    simp only [sub_add_eq_sub_sub, add_sub_right_comm]
  have i : Integrable (fun a => ∑ k, g.value ((q k).1 - z - w a)) rotationHaar :=
    integrable_finsetSum _ fun k _ => (hs k).1
  have ij (j : Fin 3 → Fin l) : Integrable (fun a => ∑ s : M.Site, M.charge s *
      g.value (z - nucleusCell M l hl j s + w a)) rotationHaar :=
    integrable_finsetSum _ fun s _ => (hn j s).1.const_mul _
  have i' : Integrable (fun a => ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
      g.value (z - nucleusCell M l hl j s + w a)) rotationHaar :=
    integrable_finsetSum _ fun j _ => ij j
  change Integrable (fun a => tagPotential M l hl g.value (z + w a) q) rotationHaar ∧
    (∫ a, tagPotential M l hl g.value (z + w a) q ∂rotationHaar) = _
  rw [e]
  refine ⟨i.sub i', ?_⟩
  rw [integral_sub i i', integral_finsetSum _ fun k _ => (hs k).1,
    integral_finsetSum _ fun j _ => ij j]
  trans tagPotential M l hl (fun θ => g.value θ - K θ + m) z q
  · unfold tagPotential
    congr 1
    · exact Finset.sum_congr rfl fun k _ => (hs k).2
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun s _ => (hn j s).1.const_mul _]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul, (hn j s).2]
  rw [tagPotential_add M hl (fun θ => g.value θ - K θ) (fun _ => m),
    tagPotential_sub M hl g.value K, tagPotential_const]
  have hK : tagPotential M l hl K z q = (∑ k, K ((q k).1 - z)) -
      centreCharge M c * contactKernel ‖d‖ (x - c) := by
    unfold tagPotential K z S
    rw [sphere_nuclear_contact M hl hd hclear]
  rw [hK]
  unfold K m
  ring

end ThermalCrystals.Ground
