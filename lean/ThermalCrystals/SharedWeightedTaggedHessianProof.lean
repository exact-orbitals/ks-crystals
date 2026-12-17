import ThermalCrystals.WarmLatticeWeightedHessian

/-! # The weighted tagged Hessian (B) from the two-scale shell transfer

This file formalizes the parts of the proof of the Weighted Hessian
lemma (B) that follow the shell transfer:

* the finite pure number moment on every fixed window, from the uniform
  exponential count moment on balls of one fixed radius (finite ball cover);
* claim (A): the count-weighted tag gradient is bounded through the
  finite-volume integration by parts by the pure moment and the square root
  of the unweighted collar Hessian;
* the scalar absorption `s ≤ A + D √(K s)`, where `s` is the supremum over
  chart centres of the weighted window Hessian and `K` counts the translated
  charts covering the collar;
* the unweighted neutral field energy enters only through
  `UniformGibbsCollarEnergy`, proved in the library.

The hypothesis is `WeightedShellTransfer`: the per-window output of the
canonical transfer with the count-dependent tag-to-anchor separation
`h = h₀ K^(−3/2)` (the scale table of (B)), whose long-field term is the
unweighted local field energy.
-/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate TaggedHessian

/-! ## Finite ball covers -/

theorem exists_finset_ball_cover (ρ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ V : Finset Phys, closedBall (0:Phys) ρ ⊆ ⋃ v ∈ V, closedBall v s := by
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0:Phys) ρ).elim_nhds_subcover (fun x => closedBall x s)
    (fun x _ => closedBall_mem_nhds x hs)
  exact ⟨t, ht⟩

theorem mem_shift_of_cover {y p : Phys} {ρ s : ℝ} {V : Finset Phys}
    (hV : closedBall (0:Phys) ρ ⊆ ⋃ v ∈ V, closedBall v s) (hp : p ∈ closedBall y ρ) :
    ∃ v ∈ V, p ∈ closedBall (y + v) s := by
  have h0 : p - y ∈ closedBall (0:Phys) ρ := by
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact mem_closedBall.mp hp
  obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp (hV h0)
  refine ⟨v, hv, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hpv ⊢
  rwa [show p - (y + v) = p - y - v by abel]

theorem radialCoreBall_cover (S : Lattice) (y : Phys) {ρ s : ℝ} {V : Finset Phys}
    (hV : closedBall (0:Phys) ρ ⊆ ⋃ v ∈ V, closedBall v s) :
    radialCoreBall S y ρ ⊆ ⋃ v ∈ V, radialCoreBall S (y + v) s := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨v, hv, hpv⟩ := mem_shift_of_cover hV hp
  exact mem_iUnion₂.mpr ⟨v, hv, p, hpv, rfl⟩

theorem taggedCount_eq_sum {N : ℕ} (U : Set Cell) (q : SectorConfig N) :
    taggedCount U q = ∑ i, U.indicator (fun _ => (1:ℝ)) (q i).1 := by
  classical
  simp [taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]

theorem taggedCount_biUnion_le {N : ℕ} (V : Finset Phys) (E : Phys → Set Cell) (q : SectorConfig N) :
    taggedCount (⋃ v ∈ V, E v) q ≤ ∑ v ∈ V, taggedCount (E v) q := by
  classical
  rw [taggedCount_eq_sum, Finset.sum_congr rfl fun v _ => taggedCount_eq_sum (E v) q, Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have nn (v : Phys) : 0 ≤ (E v).indicator (fun _ => (1:ℝ)) (q i).1 :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hm : (q i).1 ∈ ⋃ v ∈ V, E v
  · rw [indicator_of_mem hm]
    obtain ⟨v, hv, hE⟩ := mem_iUnion₂.mp hm
    calc (1:ℝ) = (E v).indicator (fun _ => (1:ℝ)) (q i).1 := (indicator_of_mem hE (fun _ => (1:ℝ))).symm
      _ ≤ _ := Finset.single_le_sum (f := fun v => (E v).indicator (fun _ => (1:ℝ)) (q i).1)
          (fun v _ => nn v) hv
  · rw [indicator_of_notMem hm]; exact Finset.sum_nonneg fun v _ => nn v

theorem taggedCount_mono' {N : ℕ} {U U' : Set Cell} (h : U ⊆ U') (q : SectorConfig N) :
    taggedCount U q ≤ taggedCount U' q := by
  rw [taggedCount_eq_sum, taggedCount_eq_sum]
  exact Finset.sum_le_sum fun i _ => indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

theorem taggedCount_nonneg' {N : ℕ} (U : Set Cell) (q : SectorConfig N) : 0 ≤ taggedCount U q :=
  (taggedCount_le U q).1

/-! ## Pure count moments on every fixed window -/

theorem count_moment_integrable (S : Lattice) {N : ℕ} {U : Set Cell} (hU : MeasurableSet U) (p : ℕ)
    (u : SpaceSpinL2 S N) :
    Integrable (fun q => (1 + taggedCount U q)^p * ‖u q‖^2) (fermionConfigMeasure S N) :=
  ((Lp.memLp u).norm.integrable_sq).bdd_mul (((measurable_taggedCount hU).const_add 1).pow_const p).aestronglyMeasurable
    (c := (1 + N)^p) (.of_forall fun q => by
      have h := taggedCount_le U q
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _)

/-- **Finite pure moments on every window.** The uniform exponential count
moment on balls of one radius bounds the pure count moment of every order on
every window of fixed radius, through a finite ball cover. -/
theorem window_count_moment {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (moment : GibbsCountExpMoment Λ M β) (ρ : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        ∫ q, (1 + taggedCount (radialCoreBall (Λ.supercell l hl) y ρ) q)^p * ‖B.ψ t q‖^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤ C := by
  classical
  obtain ⟨r, hr, c, hc, D, hD, mom⟩ := moment
  obtain ⟨V₀, hV₀⟩ := exists_finset_ball_cover ρ hr
  let V := insert (0:Phys) V₀
  have hV : closedBall (0:Phys) ρ ⊆ ⋃ v ∈ V, closedBall v r :=
    hV₀.trans (biUnion_subset_biUnion_left (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
  have hK : 1 ≤ V.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  have hden : 0 < 1 - Real.exp (-c/2) := by
    have : Real.exp (-c/2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let E := D / (1 - Real.exp (-c/2))
  have hE : 0 ≤ E := div_nonneg hD.le hden.le
  let b := c/2
  have hb : 0 < b := by positivity
  let Mb := ((p+1).factorial * Real.exp (2*b) / b^(p+1)) * E
  have hMb : 0 ≤ Mb := by positivity
  let K : ℝ := V.card
  refine ⟨K^p * (K * Mb), by positivity, fun {l} {hl} B y J => ?_⟩
  let S := Λ.supercell l hl
  let μ := fermionConfigMeasure S (M.q*l^3)
  let W := radialCoreBall S y ρ
  let n (v : Phys) (q : SectorConfig (M.q*l^3)) : ℝ := taggedCount (radialCoreBall S (y + v) r) q
  have hcov := radialCoreBall_cover S y hV
  have point (q : SectorConfig (M.q*l^3)) :
      (1 + taggedCount W q)^p ≤ K^p * ∑ v ∈ V, (1 + n v q)^(p+1) := by
    have h1 : 1 + taggedCount W q ≤ ∑ v ∈ V, (1 + n v q) := by
      have := (taggedCount_mono' hcov q).trans (taggedCount_biUnion_le V _ q)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (1:ℝ) ≤ V.card := by exact_mod_cast hK
      linarith
    have h0 : 1 ≤ 1 + taggedCount W q := by linarith [taggedCount_nonneg' W q]
    calc (1 + taggedCount W q)^p ≤ (1 + taggedCount W q)^(p+1) := pow_le_pow_right₀ h0 (by omega)
      _ ≤ (∑ v ∈ V, (1 + n v q))^(p+1) := pow_le_pow_left₀ (by linarith) h1 _
      _ ≤ _ := pow_sum_le_card_mul_sum_pow (fun v _ => by linarith [taggedCount_nonneg' (radialCoreBall S (y + v) r) q]) p
  have each (v : Phys) : ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
      ∫ q, (1 + n v q)^(p+1) * ‖B.ψ t q‖^2 ∂μ ≤ Mb := by
    obtain ⟨sm, tb⟩ := B.window_moment_bound (p+1) (measurableSet_radialCoreBall S (y+v) r) hb
      subset_rfl (mom B (y+v)).2
    refine le_trans ?_ tb
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) (Summable.sum_le_tsum _
      (fun t _ => mul_nonneg (canonicalGibbs_pos _ _).le (integral_nonneg fun q => by
        have : 0 ≤ WardPilot.patchN (radialCoreBall S (y+v) r) q := Nat.cast_nonneg _
        positivity)) sm)
    rfl
  have hint (v : Phys) (t : ℕ) := count_moment_integrable S (measurableSet_radialCoreBall S (y+v) r) (p+1) (B.ψ t)
  calc ∑ t ∈ Finset.range J, canonicalGibbs B.levels t * ∫ q, (1 + taggedCount W q)^p * ‖B.ψ t q‖^2 ∂μ
      ≤ ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
          (K^p * ∑ v ∈ V, ∫ q, (1 + n v q)^(p+1) * ‖B.ψ t q‖^2 ∂μ) := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (canonicalGibbs_pos _ _).le
        rw [← integral_finsetSum _ fun v _ => hint v t, ← integral_const_mul]
        refine integral_mono (count_moment_integrable S (measurableSet_radialCoreBall S y ρ) p _)
          ((integrable_finsetSum _ fun v _ => hint v t).const_mul _) fun q => ?_
        dsimp only
        calc (1 + taggedCount W q)^p * ‖B.ψ t q‖^2
            ≤ (K^p * ∑ v ∈ V, (1 + n v q)^(p+1)) * ‖B.ψ t q‖^2 :=
              mul_le_mul_of_nonneg_right (point q) (sq_nonneg _)
          _ = _ := by rw [mul_assoc, Finset.sum_mul]
    _ = K^p * ∑ v ∈ V, ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
          ∫ q, (1 + n v q)^(p+1) * ‖B.ψ t q‖^2 ∂μ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => by ring
    _ ≤ K^p * ∑ _v ∈ V, Mb := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => each v) (by positivity)
    _ = K^p * (K * Mb) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The weighted diagonal tag Hessian -/

/-- The weighted diagonal tag Hessian of one column: the Hessian part of
`weightedTagH2`. -/
def weightedTagHess (S : Lattice) {N : ℕ} (θ : Cell → ℝ) (U : Set Cell) (m : ℕ)
    (u : SpaceSpinL2 S N) : ℝ :=
  ∑ i, ∫ q, θ (q i).1 * (1 + taggedCount U q)^m * ∑ j, ‖WardPilot.second S u i j q‖^2
    ∂fermionConfigMeasure S N

section Column
variable (S : Lattice) {N : ℕ}

theorem hessSum_integrable (u : SpaceSpinL2 S N) (i : Fin N) :
    Integrable (fun q => ∑ j, ‖WardPilot.second S u i j q‖^2) (fermionConfigMeasure S N) :=
  integrable_finsetSum _ fun _ _ => (Lp.memLp _).norm.integrable_sq

theorem tagWeight_measurable (θ : C(Cell, ℝ)) {U : Set Cell} (hU : MeasurableSet U) (m : ℕ) (i : Fin N) :
    Measurable (fun q : SectorConfig N => θ (q i).1 * (1 + taggedCount U q)^m) :=
  (θ.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i))).mul
    (((measurable_taggedCount hU).const_add 1).pow_const m)

theorem tagWeight_bound (θ : C(Cell, ℝ)) (U : Set Cell) (m : ℕ) (i : Fin N) (q : SectorConfig N) :
    ‖θ (q i).1 * (1 + taggedCount U q)^m‖ ≤ ‖θ‖ * (1 + N)^m := by
  have h := taggedCount_le U q
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
  exact mul_le_mul (θ.norm_coe_le_norm _) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (pow_nonneg (by linarith) _) (norm_nonneg _)

theorem weightedTagHess_integrand_integrable (θ : C(Cell, ℝ)) {U : Set Cell} (hU : MeasurableSet U)
    (m : ℕ) (u : SpaceSpinL2 S N) (i : Fin N) :
    Integrable (fun q => θ (q i).1 * (1 + taggedCount U q)^m * ∑ j, ‖WardPilot.second S u i j q‖^2)
      (fermionConfigMeasure S N) :=
  (hessSum_integrable S u i).bdd_mul (tagWeight_measurable θ hU m i).aestronglyMeasurable
    (.of_forall fun q => tagWeight_bound θ U m i q)

theorem weightedTagHess_nonneg (θ : Cell → ℝ) (hθ : ∀ x, 0 ≤ θ x) (U : Set Cell) (m : ℕ)
    (u : SpaceSpinL2 S N) : 0 ≤ weightedTagHess S θ U m u :=
  Finset.sum_nonneg fun i _ => integral_nonneg fun q =>
    mul_nonneg (mul_nonneg (hθ _) (pow_nonneg (by linarith [(taggedCount_le U q).1]) _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Comparison of two weights. -/
theorem weightedTagHess_le (θ : Cell → ℝ) (hθ : ∀ x, 0 ≤ θ x) (U : Set Cell) (m : ℕ)
    (θ' : C(Cell, ℝ)) {U' : Set Cell} (hU' : MeasurableSet U') (m' : ℕ)
    (h : ∀ (q : SectorConfig N) (i : Fin N),
      θ (q i).1 * (1 + taggedCount U q)^m ≤ θ' (q i).1 * (1 + taggedCount U' q)^m')
    (u : SpaceSpinL2 S N) : weightedTagHess S θ U m u ≤ weightedTagHess S θ' U' m' u := by
  refine Finset.sum_le_sum fun i _ => integral_mono_of_nonneg (.of_forall fun q => ?_)
    (weightedTagHess_integrand_integrable S θ' hU' m' u i) (.of_forall fun q => ?_)
  · exact mul_nonneg (mul_nonneg (hθ _) (pow_nonneg (by linarith [(taggedCount_le U q).1]) _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (h q i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Linearity in the cutoff. -/
theorem weightedTagHess_sum {ι : Type*} (V : Finset ι) (θ : ι → C(Cell, ℝ)) {U : Set Cell}
    (hU : MeasurableSet U) (m : ℕ) (u : SpaceSpinL2 S N) :
    weightedTagHess S (fun x => ∑ v ∈ V, θ v x) U m u = ∑ v ∈ V, weightedTagHess S (θ v) U m u := by
  unfold weightedTagHess
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_finsetSum _ fun v _ => weightedTagHess_integrand_integrable S (θ v) hU m u i]
  congr 1
  funext q
  rw [Finset.sum_mul, Finset.sum_mul]

/-- The sharp local Hessian is below the unweighted tag Hessian of any
cutoff equal to one on the window. -/
theorem localHess_le_weightedTagHess (u : SpaceSpinL2 S N) {U : Set Cell} (hU : MeasurableSet U)
    (θ : C(Cell, ℝ)) (hθ0 : ∀ x, 0 ≤ θ x) (hθ : ∀ x ∈ U, θ x = 1) :
    WardPilot.localHess S U u ≤ weightedTagHess S θ ∅ 0 u := by
  classical
  let μ := fermionConfigMeasure S N
  show ∑ i, ∑ j, ∫ q, (if (q i).1 ∈ U then (1:ℝ) else 0) * ‖WardPilot.second S u i j q‖^2 ∂μ ≤ _
  unfold weightedTagHess
  refine Finset.sum_le_sum fun i _ => ?_
  have meas : Measurable (fun q : SectorConfig N => if (q i).1 ∈ U then (1:ℝ) else 0) :=
    Measurable.ite ((measurable_fst.comp (measurable_pi_apply i)) hU) measurable_const measurable_const
  have hI (j : Fin 3) : Integrable
      (fun q => (if (q i).1 ∈ U then (1:ℝ) else 0) * ‖WardPilot.second S u i j q‖^2) μ :=
    ((Lp.memLp _).norm.integrable_sq).bdd_mul meas.aestronglyMeasurable (c := 1)
      (.of_forall fun q => by split_ifs <;> simp)
  rw [← integral_finsetSum _ fun j _ => hI j]
  refine integral_mono (integrable_finsetSum _ fun j _ => hI j)
    (weightedTagHess_integrand_integrable S θ MeasurableSet.empty 0 u i) fun q => ?_
  simp only [pow_zero, mul_one]
  rw [← Finset.mul_sum]
  by_cases h : (q i).1 ∈ U
  · simp only [h, ite_true, hθ _ h, le_refl]
  · simp only [h, ite_false, zero_mul]
    exact mul_nonneg (hθ0 _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Column

/-! ## Window geometry -/

theorem profile_nonneg (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (x : Cell) : 0 ≤ (physicalCountProfile S y ha).val x :=
  (countProfile_le_window S y ha fit x).1.1

theorem profile_le_one (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (x : Cell) : (physicalCountProfile S y ha).val x ≤ 1 :=
  (countProfile_le_window S y ha fit x).1.2

/-- The profile of radius `a` is below every profile of radius `c ≥ 2a` about
the same centre. -/
theorem profile_le_larger (S : Lattice) (y : Phys) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : 2*a ≤ c) (fit : 2*c < greenInjectivityRadius S) (x : Cell) :
    (physicalCountProfile S y ha).val x ≤ (physicalCountProfile S y hc).val x := by
  have fita : 2*a < greenInjectivityRadius S := by linarith
  obtain ⟨r0, r1⟩ := countProfile_le_window S y ha fita x
  by_cases hx : x ∈ countWindow S y a
  · have hx' : x ∈ countWindow S y (c/2) := countWindow_mono S y (by linarith) hx
    rw [countProfile_plateau S y hc fit x hx']; exact r0.2
  · rw [indicator_of_notMem hx] at r1
    exact r1.trans (profile_nonneg S y hc fit x)

/-- A window of radius `2R` lies in the plateau of every profile of radius `c ≥ 2R`. -/
theorem taggedCount_le_profileSum (S : Lattice) (y : Phys) {R c : ℝ} (hc : 0 < c) (hRc : 2*R ≤ c)
    (fit : 2*c < greenInjectivityRadius S) {N : ℕ} (q : SectorConfig N) :
    taggedCount (countWindow S y R) q ≤ ∑ k, (physicalCountProfile S y hc).val (q k).1 := by
  rw [taggedCount_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : (q k).1 ∈ countWindow S y R
  · rw [indicator_of_mem hk, countProfile_plateau S y hc fit _
      (countWindow_mono S y (by linarith) hk)]
  · rw [indicator_of_notMem hk]; exact profile_nonneg S y hc fit _

/-- **Translated chart cover.** The profile of radius `b` is below the sum of
the profiles of radius `a` about the translated centres of a cover of the
ball of radius `2b` by balls of radius `a`. -/
theorem profile_le_cover_sum (S : Lattice) (y : Phys) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {V : Finset Phys} (hV : closedBall (0:Phys) (2*b) ⊆ ⋃ v ∈ V, closedBall v a)
    (fitb : 2*b < greenInjectivityRadius S) (fita : 2*a < greenInjectivityRadius S) (x : Cell) :
    (physicalCountProfile S y hb).val x ≤ ∑ v ∈ V, (physicalCountProfile S (y + v) ha).val x := by
  obtain ⟨r0, r1⟩ := countProfile_le_window S y hb fitb x
  have nn (v : Phys) := profile_nonneg S (y + v) ha fita x
  by_cases hx : x ∈ countWindow S y b
  · obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨v, hv, hpv⟩ := mem_shift_of_cover hV hp
    have inW : (fun w => toCell (toCoord S w)) p ∈ countWindow S (y + v) (a/2) :=
      ⟨p, by rwa [show 2*(a/2) = a by ring], rfl⟩
    calc _ ≤ 1 := r0.2
      _ = (physicalCountProfile S (y + v) ha).val ((fun w => toCell (toCoord S w)) p) :=
          (countProfile_plateau S (y + v) ha fita _ inW).symm
      _ ≤ _ := Finset.single_le_sum (f := fun v => (physicalCountProfile S (y + v) ha).val
          ((fun w => toCell (toCoord S w)) p)) (fun v _ => nn v) hv
  · rw [indicator_of_notMem hx] at r1
    exact r1.trans (Finset.sum_nonneg fun v _ => nn v)

/-! ## The Hessian part of (B), the open transfer and the absorption -/

/-- **The Hessian part of (B).** `GibbsWeightedTaggedHessian` restricted to
the diagonal tag Hessian. -/
def GibbsWeightedTagHessBound (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (m : ℕ) : Prop :=
  ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl)
    (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        weightedTagHess (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
          (countWindow (Λ.supercell l hl) y R) m (B.ψ t) ≤ H

/-- **(B) before the scalar absorption** ("the left side of (B) is initially
`≤ C_θ(1+√A_L)`"): the weighted window Hessian about every centre is
at most `A + D √(unweighted collar Hessian)` about the same centre. -/
def WeightedHessianPreAbsorption (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (m : ℕ) : Prop :=
  ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ (b : ℝ) (hb : 0 < b) (A D : ℝ), 0 ≤ D ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
          weightedTagHess (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
            (countWindow (Λ.supercell l hl) y R) m (B.ψ t) ≤
        A + D * Real.sqrt (∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
          weightedTagHess (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y hb).val ∅ 0 (B.ψ t))

/-- **Two-scale shell transfer (the scale table of (B)).**
For every tag cutoff radius `a` and count window radius `R` there is a
fixed outer radius `b` such that the count-weighted window Hessian about
every centre is at most a constant plus a constant times the count-weighted
tag kinetic energy `θ_b(xᵢ)(1+N_b)^(k+2)|∇ᵢΨ|²`, the pure count moment
`(1+n_b)^(2k+5)` and the **unweighted** Gibbs local field energy of the
smeared configuration on the chart ball of radius `b` about the centre.

This is the output of the pre-substitution shell estimates with the
microscopic tag-to-anchor separation `h = h₀ K^(−(m+2)/2)` on the dyadic
count shell `K` of the fixed macroscopic selector (`h₀ K^(−3/2)` for the
paper's `m = 1`): the long-field cost after the count weight is
`C K^(m+2) h² (P_K + E_K) ≤ C (P_K + E_K)`, every other shell cost is a fixed
power of `K` times the gated kinetic and count terms, and those are paid by
`(1+N)^(k+2)` and `(1+n)^(2k+5)`. -/
def WeightedShellTransfer (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (m : ℕ) (η : NeutralSmear) : Prop :=
  ∃ k : ℕ, ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ (b : ℝ) (hb : 0 < b) (A₀ C₀ : ℝ), 0 ≤ C₀ ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
          weightedTagHess (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
            (countWindow (Λ.supercell l hl) y R) m (B.ψ t) ≤
        A₀ + C₀ * ((∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
            (WardPilot.weightedKinetic (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y hb).val
                (physicalCountProfile (Λ.supercell l hl) y hb).val k (B.ψ t) +
              WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y b) (2*(k+2)+1) (B.ψ t))) +
          (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 b)
              (fullSmearChart B η x (toCoord (Λ.supercell l hl) y))) ∂B.configurationLaw).toReal)

/-- **Scalar absorption.** The pre-absorption bound closes: with `s` the
supremum over centres of the weighted window Hessian, the collar Hessian
about any centre is at most `K s` (finite translated chart cover), so
`s ≤ A + D √(K s)` and `s ≤ 2|A| + D² K`. -/
theorem weightedTagHessBound_of_preAbsorption {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {m : ℕ}
    (pre : WeightedHessianPreAbsorption Λ M β m) : GibbsWeightedTagHessBound Λ M β m := by
  classical
  intro a R ha hR
  obtain ⟨b, hb, A, D, hD, ev⟩ := pre a R ha hR
  obtain ⟨V₀, hV₀⟩ := exists_finset_ball_cover (2*b) ha
  let V := insert (0:Phys) V₀
  have hV : closedBall (0:Phys) (2*b) ⊆ ⋃ v ∈ V, closedBall v a :=
    hV₀.trans (biUnion_subset_biUnion_left (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
  let K : ℝ := V.card
  have hK : 0 < K := by
    have : 0 < V.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
    exact Nat.cast_pos.mpr this
  refine ⟨2*|A| + D^2*K, ?_⟩
  filter_upwards [ev, eventually_fit Λ (show 0 < 2*(a+b) by positivity)] with l hev hfit hl B y J
  let S := Λ.supercell l hl
  have fita : 2*a < greenInjectivityRadius S := by have := hfit hl; linarith
  have fitb : 2*b < greenInjectivityRadius S := by have := hfit hl; linarith
  let p := canonicalGibbs B.levels
  have hp (t : ℕ) : 0 ≤ p t := (canonicalGibbs_pos _ _).le
  let Nn : ℝ := ((M.q*l^3 : ℕ) : ℝ)
  let F : Phys → ℝ := fun z => ∑ t ∈ Finset.range J, p t *
    weightedTagHess S (physicalCountProfile S z ha).val (countWindow S z R) m (B.ψ t)
  let one : C(Cell, ℝ) := ContinuousMap.const Cell ((1 + Nn)^m)
  let T : ℝ := ∑ t ∈ Finset.range J, p t * weightedTagHess S one ∅ 0 (B.ψ t)
  have F0 (z : Phys) : 0 ≤ F z := Finset.sum_nonneg fun t _ => mul_nonneg (hp t)
    (weightedTagHess_nonneg S _ (profile_nonneg S z ha fita) _ _ _)
  have FT (z : Phys) : F z ≤ T := by
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp t)
    refine weightedTagHess_le S _ (profile_nonneg S z ha fita) _ _ one MeasurableSet.empty 0
      (fun q i => ?_) _
    have h := taggedCount_le (countWindow S z R) q
    simp only [one, ContinuousMap.const_apply, pow_zero, mul_one]
    calc _ ≤ 1 * (1 + Nn)^m := mul_le_mul (profile_le_one S z ha fita _)
          (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_nonneg (by linarith) _) zero_le_one
      _ = _ := one_mul _
  have bdd : BddAbove (Set.range F) := ⟨T, by rintro _ ⟨z, rfl⟩; exact FT z⟩
  let s := ⨆ z, F z
  have Fs (z : Phys) : F z ≤ s := le_ciSup bdd z
  have s0 : 0 ≤ s := (F0 y).trans (Fs y)
  -- the collar Hessian about any centre is at most `K s`
  have collar (z : Phys) : (∑ t ∈ Finset.range J, p t *
      weightedTagHess S (physicalCountProfile S z hb).val ∅ 0 (B.ψ t)) ≤ K * s := by
    let θs : C(Cell, ℝ) := ∑ v ∈ V, (physicalCountProfile S (z + v) ha).val
    have hθs : ⇑θs = fun x => ∑ v ∈ V, (physicalCountProfile S (z + v) ha).val x := by
      funext x; simp [θs, ContinuousMap.sum_apply]
    have step (t : ℕ) : weightedTagHess S (physicalCountProfile S z hb).val ∅ 0 (B.ψ t) ≤
        ∑ v ∈ V, weightedTagHess S (physicalCountProfile S (z + v) ha).val (countWindow S (z + v) R) m
          (B.ψ t) := by
      calc _ ≤ weightedTagHess S θs ∅ 0 (B.ψ t) :=
            weightedTagHess_le S _ (profile_nonneg S z hb fitb) _ _ θs MeasurableSet.empty 0
              (fun q i => by
                simp only [pow_zero, mul_one, hθs]
                exact profile_le_cover_sum S z ha hb hV fitb fita _) _
        _ = ∑ v ∈ V, weightedTagHess S (physicalCountProfile S (z + v) ha).val ∅ 0 (B.ψ t) := by
            rw [hθs]; exact weightedTagHess_sum S V _ MeasurableSet.empty 0 _
        _ ≤ _ := Finset.sum_le_sum fun v _ =>
            weightedTagHess_le S _ (profile_nonneg S (z + v) ha fita) _ _ _
              (measurableSet_radialCoreBall S (z + v) (2*R)) m (fun q i => by
                simp only [pow_zero, mul_one]
                exact le_mul_of_one_le_right (profile_nonneg S (z + v) ha fita _)
                  (one_le_pow₀ (by linarith [(taggedCount_le (countWindow S (z + v) R) q).1]))) _
    calc _ ≤ ∑ t ∈ Finset.range J, p t * ∑ v ∈ V, weightedTagHess S (physicalCountProfile S (z + v) ha).val
          (countWindow S (z + v) R) m (B.ψ t) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (step t) (hp t)
      _ = ∑ v ∈ V, F (z + v) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ _v ∈ V, s := Finset.sum_le_sum fun v _ => Fs (z + v)
      _ = K * s := by rw [Finset.sum_const, nsmul_eq_mul]
  have each (z : Phys) : F z ≤ A + D * Real.sqrt (K * s) :=
    (hev hl B z J).trans (by gcongr; exact collar z)
  have hs : s ≤ A + D * Real.sqrt (K * s) := ciSup_le each
  have hKs : 0 ≤ K * s := mul_nonneg hK.le s0
  set r := Real.sqrt (K * s) with hr
  have r2 : r^2 = K * s := Real.sq_sqrt hKs
  have amgm : 2*D*r ≤ D^2*K + s := by
    have h1 : 0 ≤ K * (D^2*K + s - 2*D*r) := by nlinarith [sq_nonneg (D*K - r)]
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hK (by linarith : D^2*K + s - 2*D*r < 0)
    linarith
  have fin : s ≤ 2*|A| + D^2*K := by nlinarith [le_abs_self A]
  exact (Fs y).trans fin

/-- **Claim (A) in the transfer.** The count-weighted tag kinetic
energy is bounded by integration by parts on the supercell torus through the
pure count moment and the square root of the unweighted collar Hessian; the
unweighted field energy is bounded by `UniformGibbsCollarEnergy`. -/
theorem preAbsorption_of_transfer {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {m : ℕ} {η : NeutralSmear}
    (moment : GibbsCountExpMoment Λ M β) (transfer : WeightedShellTransfer Λ M β m η)
    (field : ∀ ρ : ℝ, UniformGibbsCollarEnergy Λ M β η (closedBall 0 ρ)) :
    WeightedHessianPreAbsorption Λ M β m := by
  obtain ⟨k, T⟩ := transfer
  intro a R ha hR
  obtain ⟨b, hb, A₀, C₀, hC₀, ev⟩ := T a R ha hR
  obtain ⟨Bd, hBd, bound⟩ := ballCount_derivative_bound hb
  let mk := 2*(k+2)+1
  obtain ⟨Mb, hMb, mom⟩ := window_count_moment moment (2*b) mk
  obtain ⟨Df, hDf⟩ := field b
  let cc := WardPilot.cutoffCost k Bd
  have hcc : 0 ≤ cc := by dsimp only [cc, WardPilot.cutoffCost]; have := hBd; positivity
  have h2b : 0 < 2*b := by positivity
  refine ⟨2*b, h2b, A₀ + C₀*((3/2)*(cc+1)*Mb + 1/2 + Mb + Df), C₀*((3/2)*Mb + 1/2), by positivity, ?_⟩
  filter_upwards [ev, eventually_fit Λ (show 0 < 2*(2*b) by positivity)] with l hev hfit hl B y J
  let S := Λ.supercell l hl
  have fit2 : 2*(2*b) < greenInjectivityRadius S := hfit hl
  have fit : 2*b < greenInjectivityRadius S := by linarith
  let P := windowProfiles S y hb hBd (bound y) fit
  let U := countWindow S y b
  let p := canonicalGibbs B.levels
  have hp (t : ℕ) : 0 ≤ p t := (canonicalGibbs_pos _ _).le
  let WK := ∑ t ∈ Finset.range J, p t *
    WardPilot.weightedKinetic S (physicalCountProfile S y hb).val (physicalCountProfile S y hb).val k (B.ψ t)
  let Mo := ∑ t ∈ Finset.range J, p t * WardPilot.moment S U mk (B.ψ t)
  let H := ∑ t ∈ Finset.range J, p t * WardPilot.localHess S U (B.ψ t)
  let Hc := ∑ t ∈ Finset.range J, p t * weightedTagHess S (physicalCountProfile S y h2b).val ∅ 0 (B.ψ t)
  let Fld := (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 b)
    (fullSmearChart B η x (toCoord S y))) ∂B.configurationLaw).toReal
  have core_bd : (∑ t ∈ Finset.range J, p t *
      weightedTagHess S (physicalCountProfile S y ha).val (countWindow S y R) m (B.ψ t)) ≤
      A₀ + C₀*((WK + Mo) + Fld) := by
    have h := hev hl B y J
    rw [Finset.sum_congr rfl (fun t _ => mul_add (p t) _ _), Finset.sum_add_distrib] at h
    exact h
  have plateau : ∀ x ∈ U, (physicalCountProfile S y h2b).val x = 1 := fun x hx =>
    countProfile_plateau S y h2b fit2 x (by rwa [show 2*b/2 = b by ring])
  have HHc : H ≤ Hc := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (localHess_le_weightedTagHess S (B.ψ t) (measurableSet_radialCoreBall S y (2*b)) _
      (profile_nonneg S y h2b fit2) plateau) (hp t)
  have hH : 0 ≤ H := Finset.sum_nonneg fun t _ => mul_nonneg (hp t)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun q => by
      classical
      show 0 ≤ (if (q i).1 ∈ U then (1:ℝ) else 0) * _
      split_ifs <;> positivity)
  have hHc : 0 ≤ Hc := hH.trans HHc
  have hMo : 0 ≤ Mo := Finset.sum_nonneg fun t _ => mul_nonneg (hp t)
    (integral_nonneg fun q => by
      have : 0 ≤ WardPilot.patchN U q := Nat.cast_nonneg _
      positivity)
  have MoMb : Mo ≤ Mb := mom B y J
  have hFld : Fld ≤ Df := ENNReal.toReal_le_of_le_ofReal (NNReal.coe_nonneg Df)
    (le_of_le_of_eq (hDf l hl B _) ENNReal.ofReal_coe_nnreal.symm)
  let τ := 1 + Real.sqrt Hc
  have hτ : 1 ≤ τ := by dsimp only [τ]; linarith [Real.sqrt_nonneg Hc]
  have hτsq : Hc ≤ τ^2 := by
    dsimp only [τ]; nlinarith [Real.sq_sqrt hHc, Real.sqrt_nonneg Hc]
  have ibp := B.gibbs_count_energy P k (Finset.range J) τ (by linarith)
  change 2*τ*WK ≤ 3*(τ*cc + τ^2)*Mo + H at ibp
  have WKb : WK ≤ (3/2)*(cc+τ)*Mb + τ/2 := by
    have h1 : 3*(τ*cc + τ^2)*Mo ≤ 3*(τ*cc + τ^2)*Mb :=
      mul_le_mul_of_nonneg_left MoMb (by positivity)
    have h2 : 2*τ*WK ≤ 2*τ*((3/2)*(cc+τ)*Mb + τ/2) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  calc _ ≤ A₀ + C₀*((WK + Mo) + Fld) := core_bd
    _ ≤ A₀ + C₀*((((3/2)*(cc+τ)*Mb + τ/2) + Mb) + Df) := by gcongr
    _ = _ := by dsimp only [τ]; ring

/-- **The Hessian part of (B) from the two-scale transfer.** -/
theorem gibbsWeightedTagHessBound_of_transfer {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {m : ℕ}
    {η : NeutralSmear} (moment : GibbsCountExpMoment Λ M β) (transfer : WeightedShellTransfer Λ M β m η)
    (field : ∀ ρ : ℝ, UniformGibbsCollarEnergy Λ M β η (closedBall 0 ρ)) :
    GibbsWeightedTagHessBound Λ M β m :=
  weightedTagHessBound_of_preAbsorption (preAbsorption_of_transfer moment transfer field)

/-! ## The full weighted directional `H²` from its Hessian part -/

section Split
variable (S : Lattice) {N : ℕ}

theorem weightedTagH2_split (θ : C(Cell, ℝ)) {U : Set Cell} (hU : MeasurableSet U) (m : ℕ)
    (u : SpaceSpinL2 S N) :
    weightedTagH2 S θ U m u =
      (∑ i, ∫ q, θ (q i).1 * (1 + taggedCount U q)^m * ‖u q‖^2 ∂fermionConfigMeasure S N) +
      (∑ i, ∫ q, θ (q i).1 * (1 + taggedCount U q)^m * ∑ j, ‖WardPilot.first S u i j q‖^2
        ∂fermionConfigMeasure S N) +
      weightedTagHess S θ U m u := by
  unfold weightedTagH2 weightedTagHess
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have w := (tagWeight_measurable θ hU m i).aestronglyMeasurable (μ := fermionConfigMeasure S N)
  have I1 : Integrable (fun q => θ (q i).1 * (1 + taggedCount U q)^m * ‖u q‖^2) (fermionConfigMeasure S N) :=
    ((Lp.memLp u).norm.integrable_sq).bdd_mul w (.of_forall fun q => tagWeight_bound θ U m i q)
  have I2 : Integrable (fun q => θ (q i).1 * (1 + taggedCount U q)^m * ∑ j, ‖WardPilot.first S u i j q‖^2)
      (fermionConfigMeasure S N) :=
    (integrable_finsetSum _ fun j _ => (Lp.memLp _).norm.integrable_sq).bdd_mul w
      (.of_forall fun q => tagWeight_bound θ U m i q)
  have I3 := weightedTagHess_integrand_integrable S θ hU m u i
  refine (integral_congr_ae (.of_forall fun q => ?_)).trans
    ((integral_add (I1.add I2) I3).trans (congrArg (· + _) (integral_add I1 I2)))
  simp only [Pi.add_apply]; ring

end Split

/-- The weighted tag mass is a pure count moment of one order higher. -/
theorem weighted_mass_le (S : Lattice) (y : Phys) {a c R : ℝ} (ha : 0 < a) (hac : a ≤ c) (hRc : R ≤ c)
    (fit : 2*a < greenInjectivityRadius S) {N : ℕ} (m : ℕ) (u : SpaceSpinL2 S N) :
    (∑ i, ∫ q, (physicalCountProfile S y ha).val (q i).1 * (1 + taggedCount (countWindow S y R) q)^m *
        ‖u q‖^2 ∂fermionConfigMeasure S N) ≤
      ∫ q, (1 + taggedCount (radialCoreBall S y (2*c)) q)^(m+1) * ‖u q‖^2 ∂fermionConfigMeasure S N := by
  let θ := (physicalCountProfile S y ha).val
  let W := countWindow S y R
  let W' := radialCoreBall S y (2*c)
  have hW : MeasurableSet W := measurableSet_radialCoreBall S y (2*R)
  have I (i : Fin N) : Integrable (fun q => θ (q i).1 * (1 + taggedCount W q)^m * ‖u q‖^2)
      (fermionConfigMeasure S N) :=
    ((Lp.memLp u).norm.integrable_sq).bdd_mul (tagWeight_measurable θ hW m i).aestronglyMeasurable
      (.of_forall fun q => tagWeight_bound θ W m i q)
  rw [← integral_finsetSum _ fun i _ => I i]
  refine integral_mono (integrable_finsetSum _ fun i _ => I i)
    (count_moment_integrable S (measurableSet_radialCoreBall S y (2*c)) (m+1) u) fun q => ?_
  have hθ : ∑ i, θ (q i).1 ≤ taggedCount W' q := by
    refine le_trans ?_ (taggedCount_mono' (image_mono (closedBall_subset_closedBall
      (show 2*a ≤ 2*c by linarith))) q)
    rw [taggedCount_eq_sum]
    exact Finset.sum_le_sum fun i _ => (countProfile_le_window S y ha fit _).2
  have hn : taggedCount W q ≤ taggedCount W' q :=
    taggedCount_mono' (image_mono (closedBall_subset_closedBall (show 2*R ≤ 2*c by linarith))) q
  have n0 := (taggedCount_le W q).1
  have n0' := (taggedCount_le W' q).1
  dsimp only
  calc ∑ i, θ (q i).1 * (1 + taggedCount W q)^m * ‖u q‖^2
      = (∑ i, θ (q i).1) * ((1 + taggedCount W q)^m * ‖u q‖^2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ taggedCount W' q * ((1 + taggedCount W' q)^m * ‖u q‖^2) :=
        mul_le_mul hθ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _)
          (sq_nonneg _)) (by positivity) n0'
    _ ≤ (1 + taggedCount W' q) * ((1 + taggedCount W' q)^m * ‖u q‖^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- The weighted tag gradient is below the count-weighted kinetic energy of
the profile of radius `c ≥ 2a, 2R`, with kinetic exponent `m + 2`. -/
theorem weighted_gradient_le (S : Lattice) (y : Phys) {a c R : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : 2*a ≤ c) (hRc : 2*R ≤ c) (fit : 2*c < greenInjectivityRadius S) {N : ℕ} (m : ℕ)
    (u : SpaceSpinL2 S N) :
    (∑ i, ∫ q, (physicalCountProfile S y ha).val (q i).1 * (1 + taggedCount (countWindow S y R) q)^m *
        ∑ j, ‖WardPilot.first S u i j q‖^2 ∂fermionConfigMeasure S N) ≤
      WardPilot.weightedKinetic S (physicalCountProfile S y hc).val (physicalCountProfile S y hc).val m u := by
  let θ := (physicalCountProfile S y ha).val
  let η := (physicalCountProfile S y hc).val
  let W := countWindow S y R
  have hW : MeasurableSet W := measurableSet_radialCoreBall S y (2*R)
  have fita : 2*a < greenInjectivityRadius S := by linarith
  unfold WardPilot.weightedKinetic
  refine Finset.sum_le_sum fun i _ => ?_
  simp_rw [pair_self]
  have I (j : Fin 3) := weight_integrable η η m i (WardPilot.first S u i j)
  rw [← integral_finsetSum _ fun j _ => I j]
  refine integral_mono ((integrable_finsetSum _ fun j _ => (Lp.memLp _).norm.integrable_sq).bdd_mul
      (tagWeight_measurable θ hW m i).aestronglyMeasurable (.of_forall fun q => tagWeight_bound θ W m i q))
    (integrable_finsetSum _ fun j _ => I j) fun q => ?_
  dsimp only
  rw [← Finset.mul_sum, weight_eq]
  have n0 := (taggedCount_le W q).1
  have hn := taggedCount_le_profileSum S y hc hRc fit q
  have hθη := profile_le_larger S y ha hc hac fit (q i).1
  have s0 : 0 ≤ ∑ k, η (q k).1 := Finset.sum_nonneg fun k _ => profile_nonneg S y hc fit _
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine mul_le_mul hθη ?_ (pow_nonneg (by linarith) _) (profile_nonneg S y hc fit _)
  calc (1 + taggedCount W q)^m ≤ (1 + ∑ k, η (q k).1)^m := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ (1 + ∑ k, η (q k).1)^(m+2) := pow_le_pow_right₀ (by linarith) (by omega)

/-- **The full weighted directional `H²` (B) from its Hessian part and the
count moment.** The mass is a pure moment; the gradient is claim (A):
integration by parts at Young parameter one against the moment and the
unweighted collar Hessian. -/
theorem gibbsWeightedTaggedHessian_of_hessBound {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {m : ℕ}
    (moment : GibbsCountExpMoment Λ M β) (hess : GibbsWeightedTagHessBound Λ M β m) :
    GibbsWeightedTaggedHessian Λ M β m := by
  intro a R ha hR
  let c := 2*a + 2*R
  have hc : 0 < c := by positivity
  have h2c : 0 < 2*c := by positivity
  obtain ⟨H₁, ev₁⟩ := hess a R ha hR
  obtain ⟨H₂, ev₂⟩ := hess (2*c) R h2c hR
  obtain ⟨Bd, hBd, bound⟩ := ballCount_derivative_bound hc
  let mk := 2*(m+2)+1
  obtain ⟨M₁, hM₁, mom₁⟩ := window_count_moment moment (2*c) (m+1)
  obtain ⟨M₂, hM₂, mom₂⟩ := window_count_moment moment (2*c) mk
  let cc := WardPilot.cutoffCost m Bd
  refine ⟨M₁ + (3*(cc+1)*M₂ + H₂)/2 + H₁, ?_⟩
  filter_upwards [ev₁, ev₂, eventually_fit Λ (show 0 < 2*(2*c) by positivity)] with l h₁ h₂ hfit hl B y J
  let S := Λ.supercell l hl
  have fit2 : 2*(2*c) < greenInjectivityRadius S := hfit hl
  have fit : 2*c < greenInjectivityRadius S := by linarith
  have fita : 2*a < greenInjectivityRadius S := by dsimp only [c] at fit; linarith [hR.le]
  let p := canonicalGibbs B.levels
  have hp (t : ℕ) : 0 ≤ p t := (canonicalGibbs_pos _ _).le
  let θ := physicalCountProfile S y ha
  let W := countWindow S y R
  have hW : MeasurableSet W := measurableSet_radialCoreBall S y (2*R)
  let U := countWindow S y c
  let P := windowProfiles S y hc hBd (bound y) fit
  let mass (t : ℕ) := ∑ i, ∫ q, θ.val (q i).1 * (1 + taggedCount W q)^m * ‖B.ψ t q‖^2
    ∂fermionConfigMeasure S (M.q*l^3)
  let grad (t : ℕ) := ∑ i, ∫ q, θ.val (q i).1 * (1 + taggedCount W q)^m *
    ∑ j, ‖WardPilot.first S (B.ψ t) i j q‖^2 ∂fermionConfigMeasure S (M.q*l^3)
  let WK := ∑ t ∈ Finset.range J, p t *
    WardPilot.weightedKinetic S (physicalCountProfile S y hc).val (physicalCountProfile S y hc).val m (B.ψ t)
  let Mo := ∑ t ∈ Finset.range J, p t * WardPilot.moment S U mk (B.ψ t)
  let H := ∑ t ∈ Finset.range J, p t * WardPilot.localHess S U (B.ψ t)
  have massB : ∑ t ∈ Finset.range J, p t * mass t ≤ M₁ :=
    le_trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (weighted_mass_le S y ha (by linarith) (by linarith) fita m (B.ψ t)) (hp t)) (mom₁ B y J)
  have gradWK : ∑ t ∈ Finset.range J, p t * grad t ≤ WK :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (weighted_gradient_le S y ha hc (by linarith) (by linarith) fit m (B.ψ t)) (hp t)
  have MoB : Mo ≤ M₂ := mom₂ B y J
  have plateau : ∀ x ∈ U, (physicalCountProfile S y h2c).val x = 1 := fun x hx =>
    countProfile_plateau S y h2c fit2 x (by rwa [show 2*c/2 = c by ring])
  have HB : H ≤ H₂ := by
    refine le_trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp t)) (h₂ hl B y J)
    refine (localHess_le_weightedTagHess S (B.ψ t) (measurableSet_radialCoreBall S y (2*c)) _
      (profile_nonneg S y h2c fit2) plateau).trans ?_
    exact weightedTagHess_le S _ (profile_nonneg S y h2c fit2) _ _ _ hW m (fun q i => by
      simp only [pow_zero, mul_one]
      exact le_mul_of_one_le_right (profile_nonneg S y h2c fit2 _)
        (one_le_pow₀ (by linarith [(taggedCount_le W q).1]))) _
  have ibp := B.gibbs_count_energy P m (Finset.range J) 1 zero_le_one
  change 2*1*WK ≤ 3*(1*cc + 1^2)*Mo + H at ibp
  have hcc : 0 ≤ cc := by dsimp only [cc, WardPilot.cutoffCost]; have := hBd; positivity
  have WKB : WK ≤ (3*(cc+1)*M₂ + H₂)/2 := by
    have : 3*(1*cc + 1^2)*Mo ≤ 3*(cc+1)*M₂ := by
      rw [one_mul, one_pow]; exact mul_le_mul_of_nonneg_left MoB (by positivity)
    linarith
  have split (t : ℕ) : weightedTagH2 S θ.val W m (B.ψ t) =
      mass t + grad t + weightedTagHess S θ.val W m (B.ψ t) := weightedTagH2_split S θ.val hW m (B.ψ t)
  have hessB := h₁ hl B y J
  calc ∑ t ∈ Finset.range J, p t * weightedTagH2 S θ.val W m (B.ψ t)
      = (∑ t ∈ Finset.range J, p t * mass t) + (∑ t ∈ Finset.range J, p t * grad t) +
          ∑ t ∈ Finset.range J, p t * weightedTagHess S θ.val W m (B.ψ t) := by
        simp_rw [split, mul_add, Finset.sum_add_distrib]
    _ ≤ M₁ + (3*(cc+1)*M₂ + H₂)/2 + H₁ := by
        have := gradWK.trans WKB
        exact add_le_add (add_le_add massB this) hessB

/-! ## Assembly -/

/-- **(B) from the count moment and the two-scale transfer**, for a smear
whose unweighted collar field energy is uniform. -/
theorem gibbsWeightedTaggedHessian_of_transfer {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {m : ℕ}
    {η : NeutralSmear} (moment : GibbsCountExpMoment Λ M β) (transfer : WeightedShellTransfer Λ M β m η)
    (field : ∀ ρ : ℝ, UniformGibbsCollarEnergy Λ M β η (closedBall 0 ρ)) :
    GibbsWeightedTaggedHessian Λ M β m :=
  gibbsWeightedTaggedHessian_of_hessBound moment (gibbsWeightedTagHessBound_of_transfer moment transfer field)

/-- **(B) with the unweighted field energy discharged.** The library's
unweighted collar field energy (`physical_canonical_field_of_weyl`, with the
proved Euclidean premises) supplies the field term for its smear. The only
inputs are the count moment and the two-scale transfer for Green smears. -/
theorem gibbsWeightedTaggedHessian_of_moment_transfer {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {m : ℕ}
    (hβ : 0 < β) (moment : GibbsCountExpMoment Λ M β)
    (transfer : ∀ (η : NeutralSmear) (ρ : ℝ), GreenSmear ρ η.profile → WeightedShellTransfer Λ M β m η) :
    GibbsWeightedTaggedHessian Λ M β m := by
  obtain ⟨η, ρ, hη, -, field⟩ := physical_canonical_field_of_weyl M one_pos newtonEnclosedMassLaw
    euclidean_newton_poisson harmonicWeylLaw
  exact gibbsWeightedTaggedHessian_of_transfer moment (transfer η ρ hη)
    fun r => ((field β hβ fun _ _ => 0).2) _ (isCompact_closedBall _ _)

end ThermalCrystals.PhysicalBoundary
