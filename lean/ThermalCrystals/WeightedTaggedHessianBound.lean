module

public import ThermalCrystals.TaggedHessianOfWeighted

/-! # The bound of the weighted tagged Hessian

The estimate for the shells of the count, `WeightedShellTransfer`, bounds the weighted second
derivatives near a point by the weighted kinetic energy, a moment of the count and the field
energy near this point. The proof is completed in two steps. Both use that every moment of the
count in a ball of fixed radius is bounded.

* An integration by parts bounds the weighted kinetic energy by a moment of the count and the root
  of the unweighted second derivatives in a larger ball.
* Let `s` be the supremum over the centres of the weighted second derivatives. The larger ball is
  covered by `K` balls of the original radius, so `s ≤ A + D √(K s)`, which bounds `s`. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Interacting
open RadialCountCutoff TaggedHessian

/-! ### Moments of the count -/

theorem integrable_count_pow (S : Lattice) {N : ℕ} {U : Set Cell} (hU : MeasurableSet U) (p : ℕ)
    (u : SpaceSpinL2 S N) :
    Integrable (fun q => (1 + electronCount U q)^p * ‖u q‖^2) (fermionConfigMeasure S N) :=
  ((Lp.memLp u).norm.integrable_sq).bdd_mul (((measurable_electronCount hU).const_add 1).pow_const p).aestronglyMeasurable
    (c := (1 + N)^p) (.of_forall fun q => by
      have h := electronCount_le U q
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _)

/-! ### The weighted second derivatives -/

/-- The part of `weightedTagH2` with the second derivatives. -/
def weightedTagHess (S : Lattice) {N : ℕ} (θ : Cell → ℝ) (U : Set Cell) (m : ℕ)
    (u : SpaceSpinL2 S N) : ℝ :=
  ∑ i, ∫ q, θ (q i).1 * (1 + electronCount U q)^m * ∑ j, ‖WeightedDerivatives.second S u i j q‖^2
    ∂fermionConfigMeasure S N

section Column
variable (S : Lattice) {N : ℕ}

theorem hessSum_integrable (u : SpaceSpinL2 S N) (i : Fin N) :
    Integrable (fun q => ∑ j, ‖WeightedDerivatives.second S u i j q‖^2) (fermionConfigMeasure S N) :=
  integrable_finsetSum _ fun _ _ => (Lp.memLp _).norm.integrable_sq

theorem tagWeight_measurable (θ : C(Cell, ℝ)) {U : Set Cell} (hU : MeasurableSet U) (m : ℕ) (i : Fin N) :
    Measurable (fun q : SectorConfig N => θ (q i).1 * (1 + electronCount U q)^m) :=
  (θ.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i))).mul
    (((measurable_electronCount hU).const_add 1).pow_const m)

theorem tagWeight_bound (θ : C(Cell, ℝ)) (U : Set Cell) (m : ℕ) (i : Fin N) (q : SectorConfig N) :
    ‖θ (q i).1 * (1 + electronCount U q)^m‖ ≤ ‖θ‖ * (1 + N)^m := by
  have h := electronCount_le U q
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
  exact mul_le_mul (θ.norm_coe_le_norm _) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (pow_nonneg (by linarith) _) (norm_nonneg _)

theorem weightedTagHess_integrand_integrable (θ : C(Cell, ℝ)) {U : Set Cell} (hU : MeasurableSet U)
    (m : ℕ) (u : SpaceSpinL2 S N) (i : Fin N) :
    Integrable (fun q => θ (q i).1 * (1 + electronCount U q)^m * ∑ j, ‖WeightedDerivatives.second S u i j q‖^2)
      (fermionConfigMeasure S N) :=
  (hessSum_integrable S u i).bdd_mul (tagWeight_measurable θ hU m i).aestronglyMeasurable
    (.of_forall fun q => tagWeight_bound θ U m i q)

theorem weightedTagHess_nonneg (θ : Cell → ℝ) (hθ : ∀ x, 0 ≤ θ x) (U : Set Cell) (m : ℕ)
    (u : SpaceSpinL2 S N) : 0 ≤ weightedTagHess S θ U m u :=
  Finset.sum_nonneg fun i _ => integral_nonneg fun q =>
    mul_nonneg (mul_nonneg (hθ _) (pow_nonneg (by linarith [(electronCount_le U q).1]) _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Monotonicity in the weight. -/
theorem weightedTagHess_le (θ : Cell → ℝ) (hθ : ∀ x, 0 ≤ θ x) (U : Set Cell) (m : ℕ)
    (θ' : C(Cell, ℝ)) {U' : Set Cell} (hU' : MeasurableSet U') (m' : ℕ)
    (h : ∀ (q : SectorConfig N) (i : Fin N),
      θ (q i).1 * (1 + electronCount U q)^m ≤ θ' (q i).1 * (1 + electronCount U' q)^m')
    (u : SpaceSpinL2 S N) : weightedTagHess S θ U m u ≤ weightedTagHess S θ' U' m' u := by
  refine Finset.sum_le_sum fun i _ => integral_mono_of_nonneg (.of_forall fun q => ?_)
    (weightedTagHess_integrand_integrable S θ' hU' m' u i) (.of_forall fun q => ?_)
  · exact mul_nonneg (mul_nonneg (hθ _) (pow_nonneg (by linarith [(electronCount_le U q).1]) _))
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

/-- The second derivatives in a set are bounded by the unweighted ones with a cutoff that is one
on this set. -/
theorem localHess_le_weightedTagHess (u : SpaceSpinL2 S N) {U : Set Cell} (hU : MeasurableSet U)
    (θ : C(Cell, ℝ)) (hθ0 : ∀ x, 0 ≤ θ x) (hθ : ∀ x ∈ U, θ x = 1) :
    WeightedDerivatives.localHess S U u ≤ weightedTagHess S θ ∅ 0 u := by
  classical
  let μ := fermionConfigMeasure S N
  show ∑ i, ∑ j, ∫ q, (if (q i).1 ∈ U then (1:ℝ) else 0) * ‖WeightedDerivatives.second S u i j q‖^2 ∂μ ≤ _
  unfold weightedTagHess
  refine Finset.sum_le_sum fun i _ => ?_
  have meas : Measurable (fun q : SectorConfig N => if (q i).1 ∈ U then (1:ℝ) else 0) :=
    Measurable.ite ((measurable_fst.comp (measurable_pi_apply i)) hU) measurable_const measurable_const
  have hI (j : Fin 3) : Integrable
      (fun q => (if (q i).1 ∈ U then (1:ℝ) else 0) * ‖WeightedDerivatives.second S u i j q‖^2) μ :=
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

/-! ### The smooth indicator functions of balls -/

theorem profile_nonneg (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (x : Cell) : 0 ≤ (countProfile_cartesian S y ha).val x :=
  (countProfile_le_window S y ha fit x).1.1

theorem profile_le_one (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (x : Cell) : (countProfile_cartesian S y ha).val x ≤ 1 :=
  (countProfile_le_window S y ha fit x).1.2

/-- The profile of radius `a` is below every profile of radius `c ≥ 2a` about
the same centre. -/
theorem profile_le_larger (S : Lattice) (y : Phys) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : 2*a ≤ c) (fit : 2*c < greenInjectivityRadius S) (x : Cell) :
    (countProfile_cartesian S y ha).val x ≤ (countProfile_cartesian S y hc).val x := by
  have fita : 2*a < greenInjectivityRadius S := by linarith
  obtain ⟨r0, r1⟩ := countProfile_le_window S y ha fita x
  by_cases hx : x ∈ countWindow S y a
  · have hx' : x ∈ countWindow S y (c/2) := countWindow_mono S y (by linarith) hx
    rw [countProfile_plateau S y hc fit x hx']; exact r0.2
  · rw [indicator_of_notMem hx] at r1
    exact r1.trans (profile_nonneg S y hc fit x)

/-- The count in the ball of radius `2R` is at most the smooth count of radius `c ≥ 2R`. -/
theorem electronCount_le_profileSum (S : Lattice) (y : Phys) {R c : ℝ} (hc : 0 < c) (hRc : 2*R ≤ c)
    (fit : 2*c < greenInjectivityRadius S) {N : ℕ} (q : SectorConfig N) :
    electronCount (countWindow S y R) q ≤ ∑ k, (countProfile_cartesian S y hc).val (q k).1 := by
  rw [electronCount_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : (q k).1 ∈ countWindow S y R
  · rw [indicator_of_mem hk, countProfile_plateau S y hc fit _
      (countWindow_mono S y (by linarith) hk)]
  · rw [indicator_of_notMem hk]; exact profile_nonneg S y hc fit _

/-- The smooth indicator function of radius `b` is at most the sum of those of radius `a` around
the centres of a cover. -/
theorem profile_le_cover_sum (S : Lattice) (y : Phys) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {V : Finset Phys} (hV : closedBall (0:Phys) (2*b) ⊆ ⋃ v ∈ V, closedBall v a)
    (fitb : 2*b < greenInjectivityRadius S) (fita : 2*a < greenInjectivityRadius S) (x : Cell) :
    (countProfile_cartesian S y hb).val x ≤ ∑ v ∈ V, (countProfile_cartesian S (y + v) ha).val x := by
  obtain ⟨r0, r1⟩ := countProfile_le_window S y hb fitb x
  have nn (v : Phys) := profile_nonneg S (y + v) ha fita x
  by_cases hx : x ∈ countWindow S y b
  · obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨v, hv, hpv⟩ := mem_shift_of_cover hV hp
    have inW : (fun w => toCell (toCoord S w)) p ∈ countWindow S (y + v) (a/2) :=
      ⟨p, by rwa [show 2*(a/2) = a by ring], rfl⟩
    calc _ ≤ 1 := r0.2
      _ = (countProfile_cartesian S (y + v) ha).val ((fun w => toCell (toCoord S w)) p) :=
          (countProfile_plateau S (y + v) ha fita _ inW).symm
      _ ≤ _ := Finset.single_le_sum (f := fun v => (countProfile_cartesian S (y + v) ha).val
          ((fun w => toCell (toCoord S w)) p)) (fun v _ => nn v) hv
  · rw [indicator_of_notMem hx] at r1
    exact r1.trans (Finset.sum_nonneg fun v _ => nn v)

/-! ### The bound of the second derivatives -/

/-- The uniform bound of the weighted second derivatives. -/
def WeightedTagHessBound {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β) (m : ℕ) : Prop :=
  ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, B.weight t *
        weightedTagHess (Λ.supercell l hl) (countProfile_cartesian (Λ.supercell l hl) y ha).val
          (countWindow (Λ.supercell l hl) y R) m (B.ψ t) ≤ H

/-- The weighted second derivatives around every centre are at most `A + D √s`, where `s` stands
for the unweighted second derivatives in a larger ball with the same centre. -/
def WeightedHessianPreAbsorption {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β) (m : ℕ) : Prop :=
  ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ (b : ℝ) (hb : 0 < b) (A D : ℝ), 0 ≤ D ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, B.weight t *
          weightedTagHess (Λ.supercell l hl) (countProfile_cartesian (Λ.supercell l hl) y ha).val
            (countWindow (Λ.supercell l hl) y R) m (B.ψ t) ≤
        A + D * Real.sqrt (∑ t ∈ Finset.range J, B.weight t *
          weightedTagHess (Λ.supercell l hl) (countProfile_cartesian (Λ.supercell l hl) y hb).val ∅ 0 (B.ψ t))

/-- **The estimate for the shells of the count.** For all radii `a` and `R` there is a larger
radius `b` such that the weighted second derivatives around every centre are at most a constant
plus a constant times three terms: the kinetic energy with the weight `θ_b(xᵢ) (1 + N_b)^{k+2}`,
the moment of `1 + n_b` of order `2k + 5`, and the field energy in the ball of radius `b`.

The distance of the moves on the shell with count `K` is proportional to `h = h₀ K^{-(m+2)/2}`. So
the change of the smeared Coulomb energy, with the weight of the count, costs at most `C K^{m+2}
h²` times the count and the field energy, which is independent of `K`. All other terms are fixed
powers of `K` times the kinetic energy or the squared norm on the shell. -/
def WeightedShellTransfer {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β) (m : ℕ) (η : NeutralSmear) : Prop :=
  ∃ k : ℕ, ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ (b : ℝ) (hb : 0 < b) (A₀ C₀ : ℝ), 0 ≤ C₀ ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, B.weight t *
          weightedTagHess (Λ.supercell l hl) (countProfile_cartesian (Λ.supercell l hl) y ha).val
            (countWindow (Λ.supercell l hl) y R) m (B.ψ t) ≤
        A₀ + C₀ * ((∑ t ∈ Finset.range J, B.weight t *
            (WeightedDerivatives.weightedKinetic (Λ.supercell l hl) (countProfile_cartesian (Λ.supercell l hl) y hb).val
                (countProfile_cartesian (Λ.supercell l hl) y hb).val k (B.ψ t) +
              WeightedDerivatives.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y b) (2*(k+2)+1) (B.ψ t))) +
          (∫⁻ x, ENNReal.ofReal (CubePartition.fieldEnergy (closedBall 0 b)
              (fullSmearChart B.toGibbsCell η x (toCoord (Λ.supercell l hl) y))) ∂B.configurationLaw).toReal)

/-- **Absorption of the root.** Let `s` be the supremum over the centres of the weighted second
derivatives. Those in the larger ball are at most `K s`, by a finite cover, so `s ≤ A + D √(K s)`
and `s ≤ 2 |A| + D² K`. -/
theorem weightedTagHessBound_of_preAbsorption {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {𝒮 : StateFamily M β} {m : ℕ}
    (pre : WeightedHessianPreAbsorption 𝒮 m) : WeightedTagHessBound 𝒮 m := by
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
  filter_upwards [ev, eventually_fit Λ (ρ := 2 * (a + b))] with l hev hfit hl B hB y J
  let S := Λ.supercell l hl
  have fita : 2*a < greenInjectivityRadius S := by have := hfit hl; linarith
  have fitb : 2*b < greenInjectivityRadius S := by have := hfit hl; linarith
  let p := B.weight
  have hp (t : ℕ) : 0 ≤ p t := (B.weight_nonneg _)
  let Nn : ℝ := ((M.q*l^3 : ℕ) : ℝ)
  let F : Phys → ℝ := fun z => ∑ t ∈ Finset.range J, p t *
    weightedTagHess S (countProfile_cartesian S z ha).val (countWindow S z R) m (B.ψ t)
  let one : C(Cell, ℝ) := ContinuousMap.const Cell ((1 + Nn)^m)
  let T : ℝ := ∑ t ∈ Finset.range J, p t * weightedTagHess S one ∅ 0 (B.ψ t)
  have F0 (z : Phys) : 0 ≤ F z := Finset.sum_nonneg fun t _ => mul_nonneg (hp t)
    (weightedTagHess_nonneg S _ (profile_nonneg S z ha fita) _ _ _)
  have FT (z : Phys) : F z ≤ T := by
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp t)
    refine weightedTagHess_le S _ (profile_nonneg S z ha fita) _ _ one MeasurableSet.empty 0
      (fun q i => ?_) _
    have h := electronCount_le (countWindow S z R) q
    simp only [one, ContinuousMap.const_apply, pow_zero, mul_one]
    calc _ ≤ 1 * (1 + Nn)^m := mul_le_mul (profile_le_one S z ha fita _)
          (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_nonneg (by linarith) _) zero_le_one
      _ = _ := one_mul _
  have bdd : BddAbove (Set.range F) := ⟨T, by rintro _ ⟨z, rfl⟩; exact FT z⟩
  let s := ⨆ z, F z
  have Fs (z : Phys) : F z ≤ s := le_ciSup bdd z
  have s0 : 0 ≤ s := (F0 y).trans (Fs y)
  -- -- the second derivatives in the larger ball are at most `K s`
  have collar (z : Phys) : (∑ t ∈ Finset.range J, p t *
      weightedTagHess S (countProfile_cartesian S z hb).val ∅ 0 (B.ψ t)) ≤ K * s := by
    let θs : C(Cell, ℝ) := ∑ v ∈ V, (countProfile_cartesian S (z + v) ha).val
    have hθs : ⇑θs = fun x => ∑ v ∈ V, (countProfile_cartesian S (z + v) ha).val x := by
      funext x; simp [θs, ContinuousMap.sum_apply]
    have step (t : ℕ) : weightedTagHess S (countProfile_cartesian S z hb).val ∅ 0 (B.ψ t) ≤
        ∑ v ∈ V, weightedTagHess S (countProfile_cartesian S (z + v) ha).val (countWindow S (z + v) R) m
          (B.ψ t) := by
      calc _ ≤ weightedTagHess S θs ∅ 0 (B.ψ t) :=
            weightedTagHess_le S _ (profile_nonneg S z hb fitb) _ _ θs MeasurableSet.empty 0
              (fun q i => by
                simp only [pow_zero, mul_one, hθs]
                exact profile_le_cover_sum S z ha hb hV fitb fita _) _
        _ = ∑ v ∈ V, weightedTagHess S (countProfile_cartesian S (z + v) ha).val ∅ 0 (B.ψ t) := by
            rw [hθs]; exact weightedTagHess_sum S V _ MeasurableSet.empty 0 _
        _ ≤ _ := Finset.sum_le_sum fun v _ =>
            weightedTagHess_le S _ (profile_nonneg S (z + v) ha fita) _ _ _
              (measurableSet_radialCoreBall S (z + v) (2*R)) m (fun q i => by
                simp only [pow_zero, mul_one]
                exact le_mul_of_one_le_right (profile_nonneg S (z + v) ha fita _)
                  (one_le_pow₀ (by linarith [(electronCount_le (countWindow S (z + v) R) q).1]))) _
    calc _ ≤ ∑ t ∈ Finset.range J, p t * ∑ v ∈ V, weightedTagHess S (countProfile_cartesian S (z + v) ha).val
          (countWindow S (z + v) R) m (B.ψ t) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (step t) (hp t)
      _ = ∑ v ∈ V, F (z + v) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ _v ∈ V, s := Finset.sum_le_sum fun v _ => Fs (z + v)
      _ = K * s := by rw [Finset.sum_const, nsmul_eq_mul]
  have each (z : Phys) : F z ≤ A + D * Real.sqrt (K * s) :=
    (hev hl B hB z J).trans (by gcongr; exact collar z)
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

/-- The weighted kinetic energy is bounded by integration by parts with a moment of the count and
the root of the unweighted second derivatives in a larger ball. The field energy is bounded by
assumption. -/
theorem preAbsorption_of_transfer {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {𝒮 : StateFamily M β} {m : ℕ} {η : NeutralSmear}
    (moment : CountExpMoment 𝒮) (transfer : WeightedShellTransfer 𝒮 m η)
    (field : ∀ ρ : ℝ, UniformCollarEnergy 𝒮 η (closedBall 0 ρ)) :
    WeightedHessianPreAbsorption 𝒮 m := by
  obtain ⟨k, T⟩ := transfer
  intro a R ha hR
  obtain ⟨b, hb, A₀, C₀, hC₀, ev⟩ := T a R ha hR
  obtain ⟨Bd, hBd, bound⟩ := ballCount_derivative_bound hb
  let mk := 2*(k+2)+1
  obtain ⟨Mb, hMb, mom⟩ := moment.sum_moment (2*b) mk
  obtain ⟨Df, hDf⟩ := field b
  let cc := WeightedDerivatives.cutoffCost k Bd
  have hcc : 0 ≤ cc := by dsimp only [cc, WeightedDerivatives.cutoffCost]; have := hBd; positivity
  have h2b : 0 < 2*b := by positivity
  refine ⟨2*b, h2b, A₀ + C₀*((3/2)*(cc+1)*Mb + 1/2 + Mb + Df), C₀*((3/2)*Mb + 1/2), by positivity, ?_⟩
  filter_upwards [ev, eventually_fit Λ (ρ := 2 * (2 * b))] with l hev hfit hl B hB y J
  let S := Λ.supercell l hl
  have fit2 : 2*(2*b) < greenInjectivityRadius S := hfit hl
  have fit : 2*b < greenInjectivityRadius S := by linarith
  let P := windowProfiles S y hb hBd (bound y) fit
  let U := countWindow S y b
  let p := B.weight
  have hp (t : ℕ) : 0 ≤ p t := (B.weight_nonneg _)
  let WK := ∑ t ∈ Finset.range J, p t *
    WeightedDerivatives.weightedKinetic S (countProfile_cartesian S y hb).val (countProfile_cartesian S y hb).val k (B.ψ t)
  let Mo := ∑ t ∈ Finset.range J, p t * WeightedDerivatives.moment S U mk (B.ψ t)
  let H := ∑ t ∈ Finset.range J, p t * WeightedDerivatives.localHess S U (B.ψ t)
  let Hc := ∑ t ∈ Finset.range J, p t * weightedTagHess S (countProfile_cartesian S y h2b).val ∅ 0 (B.ψ t)
  let Fld := (∫⁻ x, ENNReal.ofReal (CubePartition.fieldEnergy (closedBall 0 b)
    (fullSmearChart B.toGibbsCell η x (toCoord S y))) ∂B.configurationLaw).toReal
  have core_bd : (∑ t ∈ Finset.range J, p t *
      weightedTagHess S (countProfile_cartesian S y ha).val (countWindow S y R) m (B.ψ t)) ≤
      A₀ + C₀*((WK + Mo) + Fld) := by
    have h := hev hl B hB y J
    rw [Finset.sum_congr rfl (fun t _ => mul_add (p t) _ _), Finset.sum_add_distrib] at h
    exact h
  have plateau : ∀ x ∈ U, (countProfile_cartesian S y h2b).val x = 1 := fun x hx =>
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
      have : 0 ≤ electronCount U q := Nat.cast_nonneg _
      positivity)
  have MoMb : Mo ≤ Mb := mom B hB y J
  have hFld : Fld ≤ Df := ENNReal.toReal_le_of_le_ofReal (NNReal.coe_nonneg Df)
    (le_of_le_of_eq (hDf l hl B hB _) ENNReal.ofReal_coe_nnreal.symm)
  let τ := 1 + Real.sqrt Hc
  have hτ : 1 ≤ τ := by dsimp only [τ]; linarith [Real.sqrt_nonneg Hc]
  have hτsq : Hc ≤ τ^2 := by
    dsimp only [τ]; nlinarith [Real.sq_sqrt hHc, Real.sqrt_nonneg Hc]
  have ibp := B.count_energy P k (Finset.range J) τ (by linarith)
  change 2*τ*WK ≤ 3*(τ*cc + τ^2)*Mo + H at ibp
  have WKb : WK ≤ (3/2)*(cc+τ)*Mb + τ/2 := by
    have h1 : 3*(τ*cc + τ^2)*Mo ≤ 3*(τ*cc + τ^2)*Mb :=
      mul_le_mul_of_nonneg_left MoMb (by positivity)
    have h2 : 2*τ*WK ≤ 2*τ*((3/2)*(cc+τ)*Mb + τ/2) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  calc _ ≤ A₀ + C₀*((WK + Mo) + Fld) := core_bd
    _ ≤ A₀ + C₀*((((3/2)*(cc+τ)*Mb + τ/2) + Mb) + Df) := by gcongr
    _ = _ := by dsimp only [τ]; ring

/-- The estimate for the shells, the exponential moment of the count and the bound of the field
energy give the bound of the weighted second derivatives. -/
theorem weightedTagHessBound_of_transfer {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {𝒮 : StateFamily M β} {m : ℕ}
    {η : NeutralSmear} (moment : CountExpMoment 𝒮) (transfer : WeightedShellTransfer 𝒮 m η)
    (field : ∀ ρ : ℝ, UniformCollarEnergy 𝒮 η (closedBall 0 ρ)) :
    WeightedTagHessBound 𝒮 m :=
  weightedTagHessBound_of_preAbsorption (preAbsorption_of_transfer moment transfer field)

/-! ### The wave function and its first derivatives -/

section Split
variable (S : Lattice) {N : ℕ}

/-- The weighted `H²` density is the sum of the terms with the wave function, its first and its
second derivatives. -/
theorem weightedTagH2_split (θ : C(Cell, ℝ)) {U : Set Cell} (hU : MeasurableSet U) (m : ℕ)
    (u : SpaceSpinL2 S N) :
    weightedTagH2 S θ U m u =
      (∑ i, ∫ q, θ (q i).1 * (1 + electronCount U q)^m * ‖u q‖^2 ∂fermionConfigMeasure S N) +
      (∑ i, ∫ q, θ (q i).1 * (1 + electronCount U q)^m * ∑ j, ‖WeightedDerivatives.first S u i j q‖^2
        ∂fermionConfigMeasure S N) +
      weightedTagHess S θ U m u := by
  unfold weightedTagH2 weightedTagHess
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have w := (tagWeight_measurable θ hU m i).aestronglyMeasurable (μ := fermionConfigMeasure S N)
  have I1 : Integrable (fun q => θ (q i).1 * (1 + electronCount U q)^m * ‖u q‖^2) (fermionConfigMeasure S N) :=
    ((Lp.memLp u).norm.integrable_sq).bdd_mul w (.of_forall fun q => tagWeight_bound θ U m i q)
  have I2 : Integrable (fun q => θ (q i).1 * (1 + electronCount U q)^m * ∑ j, ‖WeightedDerivatives.first S u i j q‖^2)
      (fermionConfigMeasure S N) :=
    (integrable_finsetSum _ fun j _ => (Lp.memLp _).norm.integrable_sq).bdd_mul w
      (.of_forall fun q => tagWeight_bound θ U m i q)
  have I3 := weightedTagHess_integrand_integrable S θ hU m u i
  refine (integral_congr_ae (.of_forall fun q => ?_)).trans
    ((integral_add (I1.add I2) I3).trans (congrArg (· + _) (integral_add I1 I2)))
  simp only [Pi.add_apply]; ring

end Split

/-- The term with the wave function is at most a moment of the count of one order higher. -/
theorem weighted_mass_le (S : Lattice) (y : Phys) {a c R : ℝ} (ha : 0 < a) (hac : a ≤ c) (hRc : R ≤ c)
    (fit : 2*a < greenInjectivityRadius S) {N : ℕ} (m : ℕ) (u : SpaceSpinL2 S N) :
    (∑ i, ∫ q, (countProfile_cartesian S y ha).val (q i).1 * (1 + electronCount (countWindow S y R) q)^m *
        ‖u q‖^2 ∂fermionConfigMeasure S N) ≤
      ∫ q, (1 + electronCount (torusBall S y (2*c)) q)^(m+1) * ‖u q‖^2 ∂fermionConfigMeasure S N := by
  let θ := (countProfile_cartesian S y ha).val
  let W := countWindow S y R
  let W' := torusBall S y (2*c)
  have hW : MeasurableSet W := measurableSet_radialCoreBall S y (2*R)
  have I (i : Fin N) : Integrable (fun q => θ (q i).1 * (1 + electronCount W q)^m * ‖u q‖^2)
      (fermionConfigMeasure S N) :=
    ((Lp.memLp u).norm.integrable_sq).bdd_mul (tagWeight_measurable θ hW m i).aestronglyMeasurable
      (.of_forall fun q => tagWeight_bound θ W m i q)
  rw [← integral_finsetSum _ fun i _ => I i]
  refine integral_mono (integrable_finsetSum _ fun i _ => I i)
    (integrable_count_pow S (measurableSet_radialCoreBall S y (2*c)) (m+1) u) fun q => ?_
  have hθ : ∑ i, θ (q i).1 ≤ electronCount W' q := by
    refine le_trans ?_ (electronCount_mono (image_mono (closedBall_subset_closedBall
      (show 2*a ≤ 2*c by linarith))) q)
    rw [electronCount_eq_sum]
    exact Finset.sum_le_sum fun i _ => (countProfile_le_window S y ha fit _).2
  have hn : electronCount W q ≤ electronCount W' q :=
    electronCount_mono (image_mono (closedBall_subset_closedBall (show 2*R ≤ 2*c by linarith))) q
  have n0 := (electronCount_le W q).1
  have n0' := (electronCount_le W' q).1
  dsimp only
  calc ∑ i, θ (q i).1 * (1 + electronCount W q)^m * ‖u q‖^2
      = (∑ i, θ (q i).1) * ((1 + electronCount W q)^m * ‖u q‖^2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ electronCount W' q * ((1 + electronCount W' q)^m * ‖u q‖^2) :=
        mul_le_mul hθ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _)
          (sq_nonneg _)) (by positivity) n0'
    _ ≤ (1 + electronCount W' q) * ((1 + electronCount W' q)^m * ‖u q‖^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- The term with the first derivatives is at most the weighted kinetic energy with a cutoff of
radius `c ≥ 2a, 2R`. -/
theorem weighted_gradient_le (S : Lattice) (y : Phys) {a c R : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : 2*a ≤ c) (hRc : 2*R ≤ c) (fit : 2*c < greenInjectivityRadius S) {N : ℕ} (m : ℕ)
    (u : SpaceSpinL2 S N) :
    (∑ i, ∫ q, (countProfile_cartesian S y ha).val (q i).1 * (1 + electronCount (countWindow S y R) q)^m *
        ∑ j, ‖WeightedDerivatives.first S u i j q‖^2 ∂fermionConfigMeasure S N) ≤
      WeightedDerivatives.weightedKinetic S (countProfile_cartesian S y hc).val (countProfile_cartesian S y hc).val m u := by
  let θ := (countProfile_cartesian S y ha).val
  let η := (countProfile_cartesian S y hc).val
  let W := countWindow S y R
  have hW : MeasurableSet W := measurableSet_radialCoreBall S y (2*R)
  have fita : 2*a < greenInjectivityRadius S := by linarith
  unfold WeightedDerivatives.weightedKinetic
  refine Finset.sum_le_sum fun i _ => ?_
  simp_rw [pair_self]
  have I (j : Fin 3) := weight_integrable η η m i (WeightedDerivatives.first S u i j)
  rw [← integral_finsetSum _ fun j _ => I j]
  refine integral_mono ((integrable_finsetSum _ fun j _ => (Lp.memLp _).norm.integrable_sq).bdd_mul
      (tagWeight_measurable θ hW m i).aestronglyMeasurable (.of_forall fun q => tagWeight_bound θ W m i q))
    (integrable_finsetSum _ fun j _ => I j) fun q => ?_
  dsimp only
  rw [← Finset.mul_sum, weight_eq]
  have n0 := (electronCount_le W q).1
  have hn := electronCount_le_profileSum S y hc hRc fit q
  have hθη := profile_le_larger S y ha hc hac fit (q i).1
  have s0 : 0 ≤ ∑ k, η (q k).1 := Finset.sum_nonneg fun k _ => profile_nonneg S y hc fit _
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine mul_le_mul hθη ?_ (pow_nonneg (by linarith) _) (profile_nonneg S y hc fit _)
  calc (1 + electronCount W q)^m ≤ (1 + ∑ k, η (q k).1)^m := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ (1 + ∑ k, η (q k).1)^(m+2) := pow_le_pow_right₀ (by linarith) (by omega)

/-- The bound of the weighted second derivatives gives the bound of the weighted tagged Hessian.
The term with the wave function is a moment of the count, and the term with the first derivatives
is bounded by integration by parts. -/
theorem weightedTaggedHessian_of_hessBound {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {𝒮 : StateFamily M β} {m : ℕ}
    (moment : CountExpMoment 𝒮) (hess : WeightedTagHessBound 𝒮 m) :
    WeightedTaggedHessian 𝒮 m := by
  intro a R ha hR
  let c := 2*a + 2*R
  have hc : 0 < c := by positivity
  have h2c : 0 < 2*c := by positivity
  obtain ⟨H₁, ev₁⟩ := hess a R ha hR
  obtain ⟨H₂, ev₂⟩ := hess (2*c) R h2c hR
  obtain ⟨Bd, hBd, bound⟩ := ballCount_derivative_bound hc
  let mk := 2*(m+2)+1
  obtain ⟨M₁, hM₁, mom₁⟩ := moment.sum_moment (2*c) (m+1)
  obtain ⟨M₂, hM₂, mom₂⟩ := moment.sum_moment (2*c) mk
  let cc := WeightedDerivatives.cutoffCost m Bd
  refine ⟨M₁ + (3*(cc+1)*M₂ + H₂)/2 + H₁, ?_⟩
  filter_upwards [ev₁, ev₂, eventually_fit Λ (ρ := 2 * (2 * c))] with l h₁ h₂ hfit hl B hB y J
  let S := Λ.supercell l hl
  have fit2 : 2*(2*c) < greenInjectivityRadius S := hfit hl
  have fit : 2*c < greenInjectivityRadius S := by linarith
  have fita : 2*a < greenInjectivityRadius S := by dsimp only [c] at fit; linarith [hR.le]
  let p := B.weight
  have hp (t : ℕ) : 0 ≤ p t := (B.weight_nonneg _)
  let θ := countProfile_cartesian S y ha
  let W := countWindow S y R
  have hW : MeasurableSet W := measurableSet_radialCoreBall S y (2*R)
  let U := countWindow S y c
  let P := windowProfiles S y hc hBd (bound y) fit
  let mass (t : ℕ) := ∑ i, ∫ q, θ.val (q i).1 * (1 + electronCount W q)^m * ‖B.ψ t q‖^2
    ∂fermionConfigMeasure S (M.q*l^3)
  let grad (t : ℕ) := ∑ i, ∫ q, θ.val (q i).1 * (1 + electronCount W q)^m *
    ∑ j, ‖WeightedDerivatives.first S (B.ψ t) i j q‖^2 ∂fermionConfigMeasure S (M.q*l^3)
  let WK := ∑ t ∈ Finset.range J, p t *
    WeightedDerivatives.weightedKinetic S (countProfile_cartesian S y hc).val (countProfile_cartesian S y hc).val m (B.ψ t)
  let Mo := ∑ t ∈ Finset.range J, p t * WeightedDerivatives.moment S U mk (B.ψ t)
  let H := ∑ t ∈ Finset.range J, p t * WeightedDerivatives.localHess S U (B.ψ t)
  have massB : ∑ t ∈ Finset.range J, p t * mass t ≤ M₁ :=
    le_trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (weighted_mass_le S y ha (by linarith) (by linarith) fita m (B.ψ t)) (hp t)) (mom₁ B hB y J)
  have gradWK : ∑ t ∈ Finset.range J, p t * grad t ≤ WK :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (weighted_gradient_le S y ha hc (by linarith) (by linarith) fit m (B.ψ t)) (hp t)
  have MoB : Mo ≤ M₂ := mom₂ B hB y J
  have plateau : ∀ x ∈ U, (countProfile_cartesian S y h2c).val x = 1 := fun x hx =>
    countProfile_plateau S y h2c fit2 x (by rwa [show 2*c/2 = c by ring])
  have HB : H ≤ H₂ := by
    refine le_trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp t)) (h₂ hl B hB y J)
    refine (localHess_le_weightedTagHess S (B.ψ t) (measurableSet_radialCoreBall S y (2*c)) _
      (profile_nonneg S y h2c fit2) plateau).trans ?_
    exact weightedTagHess_le S _ (profile_nonneg S y h2c fit2) _ _ _ hW m (fun q i => by
      simp only [pow_zero, mul_one]
      exact le_mul_of_one_le_right (profile_nonneg S y h2c fit2 _)
        (one_le_pow₀ (by linarith [(electronCount_le W q).1]))) _
  have ibp := B.count_energy P m (Finset.range J) 1 zero_le_one
  change 2*1*WK ≤ 3*(1*cc + 1^2)*Mo + H at ibp
  have hcc : 0 ≤ cc := by dsimp only [cc, WeightedDerivatives.cutoffCost]; have := hBd; positivity
  have WKB : WK ≤ (3*(cc+1)*M₂ + H₂)/2 := by
    have : 3*(1*cc + 1^2)*Mo ≤ 3*(cc+1)*M₂ := by
      rw [one_mul, one_pow]; exact mul_le_mul_of_nonneg_left MoB (by positivity)
    linarith
  have split (t : ℕ) : weightedTagH2 S θ.val W m (B.ψ t) =
      mass t + grad t + weightedTagHess S θ.val W m (B.ψ t) := weightedTagH2_split S θ.val hW m (B.ψ t)
  have hessB := h₁ hl B hB y J
  calc ∑ t ∈ Finset.range J, p t * weightedTagH2 S θ.val W m (B.ψ t)
      = (∑ t ∈ Finset.range J, p t * mass t) + (∑ t ∈ Finset.range J, p t * grad t) +
          ∑ t ∈ Finset.range J, p t * weightedTagHess S θ.val W m (B.ψ t) := by
        simp_rw [split, mul_add, Finset.sum_add_distrib]
    _ ≤ M₁ + (3*(cc+1)*M₂ + H₂)/2 + H₁ := by
        have := gradWK.trans WKB
        exact add_le_add (add_le_add massB this) hessB

/-! ### Conclusion -/

/-- The bound of the weighted tagged Hessian from the exponential moment of the count, the bound of
the field energy near a point, and the estimate for the shells. The field energy is bounded for one
of the smears, and the estimate for the shells is applied to this one. -/
theorem weightedTaggedHessian_of_transfer {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {𝒮 : StateFamily M β} {m : ℕ} (moment : CountExpMoment 𝒮) (field : LocalFieldBound 𝒮)
    (transfer : ∀ (η : NeutralSmear) (ρ : ℝ), GreenSmear ρ η.profile → WeightedShellTransfer 𝒮 m η) :
    WeightedTaggedHessian 𝒮 m := by
  obtain ⟨η, ρ, hη, -, collar⟩ := field 1 one_pos
  exact weightedTaggedHessian_of_hessBound moment (weightedTagHessBound_of_transfer moment
    (transfer η ρ hη) fun r => collar _ (isCompact_closedBall _ _))

end ThermalCrystals.Interacting
