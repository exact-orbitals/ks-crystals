module

public import ThermalCrystals.ForceBalanceShortPairMajorant
public import ThermalCrystals.WeightedTaggedHessian
public import ThermalCrystals.CountShellFacts
public import ThermalCrystals.TaggedHessianOfWeighted
public import ThermalCrystals.CellCoordinates

/-! # The Hessian localized to pairs, from the weighted tagged Hessian

The supercell is covered by balls of radius `D` around the `l³` lattice translates `y_k`. For an
electron in such a ball the smooth indicator function of radius `a = D + 1` is one, and an
electron within the distance `ρ` of it lies in a larger ball around `y_k`. So the number of these
electrons is at most the count `n` of the larger ball, and `n ≤ (1 + n)^m`. The sum of the uniform
bound of the weighted tagged Hessian over the centres gives the bound per unit cell. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ThermalCrystals.Interacting
open ForceBalance RadialCountCutoff
variable {N : ℕ}

/-- The unit cell of the lattice lies in a ball around the origin. -/
theorem exists_cover_radius (Λ : Lattice) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : Fin 3 → ℝ, (∀ i, f i ∈ Icc (0:ℝ) 1) → ‖fromCoord Λ f‖ ≤ D := by
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_fromCoord Λ).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun f hf =>
    (hC f (Set.mem_univ_pi.mpr hf)).trans (le_max_left _ _)⟩

/-- Every point of the supercell lies within the distance `D` of one of the `l³` lattice
translates. -/
theorem cover_point (Λ : Lattice) {D : ℝ}
    (hD : ∀ f : Fin 3 → ℝ, (∀ i, f i ∈ Icc (0:ℝ) 1) → ‖fromCoord Λ f‖ ≤ D)
    {l : ℕ} (hl : 1 ≤ l) (x : Cell) :
    ∃ k : Fin 3 → Fin l, ∃ p : Phys, toCell (toCoord (Λ.supercell l hl) p) = x ∧
      ‖p - fromCoord Λ (fun i => ((k i : ℕ) : ℝ))‖ ≤ D := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 3 → ℝ, toCell r = x :=
    ⟨fun i => Classical.choose (QuotientAddGroup.mk_surjective (x i)),
      funext fun i => Classical.choose_spec (QuotientAddGroup.mk_surjective (x i))⟩
  let c : Fin 3 → ℝ := fun i => Int.fract (r i)
  have hc : toCell c = x := by
    rw [← hr, ← toCell_add_int c (fun i => ⌊r i⌋)]
    congr 1
    funext i
    show Int.fract (r i) + ((⌊r i⌋ : ℤ) : ℝ) = r i
    exact Int.fract_add_floor (r i)
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  let s : Fin 3 → ℝ := fun i => (l:ℝ) * c i
  have s0 (i : Fin 3) : 0 ≤ s i := mul_nonneg hl0.le (Int.fract_nonneg _)
  have sl (i : Fin 3) : s i < l := by
    have := Int.fract_lt_one (r i)
    show (l:ℝ) * Int.fract (r i) < l
    nlinarith
  let k : Fin 3 → Fin l := fun i => ⟨⌊s i⌋₊, (Nat.floor_lt (s0 i)).mpr (sl i)⟩
  refine ⟨k, fromCoord (Λ.supercell l hl) c, ?_, ?_⟩
  · rw [toCoord_fromCoord]; exact hc
  · have h1 : (fun i => s i - ((k i : ℕ) : ℝ)) = (l:ℝ) • c - (fun i => ((k i : ℕ) : ℝ)) := by
      funext i; simp [s]
    have e : fromCoord (Λ.supercell l hl) c - fromCoord Λ (fun i => ((k i : ℕ) : ℝ)) =
        fromCoord Λ (fun i => s i - ((k i : ℕ) : ℝ)) := by
      rw [h1]
      simp only [fromCoord, Lattice.supercell, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.smul_mulVec, WithLp.toLp_sub]
    rw [e]
    exact hD _ fun i => ⟨sub_nonneg.mpr (Nat.floor_le (s0 i)),
      by linarith [Nat.lt_floor_add_one (s i)]⟩

/-- For an electron within the distance `D` of the centre, the smooth indicator function is one,
and the number of electrons within the distance `ρ` of it is at most the count in the larger ball.
-/
theorem pair_count_le (S : Lattice) {ρ D a R : ℝ} (ha : 0 < a) (haD : D ≤ a) (hR : D + ρ ≤ 2*R)
    (fit : 2*a < greenInjectivityRadius S) {y p : Phys} (hp : ‖p - y‖ ≤ D)
    (q : SectorConfig N) (t : Fin N) (ht : toCell (toCoord S p) = (q t).1) :
    (countProfile_cartesian S y ha).val (q t).1 = 1 ∧
      ∑ c ∈ Finset.univ.erase t, pairNear S centredChart ρ t c q ≤
        electronCount (countWindow S y R) q := by
  refine ⟨countProfile_plateau S y ha fit _ ⟨p, ?_, ht⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]; linarith
  rw [electronCount_eq_sum]
  have nn (c : Fin N) : 0 ≤ (countWindow S y R).indicator (fun _ => (1:ℝ)) (q c).1 :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  refine (Finset.sum_le_sum fun c _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => nn c)
  unfold pairNear
  split_ifs with h
  · set z := chartLift S centredChart ((q c).1 - (q t).1)
    have hz : toCell (toCoord S z) = (q c).1 - (q t).1 :=
      (chart_relative_inverse S centredChart).2 _
    have mem : (q c).1 ∈ countWindow S y R := by
      refine ⟨p + z, ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, show p + z - y = (p - y) + z by abel]
        linarith [norm_add_le (p - y) z]
      · show toCell (toCoord S (p + z)) = _
        rw [toCoord_add, toCell_add, ht, hz, add_sub_cancel]
    rw [indicator_of_mem mem]
  · exact nn c

/-- The Hessian localized to pairs is at most the sum over the centres of the weighted tagged
Hessians. -/
theorem pairLocalH2_le_cover (S : Lattice) {ι : Type*} [Fintype ι] (yk : ι → Phys)
    {ρ D a R : ℝ} (ha : 0 < a) (haD : D ≤ a) (hR : D + ρ ≤ 2*R)
    (fit : 2*a < greenInjectivityRadius S)
    (cov : ∀ x : Cell, ∃ k, ∃ p : Phys, toCell (toCoord S p) = x ∧ ‖p - yk k‖ ≤ D)
    {m : ℕ} (hm : 1 ≤ m) (u : SpaceSpinL2 S N) :
    pairLocalH2 S ρ u ≤ ∑ k, ENNReal.ofReal
      (weightedTagH2 S (countProfile_cartesian S (yk k) ha).val (countWindow S (yk k) R) m u) := by
  classical
  let θ : ι → Cell → ℝ := fun k => (countProfile_cartesian S (yk k) ha).val
  let n : ι → SectorConfig N → ℝ := fun k q => electronCount (countWindow S (yk k) R) q
  have θ01 (k : ι) (x : Cell) : θ k x ∈ Icc (0:ℝ) 1 := (countProfile_le_window S (yk k) ha fit x).1
  have h0 (t : Fin N) (q : SectorConfig N) : 0 ≤ tagH2Density S u t q := tagH2Density_nonneg S u t q
  have pn (t c : Fin N) (q : SectorConfig N) : 0 ≤ pairNear S centredChart ρ t c q := by
    unfold pairNear; split_ifs <;> norm_num
  let f : ι → Fin N → SectorConfig N → ℝ := fun k t q => θ k (q t).1 * (1 + n k q)^m * tagH2Density S u t q
  have f0 (k : ι) (t : Fin N) (q : SectorConfig N) : 0 ≤ f k t q :=
    mul_nonneg (mul_nonneg (θ01 k _).1 (pow_nonneg (by linarith [electronCount_nonneg (countWindow S (yk k) R) q]) _)) (h0 t q)
  have mn (k : ι) : Measurable (n k) :=
    measurable_electronCount (measurableSet_radialCoreBall S (yk k) (2*R))
  have mθ (k : ι) (t : Fin N) : Measurable fun q : SectorConfig N => θ k (q t).1 :=
    (countProfile_cartesian S (yk k) ha).val.continuous.measurable.comp (by fun_prop)
  have mf (k : ι) (t : Fin N) : Measurable (f k t) :=
    ((mθ k t).mul (((mn k).const_add 1).pow_const m)).mul (tagH2Density_measurable S u t)
  have hint (t : Fin N) : Integrable (tagH2Density S u t) (fermionConfigMeasure S N) := by
    have sq (g : SpaceSpinL2 S N) : Integrable (fun q => ‖g q‖^2) (fermionConfigMeasure S N) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    unfold tagH2Density
    exact ((sq u).add (integrable_finsetSum _ fun j _ => sq _)).add
      (integrable_finsetSum _ fun j _ => sq _)
  have fint (k : ι) (t : Fin N) : Integrable (f k t) (fermionConfigMeasure S N) := by
    refine (hint t).bdd_mul (c := (1 + N)^m) ((mθ k t).mul (((mn k).const_add 1).pow_const m)).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    have n0 := electronCount_nonneg (countWindow S (yk k) R) q
    have nN := electronCount_le_card (countWindow S (yk k) R) q
    rw [Real.norm_of_nonneg (mul_nonneg (θ01 k _).1 (pow_nonneg (by linarith) _))]
    calc θ k (q t).1 * (1 + n k q)^m ≤ 1 * (1 + N)^m := by
          gcongr
          exact (θ01 k _).2
      _ = _ := one_mul _
  -- pointwise
  have point (t : Fin N) (q : SectorConfig N) :
      ∑ c ∈ Finset.univ.erase t, ENNReal.ofReal (pairNear S centredChart ρ t c q * tagH2Density S u t q) ≤
        ∑ k, ENNReal.ofReal (f k t q) := by
    obtain ⟨k₀, p, hp, hpk⟩ := cov (q t).1
    obtain ⟨one, cnt⟩ := pair_count_le S ha haD hR fit hpk q t hp
    have n0 := electronCount_nonneg (countWindow S (yk k₀) R) q
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg (pn t c q) (h0 t q), ← Finset.sum_mul]
    have key : (∑ c ∈ Finset.univ.erase t, pairNear S centredChart ρ t c q) * tagH2Density S u t q ≤
        f k₀ t q := by
      show _ ≤ θ k₀ (q t).1 * (1 + n k₀ q)^m * tagH2Density S u t q
      rw [show θ k₀ (q t).1 = 1 from one, one_mul]
      gcongr
      · exact h0 t q
      · exact cnt.trans ((le_add_of_nonneg_left zero_le_one).trans
          (le_self_pow₀ (by linarith) (Nat.one_le_iff_ne_zero.mp hm)))
    exact (ENNReal.ofReal_le_ofReal key).trans
      (Finset.single_le_sum (f := fun k => ENNReal.ofReal (f k t q)) (fun _ _ => zero_le)
        (Finset.mem_univ k₀))
  have mpair (t c : Fin N) : Measurable fun q => ENNReal.ofReal (pairNear S centredChart ρ t c q *
      tagH2Density S u t q) :=
    ((pairNear_measurable S _ ρ t c).mul (tagH2Density_measurable S u t)).ennreal_ofReal
  calc pairLocalH2 S ρ u = ∑ t, ∫⁻ q, ∑ c ∈ Finset.univ.erase t,
        ENNReal.ofReal (pairNear S centredChart ρ t c q * tagH2Density S u t q) ∂fermionConfigMeasure S N := by
        unfold pairLocalH2
        exact Finset.sum_congr rfl fun t _ => (lintegral_finsetSum _ fun c _ => mpair t c).symm
    _ ≤ ∑ t, ∫⁻ q, ∑ k, ENNReal.ofReal (f k t q) ∂fermionConfigMeasure S N :=
        Finset.sum_le_sum fun t _ => lintegral_mono fun q => point t q
    _ = ∑ k, ∑ t, ∫⁻ q, ENNReal.ofReal (f k t q) ∂fermionConfigMeasure S N := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        exact lintegral_finsetSum _ fun k _ => (mf k t).ennreal_ofReal
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        change _ = ENNReal.ofReal (∑ t, ∫ q, f k t q ∂fermionConfigMeasure S N)
        rw [ENNReal.ofReal_sum_of_nonneg fun t _ => integral_nonneg fun q => f0 k t q]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (fint k t) (ae_of_all _ fun q => f0 k t q)]

/-- The uniform bound of the weighted tagged Hessian gives the bound of the Hessian localized to
pairs. -/
theorem pairLocalHessian_of_weighted {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {𝒮 : StateFamily M β} {m : ℕ} (hm : 1 ≤ m) (H : WeightedTaggedHessian 𝒮 m) : PairLocalHessian 𝒮 := by
  intro ρ hρ
  obtain ⟨D, D0, hD⟩ := exists_cover_radius Λ
  have ha : 0 < D + 1 := by linarith
  have hR0 : 0 < (D + ρ)/2 + 1 := by linarith
  obtain ⟨Hc, hH⟩ := H (D + 1) ((D + ρ)/2 + 1) ha hR0
  refine ⟨max Hc 0, ?_⟩
  filter_upwards [hH, eventually_fit Λ] with l hHl hfit hl B hB
  let S := Λ.supercell l hl
  let yk : (Fin 3 → Fin l) → Phys := fun k => fromCoord Λ (fun i => ((k i : ℕ) : ℝ))
  let W : (Fin 3 → Fin l) → ℕ → ℝ := fun k n => weightedTagH2 S
    (countProfile_cartesian S (yk k) ha).val (countWindow S (yk k) ((D + ρ)/2 + 1)) m (B.ψ n)
  have step (n : ℕ) : pairLocalH2 S ρ (B.ψ n) ≤ ∑ k, ENNReal.ofReal (W k n) :=
    pairLocalH2_le_cover S yk ha (by linarith) (by linarith) (hfit hl) (cover_point Λ hD hl) hm (B.ψ n)
  have W0 (k : Fin 3 → Fin l) (n : ℕ) : 0 ≤ W k n := by
    have fit := hfit hl
    refine Finset.sum_nonneg fun t _ => integral_nonneg fun q => ?_
    have θ0 := (countProfile_le_window S (yk k) ha fit (q t).1).1.1
    have n0 := electronCount_nonneg (countWindow S (yk k) ((D + ρ)/2 + 1)) q
    exact mul_nonneg (mul_nonneg θ0 (pow_nonneg (by linarith) _))
      (by have := tagH2Density_nonneg S (B.ψ n) t q; unfold tagH2Density at this; exact this)
  have g0 (n : ℕ) : 0 ≤ B.weight n := B.weight_nonneg n
  calc ∑' n, ENNReal.ofReal (B.weight n) * pairLocalH2 S ρ (B.ψ n)
      ≤ ∑' n, ENNReal.ofReal (B.weight n) * ∑ k, ENNReal.ofReal (W k n) :=
        tsum_le_tsum fun n => mul_le_mul_right (step n) _
    _ = ∑ k, ∑' n, ENNReal.ofReal (B.weight n * W k n) := by
        simp_rw [Finset.mul_sum, ← ENNReal.ofReal_mul (g0 _)]
        exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ ≤ ∑ _k : Fin 3 → Fin l, ENNReal.ofReal (max Hc 0) :=
        Finset.sum_le_sum fun k _ => ENNReal.tsum_le_of_sum_range_le fun J => by
          rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (g0 n) (W0 k n)]
          exact ENNReal.ofReal_le_ofReal ((hHl hl B hB (yk k) J).trans (le_max_left _ _))
    _ = ENNReal.ofReal (max Hc 0 * (l:ℝ)^3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul (le_max_right _ _)]
        congr 1
        rw [← ENNReal.ofReal_natCast]
        norm_num

/-- The uniform bound of the weighted tagged Hessian, with any exponent `m ≥ 1` of the count,
gives the bound of the short-range force. -/
theorem uniformShortForceMajorant_of_weightedHessian {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {𝒮 : StateFamily M β} {m : ℕ} (hm : 1 ≤ m) (H : WeightedTaggedHessian 𝒮 m)
    {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile) :
    UniformShortForceMajorant 𝒮 η :=
  uniformShortForceMajorant_of_pairLocalHessian hη (pairLocalHessian_of_weighted hm H)

end ThermalCrystals.Interacting
