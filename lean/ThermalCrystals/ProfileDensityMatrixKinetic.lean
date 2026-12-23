module

public import ThermalCrystals.GridNuclearDensity
public import ThermalCrystals.DensityMatrixKinetic
public import ThermalCrystals.H1Basics

/-! Kinetic energy of the operator `√σ p(-i∇) √σ`. It is finite if the multiplier `p` has a finite
second moment and `√σ` is in `H¹`. -/

open MeasureTheory Filter Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ThermalCrystals.GridMinimizer

/-- The weights have a finite second moment in the frequency. -/
def FourierWeights.FiniteMoment (p : FourierWeights) : Prop :=
  Summable fun i => p.w i * (1 + ∑ a : Fin 3, (freeEnum i a : ℝ) ^ 2)

private theorem gaussian_prod (t : ℝ) (n : Fin 3 → ℤ) :
    (∏ a : Fin 3, Real.exp (-(t * (n a : ℝ) ^ 2))) =
      Real.exp (-t * ∑ a : Fin 3, (n a : ℝ) ^ 2) := by
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem heatSeed_moment_summable :
    Summable (fun i => heatSeed i * (1 + ∑ a : Fin 3, (freeEnum i a : ℝ) ^ 2)) := by
  have hs : Summable (fun i : ℕ =>
      ∏ a : Fin 3, Real.exp (-((1 / 2 : ℝ) * (freeEnum i a : ℝ) ^ 2))) :=
    freeEnum.summable_iff.mpr (summable_prod_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
  refine Summable.of_nonneg_of_le (fun i => by
    exact mul_nonneg (heatSeed_pos i).le (by positivity)) (fun i => ?_) (hs.mul_left 2)
  let s := ∑ a : Fin 3, (freeEnum i a : ℝ) ^ 2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hb : 1 + s ≤ 2 * Real.exp (s / 2) := by
    have he := Real.add_one_le_exp (s / 2)
    linarith
  have hseed : heatSeed i = Real.exp (-s) := by
    simpa only [heatSeed, one_mul, neg_one_mul, s] using gaussian_prod 1 (freeEnum i)
  rw [hseed, gaussian_prod]
  calc
    Real.exp (-s) * (1 + s) ≤ Real.exp (-s) * (2 * Real.exp (s / 2)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * s) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

theorem heatWeights_finiteMoment : heatWeights.FiniteMoment := by
  unfold FourierWeights.FiniteMoment
  convert heatSeed_moment_summable.mul_left heatZ⁻¹ using 1
  funext i
  simp only [heatWeights, div_eq_mul_inv]
  ring

theorem FourierWeights.uniform_finiteMoment (N : ℕ) (hN : 0 < N) :
    (uniform N hN).FiniteMoment := by
  apply (hasSum_sum_of_ne_finset_zero (s := Finset.range N) ?_).summable
  intro i hi
  have hn : ¬ i < N := by simpa only [Finset.mem_range] using hi
  simp [uniform, hn]

theorem FourierWeights.mix_finiteMoment (p q : FourierWeights) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : p.FiniteMoment) (hq : q.FiniteMoment) :
    (mix p q t ht0 ht1).FiniteMoment := by
  unfold FiniteMoment at *
  convert (hp.mul_left (1 - t)).add (hq.mul_left t) using 1
  funext i
  simp only [mix]
  ring

/-- For every `M` there are strictly positive weights, at most `a` with `a M < 1`, with a finite
second moment. -/
theorem faithful_cap_finite_weights (M : ℝ) :
    ∃ (p : FourierWeights) (a : ℝ), 0 < a ∧ (∀ i, 0 < p.w i) ∧
      (∀ i, p.w i ≤ a) ∧ a * M < 1 ∧ p.FiniteMoment := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * M))
  have hNr : 0 < (N : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN)
  have hNnat : 0 < N := by exact_mod_cast hNr
  have ht : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hNr
  have ht1 : (N : ℝ)⁻¹ ≤ 1 := by
    simpa only [one_div] using (div_le_one hNr).mpr
      (((le_max_left _ _).trans_lt hN).le)
  let p := FourierWeights.mix (FourierWeights.uniform N hNnat) heatWeights (N : ℝ)⁻¹ ht.le ht1
  refine ⟨p, 2 / N, by positivity,
    FourierWeights.mix_pos ht ht1 heatWeights_pos, ?_, ?_,
    FourierWeights.mix_finiteMoment _ _ ht.le ht1
      (FourierWeights.uniform_finiteMoment N hNnat) heatWeights_finiteMoment⟩
  · intro i
    have h := FourierWeights.mix_uniform_le hNnat heatWeights ht.le ht1 i
    calc
      p.w i ≤ (N : ℝ)⁻¹ + (N : ℝ)⁻¹ := h
      _ = 2 / N := by ring
  · rw [div_mul_eq_mul_div, div_lt_one hNr]
    exact (le_max_right _ _).trans_lt hN

theorem coeff_modulate (f : Cell → ℂ) (k n : Fin 3 → ℤ) :
    coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) n = coeff f (n - k) := by
  unfold coeff
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => by
    change UnitAddTorus.mFourier (-n) θ * (f θ * UnitAddTorus.mFourier k θ) =
      UnitAddTorus.mFourier (-(n - k)) θ * f θ
    rw [show -(n - k) = -n + k by abel, UnitAddTorus.mFourier_add]
    ring

/-- The weight `1 + |n|²` is submultiplicative up to a factor two. -/
theorem h1_weight_add_bound (n k : Fin 3 → ℤ) :
    (1 + ∑ a : Fin 3, ((n + k) a : ℝ) ^ 2) ≤
      2 * (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) *
        (1 + ∑ a : Fin 3, (k a : ℝ) ^ 2) := by
  have hsum : (∑ a : Fin 3, ((n + k) a : ℝ) ^ 2) ≤
      2 * (∑ a : Fin 3, (n a : ℝ) ^ 2) + 2 * (∑ a : Fin 3, (k a : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ a : Fin 3, (2 * (n a : ℝ) ^ 2 + 2 * (k a : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro a _
        simp only [Pi.add_apply, Int.cast_add]
        nlinarith [sq_nonneg ((n a : ℝ) - (k a : ℝ))]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hn : 0 ≤ ∑ a : Fin 3, (n a : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk : 0 ≤ ∑ a : Fin 3, (k a : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_nonneg hn hk]

/-- Multiplication by the Fourier mode `k` preserves `H¹` and increases the squared norm by at
most the factor `2 (1 + |k|²)`. -/
theorem modulation_h1_bound {f : Cell → ℂ} (hf : MemH1 f) (k : Fin 3 → ℤ) :
    Summable (fun n : Fin 3 → ℤ =>
      (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) *
        ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) n‖ ^ 2) ∧
    (∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) *
      ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) n‖ ^ 2) ≤
      (2 * (1 + ∑ a : Fin 3, (k a : ℝ) ^ 2)) *
        (∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2) := by
  let g (n : Fin 3 → ℤ) := (1 + ∑ a : Fin 3, ((n + k) a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2
  let C := 2 * (1 + ∑ a : Fin 3, (k a : ℝ) ^ 2)
  have hb (n : Fin 3 → ℤ) : g n ≤ C * ((1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_right (h1_weight_add_bound n k) (sq_nonneg ‖coeff f n‖)
    simpa only [g, C, mul_assoc, mul_left_comm] using h
  have hgs : Summable g := Summable.of_nonneg_of_le (fun n => by dsimp [g]; positivity)
    hb (hf.2.mul_left C)
  have hgt : (∑' n, g n) ≤ C *
      (∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2) := by
    simpa only [tsum_mul_left] using hgs.tsum_le_tsum hb (hf.2.mul_left C)
  let e : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) := Equiv.addRight k
  have heq : (fun n : Fin 3 → ℤ => (1 + ∑ a : Fin 3, ((e n) a : ℝ) ^ 2) *
      ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) (e n)‖ ^ 2) = g := by
    funext n
    simp only [e, Equiv.coe_addRight, coeff_modulate, add_sub_cancel_right, g]
  refine ⟨e.summable_iff.mp (by
    change Summable (fun n => (1 + ∑ a : Fin 3, ((e n) a : ℝ) ^ 2) *
      ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) (e n)‖ ^ 2)
    rw [heq]
    exact hgs), ?_⟩
  have hts := e.tsum_eq (fun n : Fin 3 → ℤ => (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) *
    ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) n‖ ^ 2)
  rw [heq] at hts
  rw [← hts]
  exact hgt

/-- The kinetic energy of `f` times the Fourier mode `k` is at most a constant times `1 + |k|²`,
uniformly in the quasimomentum. The constant is proportional to the squared `H¹` norm of `f`. -/
theorem modulated_kinetic_bound (L : Lattice) {f : Cell → ℂ} (hf : MemH1 f)
    {R : ℝ} (hR : ∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2 ≤ R) :
    ∀ κ ∈ BZ, ∀ k : Fin 3 → ℤ,
      Summable (fun n : Fin 3 → ℤ => L.kin κ n *
        ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) n‖ ^ 2) ∧
      (∑' n : Fin 3 → ℤ, L.kin κ n *
        ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) n‖ ^ 2) ≤
          (32 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) * R) *
            (1 + ∑ a : Fin 3, (k a : ℝ) ^ 2) := by
  let K := 16 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2)
  let H := ∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH : 0 ≤ H := tsum_nonneg fun n => by positivity
  intro κ hκ k
  have hm := modulation_h1_bound hf k
  have hb (n : Fin 3 → ℤ) : L.kin κ n *
      ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) n‖ ^ 2 ≤
      K * ((1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) *
        ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) n‖ ^ 2) := by
    simpa only [K, mul_assoc] using mul_le_mul_of_nonneg_right
      (kin_le_weight_of_mem_BZ L hκ n)
      (sq_nonneg ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) n‖)
  have hs := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (kin_nonneg L κ n) (sq_nonneg _)) hb (hm.1.mul_left K)
  refine ⟨hs, ?_⟩
  calc
    _ ≤ K * (∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) *
        ‖coeff (fun θ => f θ * UnitAddTorus.mFourier k θ) n‖ ^ 2) := by
      simpa only [tsum_mul_left] using hs.tsum_le_tsum hb (hm.1.mul_left K)
    _ ≤ K * ((2 * (1 + ∑ a : Fin 3, (k a : ℝ) ^ 2)) * H) :=
      mul_le_mul_of_nonneg_left hm.2 hK
    _ ≤ K * ((2 * (1 + ∑ a : Fin 3, (k a : ℝ) ^ 2)) * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by positivity)) hK
    _ = _ := by dsimp [K]; ring

/-- For weights with a finite second moment, the double series for the kinetic energy converges.
-/
theorem nuclear_kinetic_summable (L : Lattice) (p : FourierWeights) (hp : p.FiniteMoment)
    {f : Cell → ℂ} (hf : MemH1 f) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    Summable (fun x : ℕ × (Fin 3 → ℤ) => p.w x.1 * L.kin κ x.2 *
      ‖coeff (fun θ => f θ * UnitAddTorus.mFourier (freeEnum x.1) θ) x.2‖ ^ 2) := by
  let C := 32 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) *
    ∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2
  have hb := modulated_kinetic_bound L hf le_rfl
  have hrow (i : ℕ) : Summable (fun n : Fin 3 → ℤ => p.w i * L.kin κ n *
      ‖coeff (fun θ => f θ * UnitAddTorus.mFourier (freeEnum i) θ) n‖ ^ 2) := by
    simpa only [mul_assoc] using ((hb κ hκ (freeEnum i)).1.mul_left (p.w i))
  apply (summable_prod_of_nonneg (fun x =>
    mul_nonneg (mul_nonneg (p.nonneg x.1) (kin_nonneg L κ x.2)) (sq_nonneg _))).mpr
  refine ⟨hrow, ?_⟩
  refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun n =>
    mul_nonneg (mul_nonneg (p.nonneg i) (kin_nonneg L κ n)) (sq_nonneg _))
    (fun i => ?_) (hp.mul_left C)
  rw [show (fun n : Fin 3 → ℤ => p.w i * L.kin κ n *
      ‖coeff (fun θ => f θ * UnitAddTorus.mFourier (freeEnum i) θ) n‖ ^ 2) =
    (fun n => p.w i * (L.kin κ n *
      ‖coeff (fun θ => f θ * UnitAddTorus.mFourier (freeEnum i) θ) n‖ ^ 2)) by
      funext n; ring, tsum_mul_left]
  have h := mul_le_mul_of_nonneg_left (hb κ hκ (freeEnum i)).2 (p.nonneg i)
  simpa only [C, mul_assoc, mul_left_comm] using h

/-- The occupation of a Fourier mode in the state `√σ p(-i∇) √σ`. -/
theorem sandwich_modeOccupation (p : FourierWeights) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M) (γ : DensityMatrix)
    (he : γ.operator = sandwichOperator p σ hσ0 (densityFeature_memLp hσm hM))
    (m : Fin 3 → ℤ) :
    Summable (fun i => p.w i * ‖coeff (densityFeature σ i) m‖ ^ 2) ∧
      γ.modeOccupation m = ∑' i, p.w i * ‖coeff (densityFeature σ i) m‖ ^ 2 := by
  let hσ := densityFeature_memLp hσm hM
  let b : CellHilbert := (UnitAddTorus.mFourierBasis (d := Fin 3)) m
  have hb : ‖b‖ = 1 := (UnitAddTorus.mFourierBasis (d := Fin 3)).orthonormal.norm_eq_one m
  have hc (i : ℕ) : coeff (densityFeature σ i) m = inner ℂ b (featureVector σ hσ i) := by
    rw [coeff_eq_repr (hσ i), HilbertBasis.repr_apply_apply]
    rfl
  have hn (i : ℕ) : ‖coeff (densityFeature σ i) m‖ ≤ ‖featureVector σ hσ i‖ := by
    rw [hc]
    simpa only [hb, one_mul] using norm_inner_le_norm b (featureVector σ hσ i)
  have hs : Summable (fun i => p.w i * ‖featureVector σ hσ i‖ ^ 2) := by
    simpa only [featureVector_norm_sq hσ0 hσ] using
      p.hasSum_one.summable.mul_right (∫ θ, σ θ ∂μcell)
  refine ⟨Summable.of_nonneg_of_le (fun i => mul_nonneg (p.nonneg i) (sq_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn i) 2)
      (p.nonneg i)) hs, ?_⟩
  calc
    _ = (inner ℂ b (γ.operator b)).re := congrArg Complex.re (γ.traceFunctional_rankOne b b)
    _ = _ := by
      rw [he, sandwichOperator_quadratic p hσ0 hσm hM]
      apply tsum_congr
      intro i
      rw [hc, norm_inner_symm]

/-- The kinetic energy of the state `√σ p(-i∇) √σ`, possibly infinite, as a double series. -/
theorem sandwich_kineticENN (L : Lattice) (κ : Fin 3 → ℝ) (p : FourierWeights)
    {σ : Cell → ℝ} (hσ0 : ∀ θ, 0 ≤ σ θ) (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M) (γ : DensityMatrix)
    (he : γ.operator = sandwichOperator p σ hσ0 (densityFeature_memLp hσm hM)) :
    γ.kineticENN L κ = ∑' x : ℕ × (Fin 3 → ℤ),
      ENNReal.ofReal (p.w x.1 * L.kin κ x.2 * ‖coeff (densityFeature σ x.1) x.2‖ ^ 2) := by
  rw [γ.kineticENN_eq_modes]
  conv_rhs => rw [tsum_prod', tsum_comm]
  apply tsum_congr
  intro m
  have hm := sandwich_modeOccupation p hσ0 hσm hM γ he m
  rw [hm.2, ← tsum_mul_left]
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (kin_nonneg L κ m) (mul_nonneg (p.nonneg i) (sq_nonneg _)))
    (hm.1.mul_left (L.kin κ m))]
  apply tsum_congr
  intro i
  congr 1
  ring

/-- If the weights have a finite second moment and `√σ ∈ H¹`, the state `√σ p(-i∇) √σ` has finite
kinetic energy in every fibre. -/
theorem sandwich_finiteKinetic (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (p : FourierWeights) (hp : p.FiniteMoment) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M)
    (hroot : MemH1 (fun θ => (Real.sqrt (σ θ) : ℂ))) (γ : DensityMatrix)
    (he : γ.operator = sandwichOperator p σ hσ0 (densityFeature_memLp hσm hM)) :
    γ.FiniteKinetic L κ := by
  rw [DensityMatrix.FiniteKinetic, sandwich_kineticENN L κ p hσ0 hσm hM γ he]
  exact (nuclear_kinetic_summable L p hp hroot hκ).tsum_ofReal_lt_top

end ThermalCrystals.GridMinimizer
