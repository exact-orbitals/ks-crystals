import ThermalCrystals.Ground.OneHoleResidualSourceStatements
import ThermalCrystals.Ground.GenericAngularSpectatorMaskScale
import ThermalCrystals.Ground.AuxiliaryHoleRemoval

/-! # Physical support and size of the diagonal one-hole mask derivatives -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator GateKinetic Transport
open private profile profile_smooth profile_compact compact_jets alongFactor factor_on_axis
  factor_curve along_large from ThermalCrystals.Ground.GenericAngularSpectatorMaskScale
open private oneHoleFactorDeriv oneHoleFactorSecondDeriv oneHoleFactorDeriv_proj
  oneHoleFactorAlong
  from ThermalCrystals.Ground.OneHoleFrozenForm
open private greenProjection_openQuotient greenProjection_zero
  from ThermalCrystals.GreenLocalRepresentative

private theorem oneHoleFactorSecondDeriv_eq_axis (S : Lattice) (c θ : Cell) (δ : ℝ) (j : Fin 3) :
    oneHoleFactorSecondDeriv S c δ j θ =
      deriv (deriv (fun t : ℝ => holeFactor c δ
        (greenProjection S (t • EuclideanSpace.single j (1 : ℝ)) + θ))) 0 := by
  obtain ⟨x, rfl⟩ := (greenProjection_openQuotient S).surjective θ
  let e : Phys := EuclideanSpace.single j 1
  have h : (fun t : ℝ => oneHoleFactorDeriv S c δ j (greenProjection S (t • e) + greenProjection S x)) =
      deriv (fun t : ℝ => holeFactor c δ (greenProjection S (t • e) + greenProjection S x)) := by
    funext t
    rw [← oneHole_greenProjection_add, oneHoleFactorDeriv_proj]
    exact (oneHoleFactorAlong S c δ j x t).deriv.symm
  exact congrArg (fun f : ℝ → ℝ => deriv f 0) h

private theorem oneHoleFactorSecondDeriv_bound :
    ∃ B ≥ (0 : ℝ), ∀ (S : Lattice) (c θ : Cell) {δ : ℝ}, 0 < δ → ∀ j : Fin 3,
      |oneHoleFactorSecondDeriv S c δ j θ| ≤ B * (‖toCoordCLM S‖ / δ) ^ 2 := by
  obtain ⟨A, hA, hBound⟩ := compact_jets profile profile_smooth profile_compact
  refine ⟨2 * A * Real.pi ^ 2, by positivity, ?_⟩
  intro S c θ δ hδ j
  let e : Phys := EuclideanSpace.single j 1
  let v := toCoordCLM S e
  obtain ⟨u, hu⟩ := factor_on_axis S c θ δ e
  rw [oneHoleFactorSecondDeriv_eq_axis, show (fun t : ℝ => holeFactor c δ
    (greenProjection S (t • EuclideanSpace.single j (1 : ℝ)) + θ)) = alongFactor δ u v from funext hu]
  by_cases hSmall : δ ≤ 1
  · have hv : ‖v‖ ≤ ‖toCoordCLM S‖ := by simpa [v, e] using (toCoordCLM S).le_opNorm e
    calc
      _ ≤ 2 * A * (Real.pi * ‖v‖ / δ) ^ 2 := (factor_curve hδ hSmall hBound u v 0).2.2
      _ ≤ 2 * A * (Real.pi * ‖toCoordCLM S‖ / δ) ^ 2 := by gcongr
      _ = _ := by ring
  · have hz : alongFactor δ u v = fun _ => 0 := funext (along_large (le_of_not_ge hSmall) u v)
    rw [hz]
    simp only [deriv_const', deriv_const, abs_zero]
    positivity

private theorem oneHoleFactorSecondDeriv_zero_of_far (S : Lattice) (c θ : Cell)
    {δ : ℝ} (hδ : 0 < δ) (hFar : 4 * δ < dist c θ) (j : Fin 3) :
    oneHoleFactorSecondDeriv S c δ j θ = 0 := by
  let g : ℝ → Cell := fun t => greenProjection S (t • EuclideanSpace.single j (1 : ℝ)) + θ
  have hcont : Continuous g :=
    ((greenProjection_openQuotient S).continuous.comp (continuous_id.smul continuous_const)).add_const θ
  have hg0 : g 0 = θ := by simp [g, greenProjection_zero]
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), 4 * δ < dist c (g t) := by
    apply (isOpen_lt continuous_const (continuous_const.dist hcont)).mem_nhds
    simpa only [mem_ofPred_eq, hg0] using hFar
  have heq : holeFactor c δ ∘ g =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 :=
    hNear.mono fun t ht => holeFactor_eq_one hδ ht.le
  rw [oneHoleFactorSecondDeriv_eq_axis]
  simpa only [Function.comp_def, g, deriv_const', deriv_const] using heq.deriv.deriv_eq

/-- Each diagonal second derivative has physical size independent of cell size or spectator count,
and vanishes outside the transition window of its own slot. -/
theorem oneHole_residual_mask_second_bound :
    ∃ B ≥ (0 : ℝ), ∀ (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (n : ℕ) (c : Phys)
      {δ : ℝ}, 0 < δ → ∀ i j (q : SectorConfig n),
      let S := Λ.supercell l hl
      let D := oneHoleSmoothDerivatives S n (cellPoint S c) (δ / (l : ℝ))
      |D.dd i j q| ≤ B * (‖toCoordCLM Λ‖ / δ) ^ 2 ∧
        (4 * (δ / (l : ℝ)) < dist (cellPoint S c) (q i).1 → D.dd i j q = 0) := by
  obtain ⟨B, hB, h⟩ := oneHoleFactorSecondDeriv_bound
  refine ⟨B, hB, ?_⟩
  intro Λ l hl n c δ hδ i j q S D
  let c₀ := cellPoint S c
  let a := δ / (l : ℝ)
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have ha : 0 < a := div_pos hδ hl0
  let P := ∏ m ∈ Finset.univ.erase i, holeFactor c₀ a (q m).1
  have hP : |P| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun m _ =>
      by simpa only [abs_of_nonneg ((holeFactor_mem c₀ a (q m).1).1)] using (holeFactor_mem c₀ a (q m).1).2)
  have hscale : ‖toCoordCLM S‖ / a = ‖toCoordCLM Λ‖ / δ := by
    dsimp [S, a]
    rw [toCoordCLM_supercell_norm]
    field_simp [hl0.ne', hδ.ne']
  change |P * oneHoleFactorSecondDeriv S c₀ a j (q i).1| ≤ _ ∧
    (4 * a < dist c₀ (q i).1 → P * oneHoleFactorSecondDeriv S c₀ a j (q i).1 = 0)
  constructor
  · rw [abs_mul, ← hscale, ← one_mul (B * (‖toCoordCLM S‖ / a) ^ 2)]
    exact mul_le_mul hP (h S c₀ (q i).1 ha j) (abs_nonneg _) zero_le_one
  · intro hFar
    rw [oneHoleFactorSecondDeriv_zero_of_far S c₀ (q i).1 ha hFar j, mul_zero]

/-- The spectator Laplacian of the mask costs a count in one fixed physical window. -/
theorem oneHole_residual_mask_laplacian_count {Λ : Lattice} (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (n : ℕ) (q : SectorConfig n),
      let S := Λ.supercell l hl
      let D := oneHoleSmoothDerivatives S n (cellPoint S c) (δ / (l : ℝ))
      |∑ i, ∑ j, D.dd i j q| ≤ C * taggedCount (radialCoreBall S c r) q := by
  classical
  obtain ⟨B, hB, hBound⟩ := oneHole_residual_mask_second_bound
  let r := s3aBoxConst Λ * (2 * δ)
  let A := B * (‖toCoordCLM Λ‖ / δ) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨r, 3 * A, mul_pos (s3aBoxConst_pos Λ) (by positivity), by positivity, ?_⟩
  intro l hl n q S D
  let U := radialCoreBall S c r
  let b (i : Fin n) := U.indicator (fun _ => (1 : ℝ)) (q i).1
  have hind (i : Fin n) (j : Fin 3) : |D.dd i j q| ≤ A * b i := by
    obtain ⟨hdd, hzero⟩ := hBound Λ l hl n c hδ i j q
    by_cases hi : (q i).1 ∈ U
    · simpa only [b, indicator_of_mem hi, mul_one] using hdd
    · have hFar : 4 * (δ / (l : ℝ)) < dist (cellPoint S c) (q i).1 := by
        by_contra! hn
        have hl0 : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
        have hh : 4 * (δ / (l : ℝ)) < 4 * ((2 * δ) / (l : ℝ)) := by gcongr; linarith
        exact hi (mem_radialCoreBall_of_dist_lt_supercell Λ hl c (by positivity) le_rfl (hn.trans_lt hh))
      have hzero' : D.dd i j q = 0 := hzero hFar
      simp [b, hi, hzero']
  have hcount : taggedCount U q = ∑ i, b i := by
    simp [taggedCount, regionTagCount, b, Set.indicator, Finset.sum_boole]
  have htri : |∑ i, ∑ j, D.dd i j q| ≤ ∑ i, ∑ j, |D.dd i j q| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact Finset.abs_sum_le_sum_abs _ _
  calc
    _ ≤ ∑ i, ∑ j : Fin 3, A * b i := htri.trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hind i j)
    _ = 3 * A * taggedCount U q := by
      rw [hcount, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

/-- The diagonal part of the cutoff commutator is bounded by a translated count moment. -/
theorem oneHole_residual_laplacian_column_bound {Λ : Lattice} (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (n : ℕ),
      let S := Λ.supercell l hl
      let D := oneHoleSmoothDerivatives S n (cellPoint S c) (δ / (l : ℝ))
      let W := radialCoreBall S c r
      ∀ v : ColumnSpace S n,
        ‖∑ i, ∑ j, columnMult S (D.dd i j) v‖ ^ 2 ≤
          C ^ 2 * ∫ p, (1 + taggedCount W p.2.2) ^ 2 * ‖v p‖ ^ 2 ∂columnMeasure S n := by
  classical
  obtain ⟨r, C, hr, hC, hBound⟩ := oneHole_residual_mask_laplacian_count c hδ
  refine ⟨r, C, hr, hC, ?_⟩
  intro l hl n S D W v
  let g : Rep n := ∑ i, ∑ j, D.dd i j
  let V := ∑ i, ∑ j, columnMult S (D.dd i j) v
  have hV : ⇑V =ᵐ[columnMeasure S n] fun p => (g p.2.2 : ℂ) * v p := by
    have hSum : ∀ i : Fin n, ⇑(∑ j, columnMult S (D.dd i j) v) =ᵐ[columnMeasure S n]
        (fun p => ∑ j, (D.dd i j p.2.2 : ℂ) * v p) := by
      intro i
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      exact eventuallyEq_sum fun j _ => columnMult_ae (D.dd i j) v
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hh := eventuallyEq_sum (s := Finset.univ) (fun i _ => hSum i)
    refine hh.trans (ae_of_all _ fun p => ?_)
    simp only [Finset.sum_apply, g, ContinuousMap.sum_apply]
    push_cast
    simp only [Finset.sum_mul]
  have hPoint (p : ColumnIndex n) : |g p.2.2| ≤ C * taggedCount W p.2.2 := by
    simpa only [g, ContinuousMap.sum_apply] using hBound l hl n p.2.2
  have hDom : Integrable (fun p : ColumnIndex n =>
      (1 + taggedCount W p.2.2) ^ 2 * ‖v p‖ ^ 2) (columnMeasure S n) := by
    have hm : Measurable fun p : ColumnIndex n => (1 + taggedCount W p.2.2) ^ 2 :=
      (((measurable_taggedCount (measurableSet_radialCoreBall S c r)).comp
        (measurable_snd.comp measurable_snd)).const_add 1).pow_const 2
    refine ((Lp.memLp v).norm.integrable_sq).bdd_mul (c := (1 + (n : ℝ)) ^ 2)
      hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    obtain ⟨hp0, hp⟩ := taggedCount_le W p.2.2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hInt : Integrable (fun p : ColumnIndex n => ‖V p‖ ^ 2) (columnMeasure S n) :=
    (Lp.memLp V).norm.integrable_sq
  have hComp : ∀ᵐ p ∂columnMeasure S n,
      ‖V p‖ ^ 2 ≤ C ^ 2 * ((1 + taggedCount W p.2.2) ^ 2 * ‖v p‖ ^ 2) := by
    filter_upwards [hV] with p hp
    rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hAbs : |g p.2.2| ≤ C * (1 + taggedCount W p.2.2) :=
      (hPoint p).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hAbs 2)
      (sq_nonneg _)).trans_eq ?_
    ring
  have hEnergy := norm_sq_toLp (Lp.memLp V)
  rw [Lp.toLp_coeFn] at hEnergy
  change ‖V‖ ^ 2 ≤ _
  rw [hEnergy, ← integral_const_mul]
  exact integral_mono_ae hInt (hDom.const_mul _) hComp

end ThermalCrystals.Ground
