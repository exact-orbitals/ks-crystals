import ThermalCrystals.Ground.OneHoleJetIncrementSplitRep
import ThermalCrystals.Ground.OneHoleJetRowMask

/-! # The angular split of a multiplied column at one radius

For a continuous spectator multiplier `rep x` that depends on the displacement and a column
function `w`, the degree-`k` angular coefficient of `x ↦ rep x · w x` at radius `r` splits into
the coefficient of `rep · τ`, with `τ = w − ∑_{d<k} P_d w` the pointwise tail, plus, for each
lower degree `d < k`, the sphere coupling `∫ Y_k Y_d rep(r ω) dω` acting on the coefficient
`angCoeff_d w r`.

* `columnMultRepCLM`: `g ↦ columnMult S g v` as a real continuous linear map on `Rep n`.
* `integral_columnMult`: the column multiplier commutes with integrals of reps.
* `integral_rep_apply`: evaluation at a configuration commutes with integrals of reps.
* `angCoeff_columnMult_split`: the split.
* `norm_columnMult_dominated`: a coupling dominated by a weight on the mask's support gives
  the weighted column bound.
-/

noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic

/-- The continuous spectator multipliers form a Banach space. -/
instance rep_completeSpace (n : ℕ) : CompleteSpace (Rep n) :=
  (ContinuousMap.isometryEquivBoundedOfCompact (SectorConfig n) ℝ).completeSpace_iff.mpr
    inferInstance

section Generic

variable {S : Lattice} {n : ℕ}

theorem columnMult_add_rep (g h : Rep n) (v : ColumnSpace S n) :
    columnMult S (g + h) v = columnMult S g v + columnMult S h v := by
  apply Lp.ext
  filter_upwards [columnMult_ae (g + h) v, columnMult_ae g v, columnMult_ae h v,
    Lp.coeFn_add (columnMult S g v) (columnMult S h v)] with p h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, ContinuousMap.add_apply, Complex.ofReal_add, add_mul]

theorem columnMult_smul_rep (a : ℝ) (g : Rep n) (v : ColumnSpace S n) :
    columnMult S (a • g) v = a • columnMult S g v := by
  apply Lp.ext
  filter_upwards [columnMult_ae (a • g) v, columnMult_ae g v,
    Lp.coeFn_smul a (columnMult S g v)] with p h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, ContinuousMap.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.real_smul, mul_assoc]

theorem norm_columnMult_le_rep (g : Rep n) (v : ColumnSpace S n) :
    ‖columnMult S g v‖ ≤ ‖g‖ * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [columnMult_ae g v] with p hp
  rw [hp, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm p.2.2) (norm_nonneg _)

variable (S) in
/-- The column multiplier as a real continuous linear map in the rep. -/
def columnMultRepCLM (v : ColumnSpace S n) : Rep n →L[ℝ] ColumnSpace S n :=
  LinearMap.mkContinuous
    { toFun := fun g => columnMult S g v
      map_add' := fun g h => columnMult_add_rep g h v
      map_smul' := fun a g => columnMult_smul_rep a g v }
    ‖v‖ fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [mul_comm]
      exact norm_columnMult_le_rep g v

theorem columnMultRepCLM_apply (v : ColumnSpace S n) (g : Rep n) :
    columnMultRepCLM S v g = columnMult S g v := rfl

/-- The column multiplier commutes with Bochner integrals of reps. -/
theorem integral_columnMult {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → Rep n}
    (hG : Integrable G μ) (v : ColumnSpace S n) :
    ∫ a, columnMult S (G a) v ∂μ = columnMult S (∫ a, G a ∂μ) v := by
  have h := (columnMultRepCLM S v).integral_comp_comm hG
  simpa only [columnMultRepCLM_apply] using h

/-- Evaluation at a spectator configuration commutes with Bochner integrals of reps. -/
theorem integral_rep_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → Rep n}
    (hG : Integrable G μ) (q : SectorConfig n) :
    (∫ a, G a ∂μ) q = ∫ a, G a q ∂μ := by
  have h := (ContinuousMap.evalCLM ℝ q : Rep n →L[ℝ] ℝ).integral_comp_comm hG
  simpa only [ContinuousMap.evalCLM_apply] using h.symm

theorem columnMult_sub_col (g : Rep n) (v w : ColumnSpace S n) :
    columnMult S g (v - w) = columnMult S g v - columnMult S g w := by
  rw [← gateCLM_apply, map_sub, gateCLM_apply, gateCLM_apply]

/-- **Domination by a weight on the mask's support.** If the coupling `β` is at most `K` times
the weight `W` wherever the mask symbol `s` is nonzero, then the coupled masked column is at
most `K` times the weighted masked column. -/
theorem norm_columnMult_dominated {β s W : Rep n} {K : ℝ}
    (hβ : ∀ q, s q ≠ 0 → |β q| ≤ K * |W q|) (v : ColumnSpace S n) :
    ‖columnMult S β (columnMult S s v)‖ ≤ K * ‖columnMult S W (columnMult S s v)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [columnMult_ae β (columnMult S s v), columnMult_ae W (columnMult S s v),
    columnMult_ae s v] with p h1 h2 h3
  rw [h1, h2, h3]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases h0 : s p.2.2 = 0
  · simp [h0]
  · calc |β p.2.2| * (|s p.2.2| * ‖v p‖) ≤ (K * |W p.2.2|) * (|s p.2.2| * ‖v p‖) :=
          mul_le_mul_of_nonneg_right (hβ _ h0) (by positivity)
      _ = K * (|W p.2.2| * (|s p.2.2| * ‖v p‖)) := by ring

end Generic

section Split

variable {S : Lattice} {n : ℕ}

/-- A continuous rep-valued function on the unit sphere, scaled by `Y_k Y_d`, is integrable. -/
theorem integrable_Yk_mul_Yk_smul_rep (k d : SphIdx) {G : sphere (0 : Phys) 1 → Rep n}
    (hG : Continuous G) :
    Integrable (fun ω : sphere (0 : Phys) 1 => (Yk k ω * Yk d ω) • G ω) sphMeasure := by
  have hc : Continuous (fun ω : sphere (0 : Phys) 1 => (Yk k ω * Yk d ω) • G ω) :=
    ((((continuous_Yk k).comp continuous_subtype_val).mul
      ((continuous_Yk d).comp continuous_subtype_val))).smul hG
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The rep-weighted column is integrable on a sphere when the rep is continuous there and the
column slice is integrable. -/
theorem integrable_columnMult_sphere {G : sphere (0 : Phys) 1 → Rep n}
    (hG : Continuous G) {f : sphere (0 : Phys) 1 → ColumnSpace S n}
    (hf : Integrable f sphMeasure) :
    Integrable (fun ω => columnMult S (G ω) (f ω)) sphMeasure := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ ω, ‖G ω‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ.image hG).isBounded.exists_norm_le
    exact ⟨C, fun ω => hC _ ⟨ω, mem_univ _, rfl⟩⟩
  let L : Rep n →L[ℝ] ColumnSpace S n →L[ℝ] ColumnSpace S n :=
    LinearMap.mkContinuous₂
      { toFun := fun g =>
          ((gateCLM S n g).restrictScalars ℝ : ColumnSpace S n →L[ℝ] ColumnSpace S n)
        map_add' := fun g h => by
          ext v : 1
          show gateCLM S n (g + h) v = gateCLM S n g v + gateCLM S n h v
          rw [gateCLM_apply, gateCLM_apply, gateCLM_apply]
          exact columnMult_add_rep g h v
        map_smul' := fun a g => by
          ext v : 1
          show gateCLM S n (a • g) v = a • gateCLM S n g v
          rw [gateCLM_apply, gateCLM_apply]
          exact columnMult_smul_rep a g v }
      1 fun g v => by
        show ‖gateCLM S n g v‖ ≤ 1 * ‖g‖ * ‖v‖
        rw [gateCLM_apply, one_mul]
        exact norm_columnMult_le_rep g v
  have hL : ∀ g v, L g v = columnMult S g v := fun g v => by
    simp [L, gateCLM_apply]
  have hm : AEStronglyMeasurable (fun ω => columnMult S (G ω) (f ω)) sphMeasure := by
    have := L.aestronglyMeasurable_comp₂ hG.aestronglyMeasurable hf.aestronglyMeasurable
    simpa only [hL] using this
  refine Integrable.mono' (hf.norm.const_mul C) hm (ae_of_all _ fun ω => ?_)
  exact (norm_columnMult_le_rep _ _).trans
    (mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _))

/-- **The angular split at one radius.** -/
theorem angCoeff_columnMult_split (k : ℕ) (a : Fin (2 * k + 1)) (rep : Phys → Rep n)
    (w : Phys → ColumnSpace S n) {r : ℝ} (hr : 0 < r)
    (hrep : Continuous (fun ω : sphere (0 : Phys) 1 => rep (r • (ω : Phys))))
    (hw : Integrable (fun ω : sphere (0 : Phys) 1 => w (r • (ω : Phys))) sphMeasure) :
    angCoeff ⟨k, a⟩ (fun x => columnMult S (rep x) (w x)) r =
      angCoeff ⟨k, a⟩ (fun x => columnMult S (rep x)
          (w x - ∑ d ∈ Finset.range k, partialWave d w x)) r +
        ∑ d ∈ Finset.range k, ∑ i : Fin (2 * d + 1),
          columnMult S (∫ ω : sphere (0 : Phys) 1,
              (Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω) • rep (r • (ω : Phys)) ∂sphMeasure)
            (angCoeff ⟨d, i⟩ w r) := by
  let G : sphere (0 : Phys) 1 → Rep n := fun ω => rep (r • (ω : Phys))
  let c : ℕ → (i : SphIdx) → ColumnSpace S n := fun _ e => angCoeff e w r
  -- the pointwise decomposition on the sphere
  have hpw : ∀ ω : sphere (0 : Phys) 1, ∀ d,
      partialWave d w (r • (ω : Phys)) = ∑ i : Fin (2 * d + 1), Yk ⟨d, i⟩ ω • angCoeff ⟨d, i⟩ w r :=
    fun ω d => partialWave_smul_sphere d w hr ω
  have hpt : ∀ ω : sphere (0 : Phys) 1,
      Yk ⟨k, a⟩ ω • columnMult S (G ω) (w (r • (ω : Phys))) =
        Yk ⟨k, a⟩ ω • columnMult S (G ω) (w (r • (ω : Phys)) -
            ∑ d ∈ Finset.range k, partialWave d w (r • (ω : Phys))) +
          ∑ d ∈ Finset.range k, ∑ i : Fin (2 * d + 1),
            columnMult S ((Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω) • G ω) (angCoeff ⟨d, i⟩ w r) := by
    intro ω
    rw [columnMult_sub_col, smul_sub]
    have hsum : Yk ⟨k, a⟩ ω • columnMult S (G ω)
        (∑ d ∈ Finset.range k, partialWave d w (r • (ω : Phys))) =
        ∑ d ∈ Finset.range k, ∑ i : Fin (2 * d + 1),
          columnMult S ((Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω) • G ω) (angCoeff ⟨d, i⟩ w r) := by
      rw [← gateCLM_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hpw ω d, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.map_smul_of_tower, gateCLM_apply, columnMult_smul_rep, smul_smul]
    rw [hsum, sub_add_cancel]
  -- integrability of every piece
  have hGc : Continuous G := hrep
  have hI : Integrable (fun ω : sphere (0 : Phys) 1 =>
      Yk ⟨k, a⟩ ω • columnMult S (G ω) (w (r • (ω : Phys)))) sphMeasure :=
    integrable_Yk_smul _ (integrable_columnMult_sphere hGc hw)
  have hIc : ∀ d i, Integrable (fun ω : sphere (0 : Phys) 1 =>
      columnMult S ((Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω) • G ω) (angCoeff ⟨d, i⟩ w r)) sphMeasure :=
    fun d i => integrable_columnMult_sphere
      (((((continuous_Yk _).comp continuous_subtype_val).mul
        ((continuous_Yk _).comp continuous_subtype_val))).smul hGc) (integrable_const _)
  have hIs : Integrable (fun ω : sphere (0 : Phys) 1 => ∑ d ∈ Finset.range k,
      ∑ i : Fin (2 * d + 1),
        columnMult S ((Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω) • G ω) (angCoeff ⟨d, i⟩ w r)) sphMeasure :=
    integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun i _ => hIc d i
  have hIt : Integrable (fun ω : sphere (0 : Phys) 1 =>
      Yk ⟨k, a⟩ ω • columnMult S (G ω) (w (r • (ω : Phys)) -
        ∑ d ∈ Finset.range k, partialWave d w (r • (ω : Phys)))) sphMeasure := by
    refine (hI.sub hIs).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    rw [hpt ω, add_sub_cancel_right]
  -- integrate
  have e1 : angCoeff ⟨k, a⟩ (fun x => columnMult S (rep x) (w x)) r =
      ∫ ω : sphere (0 : Phys) 1, Yk ⟨k, a⟩ ω • columnMult S (G ω) (w (r • (ω : Phys)))
        ∂sphMeasure := rfl
  have e2 : angCoeff ⟨k, a⟩ (fun x => columnMult S (rep x)
      (w x - ∑ d ∈ Finset.range k, partialWave d w x)) r =
      ∫ ω : sphere (0 : Phys) 1, Yk ⟨k, a⟩ ω • columnMult S (G ω) (w (r • (ω : Phys)) -
        ∑ d ∈ Finset.range k, partialWave d w (r • (ω : Phys))) ∂sphMeasure := rfl
  rw [e1, e2]
  refine (integral_congr_ae (ae_of_all _ hpt)).trans ?_
  rw [integral_add hIt hIs,
    integral_finsetSum _ fun d _ => integrable_finsetSum _ fun i _ => hIc d i]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_finsetSum _ fun i _ => hIc d i]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_columnMult (integrable_Yk_mul_Yk_smul_rep _ _ hGc) _

end Split

end ThermalCrystals.Ground
