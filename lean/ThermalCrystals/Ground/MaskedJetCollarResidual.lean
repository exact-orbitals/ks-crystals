import ThermalCrystals.Ground.MaskedJetLocalKineticAndPair
import ThermalCrystals.Ground.FieldWeightedJetMaskAndEval
import ThermalCrystals.GibbsTrialCoulomb
import ThermalCrystals.GibbsNonvacuity.TagEstimate
import ThermalCrystals.DirectCountChartProfile

/-!
# Collar kinetic estimates and the local hole equation without `H²`

Inside `ThermalCrystals.Ground.FieldWeightedJets`:

1. **Column slice assembly & `H¹` weak commutator (`columnCommutator`):**
   - `columnOfSlices`, `columnHardyGrad`, and `columnCommutator` on `SpectatorFormDomain`,
     matching `GateKinetic.correction` slice-by-slice (`WardPilot.first = hardySectorGradient`
     definitionally).
2. **`H¹` distributional commutator, 3D Hardy `MemLp` on `H¹`, and `LocalHoleWeakEquation`:**
   - Fourier-truncation limits `mult_memH1`, `correction_pair_of_memH1`, and
     `sectorKin_mult_mode_commutator_of_memH1`;
   - 3D frozen-pole local Hardy `jetHoleCoulomb_mul_memLp_of_memH1` proving
     `MemLp ((jetHoleCoulomb - E₀) * v) 2 μ_n` for every `v` in `sectorMemH1`;
   - `LocalHoleWeakEquation`, its constructors from `sectorKin` and from a.e. `H²` equations
     outside the hole (`localHoleWeakEquation_of_sectorKin`, `localHoleWeakEquation_of_ae_on_hole`),
     and elliptic lifting `slice_graph_of_localHoleWeakEquation` via `GateKinetic.graph_of_coeff`.
3. **Collar mask data:** `CollarMaskData`.
4. **Collar kinetic bound:** `collar_patch_weighted_kinetic_le`, with the splits
   `collar_res_pair_le` and `collar_comm_split_le`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open PhysicalBoundary GateKinetic Transport LocalBudget RadialCountGate BlobBudget

open PhysicalSpectator TaggedHessian ShellExcision SharedWard

/-! ## 1. Column slice assembly, `H¹` column gradients, and `columnCommutator` -/

private theorem lintegral_columnMeasure_eq_tsum {S : Lattice} {n : ℕ}
    {f : ColumnIndex n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂columnMeasure S n =
      ∑' k : ℕ, ∑ σ : Fin 2, ∫⁻ q, f (k, σ, q) ∂fermionConfigMeasure S n := by
  rw [columnMeasure, lintegral_prod _ hf.aemeasurable, lintegral_count]
  refine tsum_congr fun k => ?_
  have hk : Measurable fun z : Fin 2 × SectorConfig n => f (k, z) :=
    hf.comp measurable_prodMk_left
  rw [lintegral_prod _ hk.aemeasurable, lintegral_count, tsum_fintype]

private theorem lintegral_eNorm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℂ 2 μ) :
    (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖g‖ ^ 2) := by
  have heq : (fun x => ‖g x‖ₑ ^ 2) = fun x => ENNReal.ofReal (‖g x‖ ^ 2) := by
    funext x
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg (g x))]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g))
    (ae_of_all _ fun _ => sq_nonneg _)]
  have hnorm : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
    have h := norm_sq_toLp (Lp.memLp g)
    rwa [Lp.toLp_coeFn] at h
  rw [hnorm]

private theorem memLp_columnOfSlices {S : Lattice} {n : ℕ}
    (f : ℕ → Fin 2 → SpaceSpinL2 S n)
    (hf : Summable fun k : ℕ => ∑ σ : Fin 2, ‖f k σ‖ ^ 2) :
    MemLp (fun p : ColumnIndex n => f p.1 p.2.1 p.2.2) 2 (columnMeasure S n) := by
  have hm_k (k : ℕ) : Measurable fun z : Fin 2 × SectorConfig n => f k z.1 z.2 :=
    measurable_from_prod_countable_right fun σ => (Lp.stronglyMeasurable (f k σ)).measurable
  have hm : Measurable fun p : ColumnIndex n => f p.1 p.2.1 p.2.2 :=
    measurable_from_prod_countable_right hm_k
  refine (memLp_two_iff_lintegral hm.stronglyMeasurable.aestronglyMeasurable).2 ?_
  rw [lintegral_columnMeasure_eq_tsum (hm.eNorm.pow_const 2)]
  simp_rw [lintegral_eNorm_sq_Lp]
  have hrew (k : ℕ) :
      (∑ σ : Fin 2, ENNReal.ofReal (‖f k σ‖ ^ 2)) =
        ENNReal.ofReal (∑ σ : Fin 2, ‖f k σ‖ ^ 2) :=
    (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
  simp_rw [hrew]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hf]
  exact ENNReal.ofReal_lt_top

/-- Assemble a `ColumnSpace S n` vector from a square-summable family of sector slices
`f : ℕ → Fin 2 → SpaceSpinL2 S n`. -/
def columnOfSlices (S : Lattice) {n : ℕ}
    (f : ℕ → Fin 2 → SpaceSpinL2 S n)
    (hf : Summable fun k : ℕ => ∑ σ : Fin 2, ‖f k σ‖ ^ 2) : ColumnSpace S n :=
  (memLp_columnOfSlices f hf).toLp _

private theorem summable_hardySectorGradient_columnSlice (S : Lattice) {n : ℕ}
    (i : Fin n) (d : Fin 3) (u : ColumnSpace S n)
    (hH1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 S (columnSlice u k σ))
    (hK : Summable fun k : ℕ =>
      ∑ σ : Fin 2, (sectorKin S (columnSlice u k σ) (columnSlice u k σ)).re) :
    Summable fun k : ℕ =>
      ∑ σ : Fin 2, ‖hardySectorGradient S (columnSlice u k σ) i d‖ ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun k => ?_) (hK.mul_left 2)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← hardySectorGradient_total S (columnSlice u k σ) (hH1 k σ)]
  exact (Finset.single_le_sum
    (f := fun d' : Fin 3 => ‖hardySectorGradient S (columnSlice u k σ) i d'‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ d)).trans
    (Finset.single_le_sum
      (f := fun i' : Fin n => ∑ d' : Fin 3,
        ‖hardySectorGradient S (columnSlice u k σ) i' d'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Spectator weak `H¹` directional derivative `∂_{i, d} u` assembled as an `L²` column in
`ColumnSpace S n` from `SpectatorFormDomain` kinetic summability (no `H²` assumed on `u`). -/
def columnHardyGrad (S : Lattice) {n : ℕ} (i : Fin n) (d : Fin 3)
    (u : ColumnSpace S n)
    (hH1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 S (columnSlice u k σ))
    (hK : Summable fun k : ℕ =>
      ∑ σ : Fin 2, (sectorKin S (columnSlice u k σ) (columnSlice u k σ)).re) :
    ColumnSpace S n :=
  columnOfSlices S (fun k σ => hardySectorGradient S (columnSlice u k σ) i d)
    (summable_hardySectorGradient_columnSlice S i d u hH1 hK)

/-- First-order weak commutator `[K_spec, g] u = -½ ∑_{i, d} ((∂²_{i, d} g) u + 2 (∂_{i, d} g) ∂_{i, d} u)`
in `ColumnSpace S n`, defined purely on `H¹` (`SpectatorFormDomain`) without assuming `H²` on `u`. -/
def columnCommutator (S : Lattice) {n : ℕ} {g : Rep n} (G : Derivatives S g)
    (u : ColumnSpace S n)
    (hH1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 S (columnSlice u k σ))
    (hK : Summable fun k : ℕ =>
      ∑ σ : Fin 2, (sectorKin S (columnSlice u k σ) (columnSlice u k σ)).re) :
    ColumnSpace S n :=
  (-(1 / 2 : ℂ)) • ∑ i : Fin n, ∑ d : Fin 3,
    (columnMult S (G.dd i d) u +
      (2 : ℂ) • columnMult S (G.d i d) (columnHardyGrad S i d u hH1 hK))

/-! ## 2. `H¹` commutator, 3D Hardy `MemLp` on `H¹`, and `LocalHoleWeakEquation` -/

theorem mult_mul {N : ℕ} (S : Lattice) (g₁ g₂ : Rep N) (w : SpaceSpinL2 S N) :
    mult S g₁ (mult S g₂ w) = mult S (g₁ * g₂) w := by
  apply Lp.ext
  filter_upwards [mult_ae S g₁ (mult S g₂ w), mult_ae S g₂ w, mult_ae S (g₁ * g₂) w]
    with q h1 h2 h12
  rw [h1, h2, h12, ContinuousMap.mul_apply, Complex.ofReal_mul, mul_assoc]

/-- Smooth-multiplier image `mult S ψ (sectorMode S s m)` lies in `sectorMemH2`. -/
theorem mult_sectorMode_memH2 {N : ℕ} (S : Lattice) {ψ : Rep N} (Dψ : Derivatives S ψ)
    (s : SectorSpin N) (m : SectorFreq N) :
    sectorMemH2 S (mult S ψ (sectorMode S s m)) :=
  (GateKinetic.graph_mult S Dψ (sectorMode S s m) (sectorMode_memH2 S s m)).choose

/-- Every finite Fourier cutoff `sectorTruncate S M w` lies in `sectorMemH2`. -/
theorem sectorTruncate_memH2 {N : ℕ} (S : Lattice) (M : ℕ) (w : SpaceSpinL2 S N) :
    sectorMemH2 S (sectorTruncate S M w) := by
  intro t
  refine summable_of_ne_finset_zero (s := sectorCutoff N M) fun m hm => ?_
  simp [sectorCoeff_truncate, hm]

/-- On `sectorMemH1 S w`, the directional Fourier gradients of `sectorTruncate S M w` converge in
`SpaceSpinL2 S N` to `hardySectorGradient S w i d` as `M → ∞`. -/
theorem hardySectorGradient_truncate_tendsto {N : ℕ} (S : Lattice) {w : SpaceSpinL2 S N}
    (hw1 : sectorMemH1 S w) (i : Fin N) (d : Fin 3) :
    Tendsto (fun M => hardySectorGradient S (sectorTruncate S M w) i d) atTop
      (𝓝 (hardySectorGradient S w i d)) := by
  have htrunc_eq (M : ℕ) :
      hardySectorGradient S (sectorTruncate S M w) i d =
        ∑ s : SectorSpin N, ∑ m ∈ sectorCutoff N M,
          (sectorGradFactor S i d m * sectorCoeff S w s m) • sectorMode S s m := by
    rw [hardySectorGradient_eq]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [tsum_eq_sum (s := sectorCutoff N M) fun m hm => by
      simp [sectorCoeff_truncate, hm]]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [sectorCoeff_truncate, hm]
  simp_rw [htrunc_eq, hardySectorGradient_eq]
  exact tendsto_finsetSum Finset.univ fun s _ =>
    (hardySectorGradient_summable S w hw1 i d s).hasSum.comp (sectorCutoff_tendsto N)

private theorem correction_truncate_tendsto {N : ℕ} (S : Lattice) {ψ : Rep N}
    (Dψ : Derivatives S ψ) {w : SpaceSpinL2 S N} (hw1 : sectorMemH1 S w) :
    Tendsto (fun M => GateKinetic.correction S Dψ (sectorTruncate S M w)) atTop
      (𝓝 (GateKinetic.correction S Dψ w)) := by
  unfold GateKinetic.correction
  refine Tendsto.const_smul ?_ (-(1 / 2 : ℂ))
  refine tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun d _ => ?_
  have h1 : Tendsto (fun M => mult S (Dψ.dd i d) (sectorTruncate S M w)) atTop
      (𝓝 (mult S (Dψ.dd i d) w)) :=
    ((mult S (Dψ.dd i d)).continuous.tendsto w).comp (sectorTruncate_tendsto_L2 S w)
  have h2 : Tendsto
      (fun M => (2 : ℂ) • mult S (Dψ.d i d) (WardPilot.first S (sectorTruncate S M w) i d)) atTop
      (𝓝 ((2 : ℂ) • mult S (Dψ.d i d) (WardPilot.first S w i d))) := by
    simp_rw [wardFirst_eq_hardySectorGradient]
    exact (((mult S (Dψ.d i d)).continuous.tendsto (hardySectorGradient S w i d)).comp
      (hardySectorGradient_truncate_tendsto S hw1 i d)).const_smul (2 : ℂ)
  exact h1.add h2

private theorem mult_grad_coeff_of_memH1 {N : ℕ} (S : Lattice) {ψ : Rep N}
    (Dψ : Derivatives S ψ) {w : SpaceSpinL2 S N} (hw1 : sectorMemH1 S w)
    (i : Fin N) (d : Fin 3) (s : SectorSpin N) (m : SectorFreq N) :
    sectorCoeff S (mult S (Dψ.d i d) w + mult S ψ (hardySectorGradient S w i d)) s m =
      sectorGradFactor S i d m * sectorCoeff S (mult S ψ w) s m := by
  let test := innerSL ℂ (sectorMode S s m)
  have hstep (M : ℕ) :
      test (mult S (Dψ.d i d) (sectorTruncate S M w) +
          mult S ψ (hardySectorGradient S (sectorTruncate S M w) i d)) =
        sectorGradFactor S i d m * test (mult S ψ (sectorTruncate S M w)) := by
    let u_M := sectorTruncate S M w
    have hu_M : sectorMemH2 S u_M := sectorTruncate_memH2 S M w
    have hprod := (GateKinetic.directional_product S Dψ u_M hu_M i d).1
    rw [wardFirst_eq_hardySectorGradient, wardFirst_eq_hardySectorGradient] at hprod
    have hv_M1 : sectorMemH1 S (mult S ψ u_M) :=
      (GateKinetic.graph_mult S Dψ u_M hu_M).choose.memH1
    change sectorCoeff S (mult S (Dψ.d i d) u_M + mult S ψ (hardySectorGradient S u_M i d)) s m =
      sectorGradFactor S i d m * sectorCoeff S (mult S ψ u_M) s m
    rw [← hprod, sectorCoeff_hardySectorGradient S (mult S ψ u_M) hv_M1 i d s m]
  have hlim_lhs : Tendsto
      (fun M => test (mult S (Dψ.d i d) (sectorTruncate S M w) +
        mult S ψ (hardySectorGradient S (sectorTruncate S M w) i d)))
      atTop (𝓝 (test (mult S (Dψ.d i d) w + mult S ψ (hardySectorGradient S w i d)))) := by
    refine (test.continuous.tendsto _).comp ?_
    exact (((mult S (Dψ.d i d)).continuous.tendsto w).comp (sectorTruncate_tendsto_L2 S w)).add
      (((mult S ψ).continuous.tendsto _).comp (hardySectorGradient_truncate_tendsto S hw1 i d))
  have hlim_rhs : Tendsto
      (fun M => sectorGradFactor S i d m * test (mult S ψ (sectorTruncate S M w)))
      atTop (𝓝 (sectorGradFactor S i d m * test (mult S ψ w))) :=
    ((test.continuous.tendsto _).comp
      (((mult S ψ).continuous.tendsto w).comp (sectorTruncate_tendsto_L2 S w))).const_mul _
  exact tendsto_nhds_unique (hlim_lhs.congr hstep) hlim_rhs

/-- A `C²` real configuration gate `ψ` (`Dψ : Derivatives S ψ`) preserves the physical `H¹` domain
`sectorMemH1`. -/
theorem mult_memH1 {N : ℕ} (S : Lattice) {ψ : Rep N} (Dψ : Derivatives S ψ)
    (w : SpaceSpinL2 S N) (hw1 : sectorMemH1 S w) :
    sectorMemH1 S (mult S ψ w) := by
  intro s
  have hv0 : Summable fun m : SectorFreq N => ‖sectorCoeff S (mult S ψ w) s m‖ ^ 2 :=
    (sectorMode_orthonormal S s).inner_products_summable (mult S ψ w)
  have hgid (i : Fin N) (d : Fin 3) :
      Summable fun m : SectorFreq N =>
        ‖sectorGradFactor S i d m‖ ^ 2 * ‖sectorCoeff S (mult S ψ w) s m‖ ^ 2 := by
    have hs := (sectorMode_orthonormal S s).inner_products_summable
      (mult S (Dψ.d i d) w + mult S ψ (hardySectorGradient S w i d))
    refine hs.congr fun m => ?_
    change ‖sectorCoeff S (mult S (Dψ.d i d) w + mult S ψ (hardySectorGradient S w i d)) s m‖ ^ 2 =
      _
    rw [mult_grad_coeff_of_memH1 S Dψ hw1 i d s m, norm_mul, mul_pow]
  have hsum_all : Summable fun m : SectorFreq N =>
      ‖sectorCoeff S (mult S ψ w) s m‖ ^ 2 +
        ∑ i : Fin N, ∑ d : Fin 3,
          ‖sectorGradFactor S i d m‖ ^ 2 * ‖sectorCoeff S (mult S ψ w) s m‖ ^ 2 :=
    hv0.add (summable_sum fun i _ => summable_sum fun d _ => hgid i d)
  refine hsum_all.congr fun m => ?_
  have hpull :
      (∑ i : Fin N, ∑ d : Fin 3,
          ‖sectorGradFactor S i d m‖ ^ 2 * ‖sectorCoeff S (mult S ψ w) s m‖ ^ 2) =
        2 * sectorSymbol S m * ‖sectorCoeff S (mult S ψ w) s m‖ ^ 2 := by
    simp_rw [← Finset.sum_mul, sectorGradFactor_normSq_sum S m]
  rw [hpull]
  ring

/-- `H¹` commutator pairing identity `Re ⟪ψ w, correction S Dψ w⟫ = ½ ∑_{i, d} ‖(∂_{i, d} ψ) w‖²`
(extending `GateKinetic.correction_pair` from `sectorMemH2` to `sectorMemH1`). -/
theorem correction_pair_of_memH1 {N : ℕ} (S : Lattice) {ψ : Rep N}
    (Dψ : Derivatives S ψ) (w : SpaceSpinL2 S N) (hw1 : sectorMemH1 S w) :
    (inner ℂ (mult S ψ w) (GateKinetic.correction S Dψ w)).re =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ d : Fin 3, ‖mult S (Dψ.d i d) w‖ ^ 2 := by
  have hstep (M : ℕ) :
      (inner ℂ (mult S ψ (sectorTruncate S M w))
          (GateKinetic.correction S Dψ (sectorTruncate S M w))).re =
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ d : Fin 3,
          ‖mult S (Dψ.d i d) (sectorTruncate S M w)‖ ^ 2 :=
    GateKinetic.correction_pair S Dψ (sectorTruncate S M w) (sectorTruncate_memH2 S M w)
  have hlim_lhs : Tendsto
      (fun M => (inner ℂ (mult S ψ (sectorTruncate S M w))
        (GateKinetic.correction S Dψ (sectorTruncate S M w))).re)
      atTop (𝓝 (inner ℂ (mult S ψ w) (GateKinetic.correction S Dψ w)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (Filter.Tendsto.inner
        (((mult S ψ).continuous.tendsto w).comp (sectorTruncate_tendsto_L2 S w))
        (correction_truncate_tendsto S Dψ hw1))
  have hlim_rhs : Tendsto
      (fun M => (1 / 2 : ℝ) * ∑ i : Fin N, ∑ d : Fin 3,
        ‖mult S (Dψ.d i d) (sectorTruncate S M w)‖ ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ d : Fin 3, ‖mult S (Dψ.d i d) w‖ ^ 2)) :=
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun d _ =>
      ((((mult S (Dψ.d i d)).continuous.tendsto w).comp
        (sectorTruncate_tendsto_L2 S w)).norm).pow 2).const_mul (1 / 2 : ℝ)
  exact tendsto_nhds_unique (hlim_lhs.congr hstep) hlim_rhs

private theorem sectorKin_conj_symm {N : ℕ} (S : Lattice) (f g : SpaceSpinL2 S N) :
    conj (sectorKin S f g) = sectorKin S g f := by
  unfold sectorKin
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.conj_tsum]
  refine tsum_congr fun m => ?_
  rw [map_mul, Complex.conj_ofReal, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    mul_comm (sectorCoeff S f s m) (conj (sectorCoeff S g s m))]

/-- `H¹` distributional kinetic commutator against any gated plane-wave test
`Φ = mult S ψ (sectorMode S s m)`:
`(sectorSymbol S m) * (ψ w)^_{s, m} = ⟪sectorKinOp S Φ _, w⟫ + (correction S Dψ w)^_{s, m}`. -/
theorem sectorKin_mult_mode_commutator_of_memH1 {N : ℕ} (S : Lattice) {ψ : Rep N}
    (Dψ : Derivatives S ψ) (w : SpaceSpinL2 S N) (hw1 : sectorMemH1 S w)
    (s : SectorSpin N) (m : SectorFreq N) :
    let Φ := mult S ψ (sectorMode S s m)
    (sectorSymbol S m : ℂ) * sectorCoeff S (mult S ψ w) s m =
      inner ℂ (sectorKinOp S Φ (mult_sectorMode_memH2 S Dψ s m)) w +
        sectorCoeff S (GateKinetic.correction S Dψ w) s m := by
  intro Φ
  let φ := sectorMode S s m
  have hΦ2 : sectorMemH2 S Φ := mult_sectorMode_memH2 S Dψ s m
  have hstep (M : ℕ) :
      (sectorSymbol S m : ℂ) * sectorCoeff S (mult S ψ (sectorTruncate S M w)) s m =
        inner ℂ (sectorKinOp S Φ hΦ2) (sectorTruncate S M w) +
          sectorCoeff S (GateKinetic.correction S Dψ (sectorTruncate S M w)) s m := by
    let u_M := sectorTruncate S M w
    have hu_M : sectorMemH2 S u_M := sectorTruncate_memH2 S M w
    obtain ⟨hv_M, hK_M⟩ := GateKinetic.graph_mult S Dψ u_M hu_M
    have hcoeff := (sectorCoeff_kinOp S (mult S ψ u_M) hv_M s m).symm
    rw [hcoeff, hK_M]
    change inner ℂ φ (mult S ψ (sectorKinOp S u_M hu_M) + GateKinetic.correction S Dψ u_M) = _
    rw [inner_add_right]
    congr 1
    rw [← GateKinetic.mult_symm S ψ φ (sectorKinOp S u_M hu_M)]
    change inner ℂ Φ (sectorKinOp S u_M hu_M) = inner ℂ (sectorKinOp S Φ hΦ2) u_M
    rw [← sectorKin_eq_inner_kinOp S Φ u_M hΦ2.memH1 hu_M,
      ← sectorKin_conj_symm S u_M Φ,
      sectorKin_eq_inner_kinOp S u_M Φ hu_M.memH1 hΦ2,
      inner_conj_symm]
  have hlim_lhs : Tendsto
      (fun M => (sectorSymbol S m : ℂ) * sectorCoeff S (mult S ψ (sectorTruncate S M w)) s m)
      atTop (𝓝 ((sectorSymbol S m : ℂ) * sectorCoeff S (mult S ψ w) s m)) :=
    (((innerSL ℂ φ).continuous.tendsto _).comp
      (((mult S ψ).continuous.tendsto w).comp (sectorTruncate_tendsto_L2 S w))).const_mul _
  have hlim_rhs : Tendsto
      (fun M => inner ℂ (sectorKinOp S Φ hΦ2) (sectorTruncate S M w) +
        sectorCoeff S (GateKinetic.correction S Dψ (sectorTruncate S M w)) s m)
      atTop (𝓝 (inner ℂ (sectorKinOp S Φ hΦ2) w +
        sectorCoeff S (GateKinetic.correction S Dψ w) s m)) :=
    (((innerSL ℂ (sectorKinOp S Φ hΦ2)).continuous.tendsto w).comp
      (sectorTruncate_tendsto_L2 S w)).add
      (((innerSL ℂ φ).continuous.tendsto _).comp (correction_truncate_tendsto S Dψ hw1))
  exact tendsto_nhds_unique (hlim_lhs.congr hstep) hlim_rhs

private theorem cell_univ_subset_radialCoreBall (S : Lattice) :
    (Set.univ : Set Cell) ⊆
      radialCoreBall S 0 (∑ d : Fin 3, ‖fromCoord S (Pi.single d (1 : ℝ))‖) := by
  intro θ _
  let x := chartPoint S 0 θ
  refine ⟨x, ?_, cellPoint_chartPoint S 0 θ⟩
  rw [mem_closedBall, dist_eq_norm, sub_zero]
  have hmem := (mem_chartRegion_iff S 0 x).mp (chartPoint_mem_chartRegion S 0 θ)
  rw [sub_zero] at hmem
  have hdecomp : x = ∑ d : Fin 3, (toCoord S x d) • fromCoord S (Pi.single d (1 : ℝ)) := by
    have hcoord : toCoord S x = ∑ d : Fin 3, (toCoord S x d) • Pi.single d (1 : ℝ) := by
      funext d'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← fromCoord_toCoord S x, hcoord]
    unfold fromCoord
    have hlin : S.A.mulVec (∑ d : Fin 3, (toCoord S x d) • Pi.single d (1 : ℝ)) =
        ∑ d : Fin 3, (toCoord S x d) • S.A.mulVec (Pi.single d (1 : ℝ)) := by
      have h1 := map_sum (Matrix.mulVecLin S.A)
        (fun d : Fin 3 => (toCoord S x d) • Pi.single d (1 : ℝ)) Finset.univ
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_smul] using h1
    rw [hlin]
    ext d'
    simp [Finset.sum_apply]
  rw [hdecomp]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hd_abs : |toCoord S x d| ≤ 1 := by
    have hd := hmem d
    rw [mem_Ioc] at hd
    rw [abs_le]
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  exact (mul_le_mul_of_nonneg_right hd_abs (norm_nonneg _)).trans_eq (one_mul _)

private theorem single_green_tag_mul_memLp_of_memH1 {Λ : Lattice} {η : NeutralSmear}
    {δ r_η a : ℝ} (hη : GreenSmear r_η η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2 * r_η ≤ δ) (ha : 0 < a) (hra : 4 * r_η ≤ a)
    {l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    {n : ℕ} (hfit : ChartFits (Λ.supercell l hl) (8 * a))
    (k : Fin n) (τ : SectorConfig n → Cell) (hτm : Measurable τ)
    (hτ : ∀ (x : SectorConfig n) r, τ (Function.update x k r) = τ x)
    (v : SpaceSpinL2 (Λ.supercell l hl) n) (hv1 : sectorMemH1 (Λ.supercell l hl) v) :
    MemLp (fun q : SectorConfig n => (G ((q k).1 - τ q) : ℂ) * v q) 2
      (fermionConfigMeasure (Λ.supercell l hl) n) := by
  let S := Λ.supercell l hl
  let μ_n := fermionConfigMeasure S n
  obtain ⟨_, _, hshort_data⟩ := short_kernel_uniform_data Λ η hη hδ hsep hrδ
    (show 4 * r_η < 4 * r_η + 1 by linarith) newtonEnclosedMassLaw euclidean_newton_poisson
    (green_off_pole_of_weyl harmonicWeylLaw euclidean_newton_poisson)
  obtain ⟨_, hw_nn, _, hG_split⟩ := hshort_data l hl G hG
  let K := symmetricSmearPair S G η
  let w_short := positiveShort S η
  let m_const := shortKernelMass η.profile / S.vol
  have hK_cont : Continuous K := symmetricSmearPair_continuous S hG η
  have hw_meas : Measurable w_short := positiveShort_measurable S η hη
  have hae_pull : ∀ᵐ q ∂μ_n,
      G ((q k).1 - τ q) = K ((q k).1 - τ q) + w_short ((q k).1 - τ q) - m_const := by
    let D : Set Cell := {θ : Cell | G θ ≠ K θ + w_short θ - m_const}
    have hD0 : μcell D = 0 := ae_iff.mp hG_split
    let B := toMeasurable μcell D
    have hBm : MeasurableSet B := measurableSet_toMeasurable μcell D
    have hB0 : μcell B = 0 := by rw [measure_toMeasurable, hD0]
    have htag0 := GibbsNonvacuity.tag_lintegral S k τ hτm (fun x θ => hτ x (θ, (x k).2))
      (fun _ => (1 : ℝ≥0∞)) measurable_const (fun _ _ => rfl)
      (B.indicator fun _ => (1 : ℝ≥0∞)) (measurable_const.indicator hBm)
    have hint_B : (∫⁻ θ, B.indicator (fun _ => (1 : ℝ≥0∞)) θ ∂μcell) = 0 := by
      rw [lintegral_indicator_const hBm, one_mul, hB0]
    simp only [mul_one, hint_B, zero_mul] at htag0
    have hpre_meas : MeasurableSet {q : SectorConfig n | (q k).1 - τ q ∈ B} :=
      hBm.preimage ((measurable_fst.comp (measurable_pi_apply k)).sub hτm)
    have hpre0 : μ_n {q : SectorConfig n | (q k).1 - τ q ∈ B} = 0 := by
      have hl : (∫⁻ q, ({q' : SectorConfig n | (q' k).1 - τ q' ∈ B}.indicator
          (fun _ => (1 : ℝ≥0∞)) q) ∂μ_n) = 0 := by
        refine (lintegral_congr fun q => ?_).trans htag0
        by_cases hq : (q k).1 - τ q ∈ B <;> simp [hq]
      rwa [lintegral_indicator_const hpre_meas, one_mul] at hl
    rw [ae_iff]
    refine measure_mono_null (fun q hq => ?_) hpre0
    exact subset_toMeasurable μcell D hq
  let Kc : C(Cell, ℝ) := ⟨fun θ => K θ - m_const, hK_cont.sub continuous_const⟩
  have hK_memLp : MemLp (fun q : SectorConfig n => ((K ((q k).1 - τ q) - m_const : ℝ) : ℂ) * v q)
      2 μ_n := by
    have hmK : Measurable fun q : SectorConfig n => ((K ((q k).1 - τ q) - m_const : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp
        (Kc.continuous.measurable.comp ((measurable_fst.comp (measurable_pi_apply k)).sub hτm))
    refine (Lp.memLp v).of_le_mul (c := ‖Kc‖)
      (hmK.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
      (ae_of_all _ fun q => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (Kc.norm_coe_le_norm ((q k).1 - τ q)) (norm_nonneg _)
  have hw_memLp : MemLp (fun q : SectorConfig n => (w_short ((q k).1 - τ q) : ℂ) * v q) 2 μ_n := by
    have hmw : Measurable fun q : SectorConfig n => (w_short ((q k).1 - τ q) : ℂ) :=
      Complex.measurable_ofReal.comp
        (hw_meas.comp ((measurable_fst.comp (measurable_pi_apply k)).sub hτm))
    refine (memLp_two_iff_lintegral
      (hmw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))).2 ?_
    let R_cell : ℝ := ∑ d : Fin 3, ‖fromCoord S (Pi.single d (1 : ℝ))‖
    have ha8 : 0 < a / 8 := by positivity
    have h2a8 : 2 * (a / 8) = a / 4 := by ring
    let GridCell := Fin 3 → Fin (2 * ⌈R_cell / (a / 8)⌉₊ + 1)
    have hcov : (Set.univ : Set Cell) ⊆ ⋃ g : GridCell,
        radialCoreBall S (0 + budgetGrid (a / 8) ⌈R_cell / (a / 8)⌉₊ g) (a / 4) := by
      refine (cell_univ_subset_radialCoreBall S).trans ?_
      simpa only [h2a8] using radialCoreBall_subset_grid S 0 R_cell ha8
    have hW : WindowFit S a :=
      windowFit_of_le_four_mul hfit (by linarith : a ≤ 4 * a)
    have hρa : 2 * r_η ≤ a := by linarith
    obtain ⟨L_cut, hL_cut, hcut_deriv⟩ := ballCount_fderiv_bound (div_pos ha four_pos)
    let term_g (g : GridCell) (q : SectorConfig n) : ℝ≥0∞ :=
      ENNReal.ofReal
        ((radialCoreBall S (0 + budgetGrid (a / 8) ⌈R_cell / (a / 8)⌉₊ g) (a / 4)).indicator
          (fun _ => (1 : ℝ)) (q k).1 *
          w_short ((q k).1 - τ q) ^ 2) *
        ENNReal.ofReal (‖v q‖ ^ 2)
    have hterm_meas (g : GridCell) : Measurable (term_g g) := by
      have hm_ind : Measurable fun q : SectorConfig n =>
          (radialCoreBall S (0 + budgetGrid (a / 8) ⌈R_cell / (a / 8)⌉₊ g) (a / 4)).indicator
            (fun _ => (1 : ℝ)) (q k).1 :=
        (measurable_const.indicator (measurableSet_radialCoreBall S _ _)).comp
          (measurable_fst.comp (measurable_pi_apply k))
      have hm_ws : Measurable fun q : SectorConfig n => w_short ((q k).1 - τ q) ^ 2 :=
        (hw_meas.comp ((measurable_fst.comp (measurable_pi_apply k)).sub hτm)).pow_const 2
      exact ((hm_ind.mul hm_ws).ennreal_ofReal).mul
        (((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal)
    have hle_sum :
        (∫⁻ q, ‖(w_short ((q k).1 - τ q) : ℂ) * v q‖ₑ ^ 2 ∂μ_n) ≤
          ∑ g : GridCell, ∫⁻ q, term_g g q ∂μ_n := by
      rw [← lintegral_finsetSum _ fun g _ => hterm_meas g]
      refine lintegral_mono fun q => ?_
      obtain ⟨g₀, hg₀⟩ := mem_iUnion.mp (hcov (mem_univ (q k).1))
      have heq_norm : ‖(w_short ((q k).1 - τ q) : ℂ) * v q‖ₑ ^ 2 =
          ENNReal.ofReal (w_short ((q k).1 - τ q) ^ 2) * ENNReal.ofReal (‖v q‖ ^ 2) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, mul_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [heq_norm]
      have hg₀_eq : ENNReal.ofReal (w_short ((q k).1 - τ q) ^ 2) * ENNReal.ofReal (‖v q‖ ^ 2) =
          term_g g₀ q := by
        dsimp only [term_g]
        rw [indicator_of_mem hg₀ (fun _ => (1 : ℝ)), one_mul]
      rw [hg₀_eq]
      exact Finset.single_le_sum (f := fun g : GridCell => term_g g q)
        (fun _ _ => zero_le) (Finset.mem_univ g₀)
    refine lt_of_le_of_lt hle_sum (ENNReal.sum_lt_top.2 fun g _ => ?_)
    let y_g := (0 : Phys) + budgetGrid (a / 8) ⌈R_cell / (a / 8)⌉₊ g
    let b_g := windowChartBase S y_g
    let P_g : Cell → Phys := hardyChartPosition S b_g
    let χ_g : Phys → ℝ := ballCount y_g (a / 4)
    let U_g : Set Cell := radialCoreBall S y_g (a / 4)
    have hdom_g (q : SectorConfig n) :
        U_g.indicator (fun _ => (1 : ℝ)) (q k).1 * w_short ((q k).1 - τ q) ^ 2 ≤
          χ_g (P_g (q k).1) ^ 2 * ‖P_g (τ q) - P_g (q k).1‖⁻¹ ^ 2 := by
      by_cases hk_in : (q k).1 ∈ U_g
      · rw [indicator_of_mem hk_in (fun _ => (1 : ℝ)), one_mul]
        have hneg_eq : (q k).1 - τ q = -(τ q - (q k).1) := by abel
        have hsym_w : w_short ((q k).1 - τ q) = w_short (τ q - (q k).1) := by
          rw [hneg_eq]
          exact positiveShort_neg S η (τ q - (q k).1)
        rw [hsym_w]
        by_cases hne : w_short (τ q - (q k).1) = 0
        · rw [hne, zero_pow two_ne_zero]
          exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
        · obtain ⟨v_k, hv_k, hqk_eq⟩ := hk_in
          have hvk_2a : v_k ∈ closedBall y_g (2 * a) :=
            closedBall_subset_closedBall (by linarith) hv_k
          have hP_qk : P_g (q k).1 = v_k := by
            rw [← hqk_eq]
            exact hW.pos y_g hvk_2a
          have hχ_one : χ_g (P_g (q k).1) = 1 := by
            rw [hP_qk]
            exact ballCount_plateau y_g (div_pos ha four_pos) hv_k
          have hk_a2 : (q k).1 ∈ countWindow S y_g (a / 2) :=
            ⟨v_k, closedBall_subset_closedBall (by linarith) hv_k, hqk_eq⟩
          have hk_a : (q k).1 ∈ countWindow S y_g a := ⟨v_k, hvk_2a, hqk_eq⟩
          have hτ_a : τ q ∈ countWindow S y_g a :=
            (positiveShort_window S η hη newtonEnclosedMassLaw hρa hk_a2).1 hne
          have hshort_le : w_short (τ q - (q k).1) ≤ ‖P_g (τ q) - P_g (q k).1‖⁻¹ :=
            hW.positiveShort_le η hη newtonEnclosedMassLaw hρa ha y_g hτ_a hk_a
          rw [hχ_one, one_pow, one_mul]
          exact pow_le_pow_left₀ (hw_nn _) hshort_le 2
      · rw [indicator_of_notMem hk_in (fun _ => (1 : ℝ)), zero_mul]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hAm : Measurable fun q : SectorConfig n => P_g (τ q) :=
      (measurePreserving_hardyChartPosition S b_g).measurable.comp hτm
    have hA_upd : ∀ (x : SectorConfig n) r,
        P_g (τ (Function.update x k r)) = P_g (τ x) :=
      fun x r => congrArg P_g (hτ x r)
    have hfpw := frozen_pole_weighted S b_g k χ_g
      (ballCount_smooth y_g (a / 4)) (cutoff_compact y_g ha) (hW.cutoff_inside ha y_g)
      v hv1 (fun _ => (1 : ℝ≥0∞)) measurable_const (fun _ _ => rfl)
      (fun q => P_g (τ q)) hAm hA_upd
    have hlhs_le :
        (∫⁻ q, term_g g q ∂μ_n) ≤
          ∫⁻ q, (1 : ℝ≥0∞) * ENNReal.ofReal
            (χ_g (P_g (q k).1) ^ 2 * ‖P_g (τ q) - P_g (q k).1‖⁻¹ ^ 2) *
            ENNReal.ofReal (‖v q‖ ^ 2) ∂μ_n := by
      refine lintegral_mono fun q => ?_
      dsimp only [term_g]
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hdom_g q)) zero_le
    have hrhs_le :
        (∫⁻ q, (1 : ℝ≥0∞) * (ENNReal.ofReal (2 * ‖fderiv ℝ χ_g (P_g (q k).1)‖ ^ 2) *
            ENNReal.ofReal (‖v q‖ ^ 2) + ENNReal.ofReal (2 * χ_g (P_g (q k).1) ^ 2) *
            ENNReal.ofReal (∑ d : Fin 3, ‖hardySectorGradient S v k d q‖ ^ 2)) ∂μ_n) ≤
          ENNReal.ofReal (2 * L_cut ^ 2) * (∫⁻ q, ENNReal.ofReal (‖v q‖ ^ 2) ∂μ_n) +
            ENNReal.ofReal 2 *
              ∑ d : Fin 3, ∫⁻ q, ENNReal.ofReal (‖hardySectorGradient S v k d q‖ ^ 2) ∂μ_n := by
      have hm_v : Measurable fun q : SectorConfig n => ENNReal.ofReal (‖v q‖ ^ 2) :=
        ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal
      have hm_d (d : Fin 3) :
          Measurable fun q : SectorConfig n =>
            ENNReal.ofReal (‖hardySectorGradient S v k d q‖ ^ 2) :=
        ((Lp.stronglyMeasurable (hardySectorGradient S v k d)).measurable.norm.pow_const
          2).ennreal_ofReal
      rw [← lintegral_finsetSum _ fun d _ => hm_d d,
        ← lintegral_const_mul _ hm_v,
        ← lintegral_const_mul _ (Finset.measurable_sum _ fun d _ => hm_d d),
        ← lintegral_add_left ((hm_v).const_mul _)]
      refine lintegral_mono fun q => ?_
      rw [one_mul]
      have hd_le : ‖fderiv ℝ χ_g (P_g (q k).1)‖ ^ 2 ≤ L_cut ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hcut_deriv y_g (P_g (q k).1)) 2
      have hrg := ballCount_range y_g (a / 4) (P_g (q k).1)
      have hc_le : χ_g (P_g (q k).1) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hrg.1 hrg.2 2
        simpa using this
      have h1 : ENNReal.ofReal (2 * ‖fderiv ℝ χ_g (P_g (q k).1)‖ ^ 2) *
          ENNReal.ofReal (‖v q‖ ^ 2) ≤
          ENNReal.ofReal (2 * L_cut ^ 2) * ENNReal.ofReal (‖v q‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
      have h2 : ENNReal.ofReal (2 * χ_g (P_g (q k).1) ^ 2) *
          ENNReal.ofReal (∑ d : Fin 3, ‖hardySectorGradient S v k d q‖ ^ 2) ≤
          ENNReal.ofReal 2 *
            ∑ d : Fin 3, ENNReal.ofReal (‖hardySectorGradient S v k d q‖ ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
      exact add_le_add h1 h2
    have hfin_v : (∫⁻ q, ENNReal.ofReal (‖v q‖ ^ 2) ∂μ_n) < (⊤ : ℝ≥0∞) := by
      have heq : (fun q => ENNReal.ofReal (‖v q‖ ^ 2)) = fun q => ‖v q‖ₑ ^ 2 := by
        funext q
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq, lintegral_eNorm_sq_Lp]
      exact ENNReal.ofReal_lt_top
    have hfin_d (d : Fin 3) :
        (∫⁻ q, ENNReal.ofReal (‖hardySectorGradient S v k d q‖ ^ 2) ∂μ_n) < (⊤ : ℝ≥0∞) := by
      have heq : (fun q => ENNReal.ofReal (‖hardySectorGradient S v k d q‖ ^ 2)) =
          fun q => ‖hardySectorGradient S v k d q‖ₑ ^ 2 := by
        funext q
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq, lintegral_eNorm_sq_Lp]
      exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt
      (hlhs_le.trans (hfpw.trans (mul_le_mul_of_nonneg_left hrhs_le zero_le))) ?_
    refine ENNReal.mul_lt_top (by norm_num) ?_
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_v,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun d _ => hfin_d d)⟩
  refine (hK_memLp.add hw_memLp).ae_eq ?_
  filter_upwards [hae_pull] with q hq
  dsimp only [Pi.add_apply]
  rw [hq]
  push_cast
  ring

/-- **3D local-Hardy potential `MemLp` on `H¹`:** for every `v` in `sectorMemH1 S v` (no `H²`
required!), `((jetHoleCoulomb - E₀) : ℂ) * v` belongs to `L²(fermionConfigMeasure S n)`. -/
theorem jetHoleCoulomb_mul_memLp_of_memH1 {Λ : Lattice} {M : NeutralMotif Λ}
    {η : NeutralSmear} {δ r_η a : ℝ} (hη : GreenSmear r_η η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2 * r_η ≤ δ) (ha : 0 < a) (hra : 4 * r_η ≤ a)
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (hfit : ChartFits (Λ.supercell l hl) (8 * a)) (z₀ : Cell)
    (v : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hv1 : sectorMemH1 (Λ.supercell l hl) v) :
    MemLp
      (fun q : SectorConfig (spectators M l) =>
        ((jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy : ℝ) : ℂ) * v q)
      2 (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  let n := spectators M l
  let μ_n := fermionConfigMeasure S n
  let G := E.cell.green
  have hG : IsPeriodicGreen S G := E.cell.green_eq
  have hpair : MemLp (fun q : SectorConfig n =>
      ∑ k : Fin n, ∑ m ∈ Finset.Iio k, (G ((q k).1 - (q m).1) : ℂ) * v q) 2 μ_n :=
    memLp_finsetSum Finset.univ fun k _ =>
      memLp_finsetSum (Finset.Iio k) fun m hm =>
        single_green_tag_mul_memLp_of_memH1 hη hδ hsep hrδ ha hra hl hG hfit k
          (fun q => (q m).1) (measurable_fst.comp (measurable_pi_apply m))
          (fun x r => by simp [Function.update_of_ne (Finset.mem_Iio.mp hm).ne])
          v hv1
  have hnuc : MemLp (fun q : SectorConfig n =>
      ∑ k : Fin n, ∑ j : Fin 3 → Fin l, ∑ s_site : M.Site,
        (M.charge s_site : ℂ) * ((G ((q k).1 - nucleusCell M l hl j s_site) : ℂ) * v q))
      2 μ_n :=
    memLp_finsetSum Finset.univ fun k _ =>
      memLp_finsetSum Finset.univ fun j _ =>
        memLp_finsetSum Finset.univ fun s_site _ =>
          (single_green_tag_mul_memLp_of_memH1 hη hδ hsep hrδ ha hra hl hG hfit k
            (fun _ => nucleusCell M l hl j s_site) measurable_const (fun _ _ => rfl)
            v hv1).const_mul (M.charge s_site : ℂ)
  have htag : MemLp (fun q : SectorConfig n =>
      ∑ k : Fin n, (G ((q k).1 - z₀) : ℂ) * v q) 2 μ_n :=
    memLp_finsetSum Finset.univ fun k _ =>
      single_green_tag_mul_memLp_of_memH1 hη hδ hsep hrδ ha hra hl hG hfit k
        (fun _ => z₀) measurable_const (fun _ _ => rfl) v hv1
  have hE₀ : MemLp (fun q : SectorConfig n => (E.groundEnergy : ℂ) * v q) 2 μ_n :=
    (Lp.memLp v).const_mul (E.groundEnergy : ℂ)
  refine (((hpair.sub hnuc).add htag).sub hE₀).ae_eq (ae_of_all _ fun q => ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  unfold jetHoleCoulomb spectatorCoulomb
  push_cast
  simp only [sub_mul, add_mul, Finset.sum_mul, mul_assoc]
  rfl

/-- **Local weak hole-spectator equation outside `radialCoreBall S c r_eq`:**
for every buffered radius `r_buf > r_eq` and smooth spectator multiplier `(ψ, Dψ)` vanishing
wherever `taggedCount (radialCoreBall S c r_buf) q ≠ 0`, `u` satisfies
`((K_spec + jetHoleCoulomb(c) - E₀) u, Φ) = (F_rhs, Φ)` against every gated plane wave
`Φ = mult S ψ (sectorMode S s m)`.

Because `Φ` is `H²` and `L^∞`-bounded while `jetHoleCoulomb ∈ L²(μ_n)`, both sides are continuous
`ℂ`-linear functionals of `u, F_rhs ∈ ColumnSpace S n` (no `H²` or even `H¹` required on `u` to
state or differentiate the equation!). -/
def LocalHoleWeakEquation {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (r_eq : ℝ)
    (u F_rhs : ColumnSpace (Λ.supercell l hl) (spectators M l)) : Prop :=
  let S := Λ.supercell l hl
  let n := spectators M l
  ∀ (r_buf : ℝ), r_eq < r_buf →
    ∀ (ψ : Rep n) (Dψ : Derivatives S ψ),
      (∀ q : SectorConfig n, taggedCount (radialCoreBall S c r_buf) q ≠ 0 → ψ q = 0) →
      ∀ (k_lvl : ℕ) (σ : Fin 2) (s : SectorSpin n) (m : SectorFreq n),
        let Φ := mult S ψ (sectorMode S s m)
        inner ℂ (sectorKinOp S Φ (mult_sectorMode_memH2 S Dψ s m))
            (columnSlice u k_lvl σ) +
          (∫ q, conj (Φ q) *
            (((jetHoleCoulomb M l hl E.cell.green (cellPoint S c) q -
                E.groundEnergy : ℝ) : ℂ) *
              columnSlice u k_lvl σ q)
            ∂fermionConfigMeasure S n) =
          inner ℂ Φ (columnSlice F_rhs k_lvl σ)

/-- Constructor for `LocalHoleWeakEquation` from the `H¹` sesquilinear `sectorKin` form identity on
tests `Φ ∈ sectorMemH1` vanishing on `taggedCount (radialCoreBall S c r_buf) ≠ 0`. -/
theorem localHoleWeakEquation_of_sectorKin {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys} {r_eq : ℝ}
    {u F_rhs : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hH1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 (Λ.supercell l hl) (columnSlice u k σ))
    (hform : ∀ (r_buf : ℝ), r_eq < r_buf →
      ∀ (k_lvl : ℕ) (σ : Fin 2)
        (Φ : SpaceSpinL2 (Λ.supercell l hl) (spectators M l)),
        sectorMemH1 (Λ.supercell l hl) Φ →
        (∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
          taggedCount (radialCoreBall (Λ.supercell l hl) c r_buf) q ≠ 0 → Φ q = 0) →
        sectorKin (Λ.supercell l hl) Φ (columnSlice u k_lvl σ) +
          (∫ q, conj (Φ q) *
            (((jetHoleCoulomb M l hl E.cell.green (cellPoint (Λ.supercell l hl) c) q -
                E.groundEnergy : ℝ) : ℂ) *
              columnSlice u k_lvl σ q)
            ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) =
          inner ℂ Φ (columnSlice F_rhs k_lvl σ)) :
    LocalHoleWeakEquation E c r_eq u F_rhs := by
  intro r_buf hr_buf ψ Dψ hψ k_lvl σ s m
  let S := Λ.supercell l hl
  let Φ := mult S ψ (sectorMode S s m)
  have hΦ2 : sectorMemH2 S Φ := mult_sectorMode_memH2 S Dψ s m
  have hΦ_supp : ∀ᵐ q ∂fermionConfigMeasure S (spectators M l),
      taggedCount (radialCoreBall S c r_buf) q ≠ 0 → Φ q = 0 := by
    filter_upwards [mult_ae S ψ (sectorMode S s m)] with q hq hcnt
    change (mult S ψ (sectorMode S s m)) q = 0
    rw [hq, hψ q hcnt, Complex.ofReal_zero, zero_mul]
  have hkin_eq : inner ℂ (sectorKinOp S Φ hΦ2) (columnSlice u k_lvl σ) =
      sectorKin S Φ (columnSlice u k_lvl σ) := by
    rw [← inner_conj_symm, ← sectorKin_eq_inner_kinOp S (columnSlice u k_lvl σ) Φ
      (hH1 k_lvl σ) hΦ2, sectorKin_conj_symm]
  dsimp only
  change inner ℂ (sectorKinOp S Φ hΦ2) (columnSlice u k_lvl σ) + _ = _
  rw [hkin_eq]
  exact hform r_buf hr_buf k_lvl σ Φ hΦ2.memH1 hΦ_supp

/-- Constructor for `LocalHoleWeakEquation` from an a.e. `H²` slice equation holding outside
`radialCoreBall S c r_buf` for every `r_buf > r_eq`. -/
theorem localHoleWeakEquation_of_ae_on_hole {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys} {r_eq : ℝ}
    {u F_rhs : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hH2 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH2 (Λ.supercell l hl) (columnSlice u k σ))
    (hae : ∀ (r_buf : ℝ), r_eq < r_buf →
      ∀ (k_lvl : ℕ) (σ : Fin 2),
        ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
          taggedCount (radialCoreBall (Λ.supercell l hl) c r_buf) q = 0 →
          columnSlice F_rhs k_lvl σ q =
            sectorKinOp (Λ.supercell l hl) (columnSlice u k_lvl σ) (hH2 k_lvl σ) q +
              ((jetHoleCoulomb M l hl E.cell.green (cellPoint (Λ.supercell l hl) c) q -
                  E.groundEnergy : ℝ) : ℂ) *
                columnSlice u k_lvl σ q) :
    LocalHoleWeakEquation E c r_eq u F_rhs := by
  refine localHoleWeakEquation_of_sectorKin (fun k σ => (hH2 k σ).memH1) ?_
  intro r_buf hr_buf k_lvl σ Φ hΦ1 hΦ_supp
  let S := Λ.supercell l hl
  let n := spectators M l
  let μ_n := fermionConfigMeasure S n
  let w := columnSlice u k_lvl σ
  let Kw := sectorKinOp S w (hH2 k_lvl σ)
  let V_hole (q : SectorConfig n) : ℝ :=
    jetHoleCoulomb M l hl E.cell.green (cellPoint S c) q - E.groundEnergy
  rw [sectorKin_eq_inner_kinOp S Φ w hΦ1 (hH2 k_lvl σ)]
  have hdiff_ae : ∀ᵐ q ∂μ_n,
      conj (Φ q) * ((V_hole q : ℂ) * w q) =
        inner ℂ (Φ q) (columnSlice F_rhs k_lvl σ q) - inner ℂ (Φ q) (Kw q) := by
    filter_upwards [hΦ_supp, hae r_buf hr_buf k_lvl σ] with q hsupp hF
    by_cases hcnt : taggedCount (radialCoreBall S c r_buf) q = 0
    · rw [RCLike.inner_apply', RCLike.inner_apply', hF hcnt]
      ring
    · rw [hsupp hcnt, RCLike.inner_apply', RCLike.inner_apply', map_zero, zero_mul, zero_mul,
        zero_mul, sub_self]
  rw [integral_congr_ae hdiff_ae,
    integral_sub (L2.integrable_inner (𝕜 := ℂ) Φ (columnSlice F_rhs k_lvl σ))
      (L2.integrable_inner (𝕜 := ℂ) Φ Kw),
    ← L2.inner_def, ← L2.inner_def]
  ring

/-- **Elliptic `H¹ → H²` lifting and gated residual/quadratic-form theorem:**
given `u` in `SpectatorFormDomain` (no `H²` assumed on `u`) satisfying `LocalHoleWeakEquation E c r_eq u F_rhs`,
for every smooth spectator multiplier `(ψ, Dψ)` vanishing on `taggedCount (radialCoreBall S c r_buf) ≠ 0`
(`r_buf > r_eq`) and every slice `(k_lvl, σ)`:
1. `v = mult S ψ (columnSlice u k_lvl σ)` belongs to `sectorMemH2 S v` (`H²`);
2. `(mult S ψ (columnSlice F_rhs k_lvl σ) + GateKinetic.correction S Dψ (columnSlice u k_lvl σ)) =
   sectorKinOp S v hv2 + (jetHoleCoulomb - E₀) * v` almost everywhere;
3. the quadratic hole-form identity holds:
   `(sectorKin S v v).re + ∫ (jetHoleCoulomb - E₀) ‖v‖² =
   Re ⟪v, mult S ψ F_w⟫ + ½ ∑_{i, d} ‖mult S (Dψ.d i d) w‖²`. -/
theorem slice_graph_of_localHoleWeakEquation {Λ : Lattice} {M : NeutralMotif Λ}
    {η : NeutralSmear} {δ r_η a : ℝ} (hη : GreenSmear r_η η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2 * r_η ≤ δ) (ha : 0 < a) (hra : 4 * r_η ≤ a)
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (hfit : ChartFits (Λ.supercell l hl) (8 * a))
    {c : Phys} {r_eq r_buf : ℝ} (hr_buf : r_eq < r_buf)
    {u F_rhs : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hu_dom : SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c) u)
    (heq : LocalHoleWeakEquation E c r_eq u F_rhs)
    (ψ : Rep (spectators M l)) (Dψ : Derivatives (Λ.supercell l hl) ψ)
    (hψ_supp : ∀ q : SectorConfig (spectators M l),
      taggedCount (radialCoreBall (Λ.supercell l hl) c r_buf) q ≠ 0 → ψ q = 0)
    (k_lvl : ℕ) (σ : Fin 2) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let z₀ := cellPoint S c
    let w := columnSlice u k_lvl σ
    let F_w := columnSlice F_rhs k_lvl σ
    let v := mult S ψ w
    ∃ hv2 : sectorMemH2 S v,
      (∀ᵐ q ∂fermionConfigMeasure S n,
        (mult S ψ F_w + GateKinetic.correction S Dψ w) q =
          sectorKinOp S v hv2 q +
            ((jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy : ℝ) : ℂ) * v q) ∧
      Integrable (fun q => (jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) * ‖v q‖ ^ 2)
        (fermionConfigMeasure S n) ∧
      (sectorKin S v v).re +
          (∫ q, (jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) * ‖v q‖ ^ 2
            ∂fermionConfigMeasure S n) =
        (inner ℂ v (mult S ψ F_w)).re +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ d : Fin 3, ‖mult S (Dψ.d i d) w‖ ^ 2 := by
  intro S n z₀ w F_w v
  let μ_n := fermionConfigMeasure S n
  have hw1 : sectorMemH1 S w := hu_dom.memH1 k_lvl σ
  have hv1 : sectorMemH1 S v := mult_memH1 S Dψ w hw1
  let V_hole (q : SectorConfig n) : ℝ :=
    jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy
  have hVv_memLp : MemLp (fun q : SectorConfig n => (V_hole q : ℂ) * v q) 2 μ_n :=
    jetHoleCoulomb_mul_memLp_of_memH1 hη hδ hsep hrδ ha hra E hfit z₀ v hv1
  let Vv_lp : SpaceSpinL2 S n := hVv_memLp.toLp _
  let H_kin : SpaceSpinL2 S n := mult S ψ F_w + GateKinetic.correction S Dψ w - Vv_lp
  have hcoeff (s : SectorSpin n) (m : SectorFreq n) :
      sectorCoeff S H_kin s m = (sectorSymbol S m : ℂ) * sectorCoeff S v s m := by
    let φ := sectorMode S s m
    let Φ := mult S ψ φ
    have hΦ2 : sectorMemH2 S Φ := mult_sectorMode_memH2 S Dψ s m
    have h1 : sectorCoeff S (mult S ψ F_w) s m = inner ℂ Φ F_w := by
      change inner ℂ φ (mult S ψ F_w) = inner ℂ (mult S ψ φ) F_w
      exact (GateKinetic.mult_symm S ψ φ F_w).symm
    have h2 : sectorCoeff S Vv_lp s m =
        ∫ q, conj (Φ q) * ((V_hole q : ℂ) * w q) ∂μ_n := by
      change inner ℂ φ Vv_lp = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hVv_memLp.coeFn_toLp, mult_ae S ψ w, mult_ae S ψ φ] with q hVvq hvq hΦq
      change inner ℂ (φ q) (Vv_lp q) = conj (Φ q) * ((V_hole q : ℂ) * w q)
      have hvq' : v q = (ψ q : ℂ) * w q := hvq
      have hΦq' : Φ q = (ψ q : ℂ) * φ q := hΦq
      rw [RCLike.inner_apply', hVvq, hvq', hΦq', map_mul, Complex.conj_ofReal]
      ring
    have hweak := heq r_buf hr_buf ψ Dψ hψ_supp k_lvl σ s m
    have hcomm := sectorKin_mult_mode_commutator_of_memH1 S Dψ w hw1 s m
    change inner ℂ φ (mult S ψ F_w + GateKinetic.correction S Dψ w - Vv_lp) = _
    rw [inner_sub_right, inner_add_right]
    change sectorCoeff S (mult S ψ F_w) s m +
        sectorCoeff S (GateKinetic.correction S Dψ w) s m -
        sectorCoeff S Vv_lp s m =
      (sectorSymbol S m : ℂ) * sectorCoeff S v s m
    rw [h1, h2, ← hweak, hcomm]
    ring
  obtain ⟨hv2, hK_eq⟩ := GateKinetic.graph_of_coeff S v H_kin hcoeff
  have hres_vec : mult S ψ F_w + GateKinetic.correction S Dψ w = sectorKinOp S v hv2 + Vv_lp := by
    rw [hK_eq]
    dsimp only [H_kin]
    abel
  have hres_ae : ∀ᵐ q ∂μ_n,
      (mult S ψ F_w + GateKinetic.correction S Dψ w) q =
        sectorKinOp S v hv2 q + (V_hole q : ℂ) * v q := by
    have hvec_ae : ⇑(mult S ψ F_w + GateKinetic.correction S Dψ w) =ᵐ[μ_n]
        ⇑(sectorKinOp S v hv2 + Vv_lp) := by
      rw [hres_vec]
    filter_upwards [hvec_ae, Lp.coeFn_add (sectorKinOp S v hv2) Vv_lp, hVv_memLp.coeFn_toLp]
      with q h1 h2 h3
    rw [h1, h2, Pi.add_apply, h3]
  obtain ⟨hint, hsplit⟩ :=
    graph_form_split V_hole v (mult S ψ F_w + GateKinetic.correction S Dψ w) hv2 hres_ae
  refine ⟨hv2, hres_ae, hint, ?_⟩
  rw [hsplit, inner_add_right, Complex.add_re, correction_pair_of_memH1 S Dψ w hw1]

/-! ## 3. Collar mask data, auxiliary gap mask `h_aux`, and `TubeMaskProfile` bridge -/

/-- Pointwise and derivative specification for a smooth one-hole spectator product mask `h_mask`
around `c` transitioning in the collar `radialCoreBall S c r_out \ radialCoreBall S c r_in`. -/
structure CollarMaskData {n : ℕ} (S : Lattice) (c : Phys) (r_in r_out M₁ M₂ : ℝ)
    (h_mask : Rep n) (D_mask : Derivatives S h_mask) : Prop where
  symm : ∀ (π : Equiv.Perm (Fin n)) (q : SectorConfig n), h_mask (q ∘ π) = h_mask q
  mem_Icc : ∀ q : SectorConfig n, 0 ≤ h_mask q ∧ h_mask q ≤ 1
  zero_of_inside :
    ∀ q : SectorConfig n, taggedCount (radialCoreBall S c r_in) q ≠ 0 → h_mask q = 0
  d_zero_of_inside :
    ∀ (i : Fin n) (d : Fin 3) (q : SectorConfig n),
      taggedCount (radialCoreBall S c r_in) q ≠ 0 → D_mask.d i d q = 0
  dd_zero_of_inside :
    ∀ (i : Fin n) (d : Fin 3) (q : SectorConfig n),
      taggedCount (radialCoreBall S c r_in) q ≠ 0 → D_mask.dd i d q = 0
  d_le :
    ∀ (i : Fin n) (d : Fin 3) (q : SectorConfig n),
      |D_mask.d i d q| ≤ M₁ * (radialCoreBall S c r_out).indicator (fun _ => (1 : ℝ)) (q i).1
  dd_le :
    ∀ (i : Fin n) (d : Fin 3) (q : SectorConfig n),
      |D_mask.dd i d q| ≤ M₂ * (radialCoreBall S c r_out).indicator (fun _ => (1 : ℝ)) (q i).1

theorem CollarMaskData.mono_out {n : ℕ} {S : Lattice} {c : Phys}
    {r_in r_out r_out' M₁ M₂ : ℝ} {h_mask : Rep n} {D_mask : Derivatives S h_mask}
    (h : CollarMaskData S c r_in r_out M₁ M₂ h_mask D_mask)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hr : r_out ≤ r_out') :
    CollarMaskData S c r_in r_out' M₁ M₂ h_mask D_mask := by
  have hsub : radialCoreBall S c r_out ⊆ radialCoreBall S c r_out' :=
    radialCoreBall_mono S (by simp; linarith)
  refine
    { symm := h.symm
      mem_Icc := h.mem_Icc
      zero_of_inside := h.zero_of_inside
      d_zero_of_inside := h.d_zero_of_inside
      dd_zero_of_inside := h.dd_zero_of_inside
      d_le := fun i d q => (h.d_le i d q).trans
        (mul_le_mul_of_nonneg_left
          (indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) (q i).1) hM₁)
      dd_le := fun i d q => (h.dd_le i d q).trans
        (mul_le_mul_of_nonneg_left
          (indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) (q i).1) hM₂) }

/-! ## 4. T2 collar kinetic bound, `‖K_comm‖ ≤ C_comm`, and global `IsHoleSpectatorResidual` -/

private theorem integrable_gate_sq_slice {S : Lattice} {n : ℕ} (g : Rep n) (w : SpaceSpinL2 S n) :
    Integrable (fun q : SectorConfig n => (g q) ^ 2 * ‖w q‖ ^ 2) (fermionConfigMeasure S n) := by
  have hw : Integrable (fun q : SectorConfig n => ‖w q‖ ^ 2) (fermionConfigMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  refine hw.bdd_mul (c := ‖g‖ ^ 2) (g.continuous.pow 2).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hc := g.norm_coe_le_norm q
  rw [Real.norm_eq_abs] at hc
  exact (sq_abs (g q)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc 2)

private theorem norm_sq_mult_eq {S : Lattice} {n : ℕ} (g : Rep n) (w : SpaceSpinL2 S n) :
    ‖mult S g w‖ ^ 2 = ∫ q, (g q) ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n := by
  have hnorm : ‖mult S g w‖ ^ 2 = ∫ q, ‖(mult S g w) q‖ ^ 2 ∂fermionConfigMeasure S n := by
    have h := norm_sq_toLp (Lp.memLp (mult S g w))
    rwa [Lp.toLp_coeFn] at h
  rw [hnorm]
  refine integral_congr_ae ?_
  filter_upwards [mult_ae S g w] with q hq
  rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem taggedCount_pow_le_sum_of_cover {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {U : Set Cell} {V : ι → Set Cell} (hcov : U ⊆ ⋃ j : ι, V j)
    (p : ℕ) (q : SectorConfig n) :
    (1 + taggedCount U q) ^ p ≤
      (Fintype.card ι : ℝ) ^ p * ∑ j : ι, (1 + taggedCount (V j) q) ^ p := by
  have hcnt_le : taggedCount U q ≤ ∑ j : ι, taggedCount (V j) q := by
    rw [LocalBudget.taggedCount_eq_sum]
    simp_rw [LocalBudget.taggedCount_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (q i).1 ∈ U
    · obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (hcov hi)
      rw [indicator_of_mem hi]
      calc (1 : ℝ) = (V j₀).indicator (fun _ => (1 : ℝ)) (q i).1 :=
            (indicator_of_mem hj₀ (fun _ => (1 : ℝ))).symm
        _ ≤ ∑ j : ι, (V j).indicator (fun _ => (1 : ℝ)) (q i).1 :=
            Finset.single_le_sum
              (f := fun j : ι => (V j).indicator (fun _ => (1 : ℝ)) (q i).1)
              (fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
              (Finset.mem_univ j₀)
    · rw [indicator_of_notMem hi]
      exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have h1_le_card : (1 : ℝ) ≤ ∑ _j : ι, (1 : ℝ) := by
    obtain ⟨j_wit⟩ := ‹Nonempty ι›
    exact Finset.single_le_sum (f := fun _ : ι => (1 : ℝ))
      (fun _ _ => zero_le_one) (Finset.mem_univ j_wit)
  have h1_add_le : 1 + taggedCount U q ≤ ∑ j : ι, (1 + taggedCount (V j) q) := by
    rw [Finset.sum_add_distrib]
    exact add_le_add h1_le_card hcnt_le
  let x_fn (j : ι) : ℝ := 1 + taggedCount (V j) q
  have hx_nn (j : ι) : 0 ≤ x_fn j := by
    dsimp [x_fn]
    linarith [LocalBudget.taggedCount_nonneg (V j) q]
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ x_fn Finset.univ_nonempty
  have hsum_le_max : (∑ j : ι, x_fn j) ≤ (Fintype.card ι : ℝ) * x_fn j₀ := by
    calc (∑ j : ι, x_fn j) ≤ ∑ _j : ι, x_fn j₀ := Finset.sum_le_sum fun j hj => hj₀_max j hj
      _ = (Fintype.card ι : ℝ) * x_fn j₀ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnn_lhs : 0 ≤ 1 + taggedCount U q := by
    linarith [LocalBudget.taggedCount_nonneg U q]
  calc (1 + taggedCount U q) ^ p
      ≤ ((Fintype.card ι : ℝ) * x_fn j₀) ^ p :=
        pow_le_pow_left₀ hnn_lhs (h1_add_le.trans hsum_le_max) p
    _ = (Fintype.card ι : ℝ) ^ p * (x_fn j₀) ^ p := mul_pow _ _ p
    _ ≤ (Fintype.card ι : ℝ) ^ p * ∑ j : ι, (x_fn j) ^ p :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j : ι => (x_fn j) ^ p)
            (fun j _ => pow_nonneg (hx_nn j) p) (Finset.mem_univ j₀))
          (pow_nonneg (Nat.cast_nonneg _) p)

/-- Transfer any fixed-`a`-patch count moment `C_cnt_p` on `u` to an arbitrary ball radius `0 ≤ R`
around `y₀ : Phys` with explicit polynomial cover factor `(polyGridConst (a / 2) R) ^ (p + 1)`. -/
theorem ball_count_moment_le_of_patch {S : Lattice} {n : ℕ} {a R C_cnt_p : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (p : ℕ) (u : ColumnSpace S n)
    (hu_cnt : ∀ y' : Phys,
      (∫ w, ((1 + taggedCount (radialCoreBall S y' a) w.2.2 : ℝ) ^ p) * ‖u w‖ ^ 2
        ∂columnMeasure S n) ≤ C_cnt_p)
    (y₀ : Phys) :
    (∫ w, ((1 + taggedCount (radialCoreBall S y₀ R) w.2.2 : ℝ) ^ p) * ‖u w‖ ^ 2
      ∂columnMeasure S n) ≤
      (polyGridConst (a / 2) R) ^ (p + 1) * C_cnt_p := by
  have hC_nn : 0 ≤ C_cnt_p :=
    le_trans (integral_nonneg fun w =>
      mul_nonneg (pow_nonneg
        (by linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ a) w.2.2]) p)
        (sq_nonneg _)) (hu_cnt y₀)
  have hh : 0 < a / 2 := half_pos ha
  let GridR := Fin 3 → Fin (2 * ⌈R / (a / 2)⌉₊ + 1)
  have : Nonempty GridR := ⟨fun _ => ⟨0, Nat.succ_pos _⟩⟩
  have hcard_le : (Fintype.card GridR : ℝ) ≤ polyGridConst (a / 2) R := by
    have h := grid_card_le_of_nonneg hh hR (le_refl (0 : ℝ))
    simpa only [mul_zero, zero_add, zero_pow (by norm_num : 3 ≠ 0), add_zero, mul_one] using h
  let g_pt (j : GridR) : Phys := y₀ + budgetGrid (a / 2) ⌈R / (a / 2)⌉₊ j
  have hcover : radialCoreBall S y₀ R ⊆ ⋃ j : GridR, radialCoreBall S (g_pt j) a := by
    have hc := radialCoreBall_subset_grid S y₀ R hh
    rwa [show 2 * (a / 2) = a by ring] at hc
  have hpt_pow (q : SectorConfig n) :
      (1 + taggedCount (radialCoreBall S y₀ R) q) ^ p ≤
        (Fintype.card GridR : ℝ) ^ p *
          ∑ j : GridR, (1 + taggedCount (radialCoreBall S (g_pt j) a) q) ^ p :=
    taggedCount_pow_le_sum_of_cover hcover p q
  have hu_sq : Integrable (fun w : ColumnIndex n => ‖u w‖ ^ 2) (columnMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have hint_ball (y' : Phys) (r' : ℝ) :
      Integrable
        (fun w : ColumnIndex n =>
          ((1 + taggedCount (radialCoreBall S y' r') w.2.2 : ℝ) ^ p) * ‖u w‖ ^ 2)
        (columnMeasure S n) := by
    refine hu_sq.bdd_mul (c := (1 + (n : ℝ)) ^ p)
      ((((measurable_taggedCount (measurableSet_radialCoreBall S y' r')).comp
        (measurable_snd.comp measurable_snd)).const_add 1).pow_const p).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    have hnn : 0 ≤ 1 + taggedCount (radialCoreBall S y' r') w.2.2 := by
      linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y' r') w.2.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn p)]
    exact pow_le_pow_left₀ hnn
      (by linarith [LocalBudget.taggedCount_le_card (radialCoreBall S y' r') w.2.2]) p
  calc (∫ w, ((1 + taggedCount (radialCoreBall S y₀ R) w.2.2 : ℝ) ^ p) * ‖u w‖ ^ 2
        ∂columnMeasure S n)
      ≤ ∫ w, ((Fintype.card GridR : ℝ) ^ p *
          ∑ j : GridR, (1 + taggedCount (radialCoreBall S (g_pt j) a) w.2.2 : ℝ) ^ p) *
          ‖u w‖ ^ 2 ∂columnMeasure S n := by
        refine integral_mono (hint_ball y₀ R)
          (by
            have hsum_int : Integrable (fun w : ColumnIndex n =>
                ∑ j : GridR,
                  ((1 + taggedCount (radialCoreBall S (g_pt j) a) w.2.2 : ℝ) ^ p) * ‖u w‖ ^ 2)
                (columnMeasure S n) :=
              integrable_finsetSum _ fun j _ => hint_ball (g_pt j) a
            refine (hsum_int.const_mul ((Fintype.card GridR : ℝ) ^ p)).congr
              (ae_of_all _ fun w => ?_)
            dsimp only
            rw [← Finset.sum_mul, ← mul_assoc])
          (fun w => mul_le_mul_of_nonneg_right (hpt_pow w.2.2) (sq_nonneg _))
    _ = (Fintype.card GridR : ℝ) ^ p *
          ∑ j : GridR, ∫ w, ((1 + taggedCount (radialCoreBall S (g_pt j) a) w.2.2 : ℝ) ^ p) *
            ‖u w‖ ^ 2 ∂columnMeasure S n := by
        have hrew : (fun w : ColumnIndex n =>
              ((Fintype.card GridR : ℝ) ^ p *
                ∑ j : GridR, (1 + taggedCount (radialCoreBall S (g_pt j) a) w.2.2 : ℝ) ^ p) *
                ‖u w‖ ^ 2) =
            fun w => (Fintype.card GridR : ℝ) ^ p *
              ∑ j : GridR, ((1 + taggedCount (radialCoreBall S (g_pt j) a) w.2.2 : ℝ) ^ p) *
                ‖u w‖ ^ 2 := by
          funext w
          rw [mul_assoc, Finset.sum_mul]
        rw [hrew, integral_const_mul,
          integral_finsetSum _ fun j _ => hint_ball (g_pt j) a]
    _ ≤ (Fintype.card GridR : ℝ) ^ p * ((Fintype.card GridR : ℝ) * C_cnt_p) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) p)
        calc (∑ j : GridR, ∫ w, ((1 + taggedCount (radialCoreBall S (g_pt j) a) w.2.2 : ℝ) ^ p) *
              ‖u w‖ ^ 2 ∂columnMeasure S n)
            ≤ ∑ _j : GridR, C_cnt_p := Finset.sum_le_sum fun j _ => hu_cnt (g_pt j)
          _ = (Fintype.card GridR : ℝ) * C_cnt_p := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card GridR : ℝ) ^ (p + 1) * C_cnt_p := by
        rw [pow_succ, mul_assoc]
    _ ≤ (polyGridConst (a / 2) R) ^ (p + 1) * C_cnt_p :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le (p + 1)) hC_nn

/-- From `a`-patch restored smeared-field bounds on `u`, the `4 * a`-ball restored smeared-field
energy around any `y₀ : Phys` is bounded by `ENNReal.ofReal (4913 * C_fld)`. -/
theorem ball_four_mul_restoredField_le_of_patch {Λ : Lattice} {M : NeutralMotif Λ}
    {η : NeutralSmear} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys}
    {a C_fld : ℝ} (ha : 0 < a)
    {u : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hu_fld : ∀ v₀ : Phys,
      (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall v₀ a)
            (smearChart (Λ.supercell l hl) E.cell.green η (chargeList M hl x)
              (toCoord (Λ.supercell l hl) c)))
          ∂jetTagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
            (cellPoint (Λ.supercell l hl) c) u) ≤
        ENNReal.ofReal C_fld)
    (y₀ : Phys) :
    (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall (0 : Phys) (4 * a))
          (smearChart (Λ.supercell l hl) E.cell.green η (chargeList M hl x)
            (toCoord (Λ.supercell l hl) y₀)))
        ∂jetTagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
          (cellPoint (Λ.supercell l hl) c) u) ≤
      ENNReal.ofReal (4913 * C_fld) := by
  let S := Λ.supercell l hl
  let N := M.q * l ^ 3
  have hh : 0 < a / 2 := half_pos ha
  have hdiv : (4 * a) / (a / 2) = 8 := by field_simp; ring
  have hm_eq : ⌈(4 * a) / (a / 2)⌉₊ = 8 := by rw [hdiv]; norm_num
  let ι := Fin 3 → Fin (2 * ⌈(4 * a) / (a / 2)⌉₊ + 1)
  have hcard : (Fintype.card ι : ℝ) = 4913 := by
    dsimp [ι]
    rw [hm_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  let v_grid (j : ι) : Phys := (y₀ - c) + budgetGrid (a / 2) ⌈(4 * a) / (a / 2)⌉₊ j
  have hcover : closedBall (y₀ - c) (4 * a) ⊆ ⋃ j : ι, closedBall (v_grid j) a := by
    have hc := closedBall_subset_grid (y₀ - c) (4 * a) hh
    rwa [show 2 * (a / 2) = a by ring] at hc
  have hpt (x : SectorConfig N) :
      WardShell.fieldEnergy (closedBall (0 : Phys) (4 * a))
          (smearChart S E.cell.green η (chargeList M hl x) (toCoord S y₀)) ≤
        ∑ j : ι, WardShell.fieldEnergy (closedBall (v_grid j) a)
          (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) := by
    rw [fieldEnergy_smearChart_shift S E.cell.green_eq η (chargeList M hl x) c y₀ (4 * a)]
    have hf_cont : Continuous (fun w : Phys =>
        ‖gradient (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) w‖ ^ 2) := by
      have hchart_cont : Continuous fun w : Phys => toCell (toCoord S c + toCoord S w) := by
        have hred : Continuous (toCoord S) :=
          (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
        exact (continuous_pi fun d => (AddCircle.continuous_mk' (1 : ℝ)).comp
          (continuous_apply d)).comp (continuous_const.add hred)
      have hEq : (fun w : Phys =>
            ‖gradient (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) w‖ ^ 2) =
          fun w =>
            ‖neutralField S E.cell.green η (chargeList M hl x)
              (toCell (toCoord S c + toCoord S w))‖ ^ 2 := by
        funext w
        change ‖gradient (fun r => smearedPotential S E.cell.green η (chargeList M hl x)
          (toCell (toCoord S c + toCoord S r))) w‖ ^ 2 = _
        rw [smeared_chart_gradient S E.cell.green_eq η (chargeList M hl x) (toCoord S c) w,
          norm_neg]
      rw [hEq]
      exact ((neutralField_continuous S E.cell.green_eq η _).comp hchart_cont).norm.pow 2
    exact setIntegral_closedBall_le_sum_of_cover hcover
      (fun w => ‖gradient (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) w‖ ^ 2)
      hf_cont (fun _ => sq_nonneg _)
  let μ_law := jetTagConfigLaw S (particles_succ M hl) (cellPoint S c) u
  have hmeas_j (j : ι) : Measurable fun x : SectorConfig N =>
      ENNReal.ofReal (WardShell.fieldEnergy (closedBall (v_grid j) a)
        (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c))) :=
    (fieldEnergy_measurable_chargeList M η hl E.cell.green_eq c (v_grid j) a).ennreal_ofReal
  calc (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall (0 : Phys) (4 * a))
          (smearChart S E.cell.green η (chargeList M hl x) (toCoord S y₀))) ∂μ_law)
      ≤ ∫⁻ x, ∑ j : ι, ENNReal.ofReal (WardShell.fieldEnergy (closedBall (v_grid j) a)
          (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c))) ∂μ_law := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by
          unfold WardShell.fieldEnergy
          exact integral_nonneg fun _ => sq_nonneg _]
        exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = ∑ j : ι, ∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall (v_grid j) a)
          (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c))) ∂μ_law :=
        lintegral_finsetSum _ fun j _ => hmeas_j j
    _ ≤ ∑ _j : ι, ENNReal.ofReal C_fld :=
        Finset.sum_le_sum fun j _ => hu_fld (v_grid j)
    _ ≤ ENNReal.ofReal (4913 * C_fld) := by
        by_cases hCf : 0 ≤ C_fld
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← hcard, ← ENNReal.ofReal_mul (by rw [hcard]; norm_num)]
        · have h0 : ENNReal.ofReal C_fld = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hCf)
          have h0' : ENNReal.ofReal (4913 * C_fld) = 0 :=
            ENNReal.ofReal_eq_zero.mpr (by linarith)
          simp [h0, h0']

private theorem collar_slice_weighted_kinetic_of_gateFamily {S : Lattice} {n : ℕ}
    {a lo r_in C_ins C_trial C_osc C_dims C_cnt_grad C_sh M_aux₁ b_self B_F : ℝ}
    (ha : 0 < a) (hC_ins : 0 ≤ C_ins) (hC_trial : 0 ≤ C_trial) (hC_osc : 0 ≤ C_osc)
    (hC_dims : 0 ≤ C_dims) (hC_cnt_grad : 0 ≤ C_cnt_grad) (hC_sh : 0 ≤ C_sh)
    (_hM_aux₁ : 0 ≤ M_aux₁) (hb_self : 0 ≤ b_self) (_hBF_nn : 0 ≤ B_F)
    (c y₀ : Phys) (hlo1 : a ≤ lo) (hlo2 : lo + a / 4 ≤ (7 / 4 : ℝ) * a)
    (g_fam : ShellSelection.Index n → Rep n)
    (G_fam : ∀ α : ShellSelection.Index n, Derivatives S (g_fam α))
    (hraw_lower_q : ∀ q : SectorConfig n,
      (1 + taggedCount (radialCoreBall S y₀ a) q) / 8 ≤
        ∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2)
    (hraw_sum_10_q : ∀ q : SectorConfig n,
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) ≤
        10 * (1 + taggedCount (radialCoreBall S y₀ (4 * a)) q))
    (hims_q : ∀ q : SectorConfig n,
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2) ≤
        C_dims * ((C_cnt_grad + C_sh) / a ^ 2) *
          (1 + taggedCount (radialCoreBall S y₀ (4 * a)) q) ^ 3)
    (hactive_q : ∀ (α : ShellSelection.Index n) (q : SectorConfig n),
      g_fam α q ≠ 0 →
        (2 : ℝ) ^ α.1.val ≤ 2 * (1 + taggedCount (radialCoreBall S y₀ (4 * a)) q))
    (F_rest : SectorConfig n → ℝ) (hF_rest_meas : Measurable F_rest)
    (hF_rest_bounds : ∀ q : SectorConfig n, 0 ≤ F_rest q ∧ F_rest q ≤ B_F)
    (w F_w w_aux : SpaceSpinL2 S n) (hw_aux2 : sectorMemH2 S w_aux)
    (hw_aux_sq_le_ae : ∀ᵐ q ∂fermionConfigMeasure S n, ‖w_aux q‖ ^ 2 ≤ ‖w q‖ ^ 2)
    (hα_bound : ∀ α : ShellSelection.Index n,
      (∑ i : Fin n, ∑ d : Fin 3,
        ∫ q, (radialCoreBall S y₀ (stripRadius lo a α.2)).indicator
          (fun _ => (1 : ℝ)) (q i).1 *
          ‖hardySectorGradient S (mult S (g_fam α) w_aux) i d q‖ ^ 2
          ∂fermionConfigMeasure S n) ≤
        4 * ((∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖F_w q‖) ∂fermionConfigMeasure S n) +
          (∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) +
          3 * M_aux₁ ^ 2 *
            (∫ q, (g_fam α q) ^ 2 *
              ((1 + taggedCount (radialCoreBall S c r_in) q) * ‖w q‖ ^ 2)
              ∂fermionConfigMeasure S n) +
          (C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
            ‖mult S (g_fam α) w‖ ^ 2 +
          C_osc * (4 * (2 : ℝ) ^ α.1.val) *
            ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
              ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂fermionConfigMeasure S n)) :
    let μ_n := fermionConfigMeasure S n
    let U_a := radialCoreBall S y₀ a
    let K_cnt4_y : ℝ :=
      64 * (5 + 10 * C_ins + 7290 * C_trial + 40 * C_osc +
        15 * M_aux₁ ^ 2 +
        2 * C_dims * ((C_cnt_grad + C_sh) / a ^ 2))
    let K_cnt4_c : ℝ := 64 * (15 * M_aux₁ ^ 2)
    let K_rhs : ℝ := 320
    let K_self : ℝ := 64 * (40 * C_osc * (24 * Real.pi * b_self))
    let K_fld : ℝ := 64 * (120 * C_osc)
    (∫⁻ q, ENNReal.ofReal
        ((1 + taggedCount U_a q) *
          ∑ i : Fin n, U_a.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ∑ d : Fin 3, ‖hardySectorGradient S w_aux i d q‖ ^ 2) ∂μ_n) ≤
      ENNReal.ofReal (K_cnt4_y *
        ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * a)) q) ^ 4) * ‖w q‖ ^ 2 ∂μ_n) +
      ENNReal.ofReal (K_cnt4_c *
        ∫ q, ((1 + taggedCount (radialCoreBall S c r_in) q) ^ 4) * ‖w q‖ ^ 2 ∂μ_n) +
      ENNReal.ofReal (K_rhs * ‖F_w‖ ^ 2) +
      ENNReal.ofReal (K_self * ‖w‖ ^ 2) +
      ENNReal.ofReal K_fld *
        ∫⁻ q, ENNReal.ofReal (‖w q‖ ^ 2) * ENNReal.ofReal (F_rest q) ∂μ_n := by
  intro μ_n U_a K_cnt4_y K_cnt4_c K_rhs K_self K_fld
  have hK_cnt4_y : 0 ≤ K_cnt4_y := by dsimp [K_cnt4_y]; positivity
  have hK_cnt4_c : 0 ≤ K_cnt4_c := by dsimp [K_cnt4_c]; positivity
  have hK_rhs : 0 ≤ K_rhs := by dsimp [K_rhs]; positivity
  have hK_self : 0 ≤ K_self := by dsimp [K_self]; positivity
  have hK_fld : 0 ≤ K_fld := by dsimp [K_fld]; positivity
  have hw_sq_int : Integrable (fun q => ‖w q‖ ^ 2) μ_n :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  have hFw_sq_int : Integrable (fun q => ‖F_w q‖ ^ 2) μ_n :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F_w)).1 (Lp.memLp F_w)
  have hcnt4_y_int : Integrable
      (fun q => ((1 + taggedCount (radialCoreBall S y₀ (4 * a)) q) ^ 4) * ‖w q‖ ^ 2) μ_n := by
    refine hw_sq_int.bdd_mul (c := (1 + (n : ℝ)) ^ 4)
      (((measurable_taggedCount (measurableSet_radialCoreBall S y₀ (4 * a))).const_add 1).pow_const
        4).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    have hnn : 0 ≤ 1 + taggedCount (radialCoreBall S y₀ (4 * a)) q := by
      linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ (4 * a)) q]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 4)]
    exact pow_le_pow_left₀ hnn
      (by linarith [LocalBudget.taggedCount_le_card (radialCoreBall S y₀ (4 * a)) q]) 4
  have hcnt4_c_int : Integrable
      (fun q => ((1 + taggedCount (radialCoreBall S c r_in) q) ^ 4) * ‖w q‖ ^ 2) μ_n := by
    refine hw_sq_int.bdd_mul (c := (1 + (n : ℝ)) ^ 4)
      (((measurable_taggedCount (measurableSet_radialCoreBall S c r_in)).const_add 1).pow_const
        4).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    have hnn : 0 ≤ 1 + taggedCount (radialCoreBall S c r_in) q := by
      linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S c r_in) q]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 4)]
    exact pow_le_pow_left₀ hnn
      (by linarith [LocalBudget.taggedCount_le_card (radialCoreBall S c r_in) q]) 4
  obtain ⟨hlhs_nn, hlhs_int, hprod_step⟩ :=
    slice_weighted_kinetic_product_step ha y₀ hlo1 hlo2 g_fam G_fam hraw_lower_q w_aux hw_aux2
  let N_4a (q : SectorConfig n) : ℝ := taggedCount (radialCoreBall S y₀ (4 * a)) q
  let N_in (q : SectorConfig n) : ℝ := taggedCount (radialCoreBall S c r_in) q
  have hN4a_nn (q : SectorConfig n) : 0 ≤ N_4a q :=
    LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ (4 * a)) q
  have hNin_nn (q : SectorConfig n) : 0 ≤ N_in q :=
    LocalBudget.taggedCount_nonneg (radialCoreBall S c r_in) q
  have hG_w_aux_le_w (α : ShellSelection.Index n) (i : Fin n) (d : Fin 3) :
      ‖mult S ((G_fam α).d i d) w_aux‖ ^ 2 ≤ ‖mult S ((G_fam α).d i d) w‖ ^ 2 := by
    rw [norm_sq_mult_eq, norm_sq_mult_eq]
    refine integral_mono_ae (integrable_gate_sq_slice ((G_fam α).d i d) w_aux)
      (integrable_gate_sq_slice ((G_fam α).d i d) w) ?_
    filter_upwards [hw_aux_sq_le_ae] with q hq
    exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)
  have hsum_res :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        ∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖F_w q‖) ∂μ_n) ≤
        5 * (∫ q, (1 + N_4a q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) + 5 * ‖F_w‖ ^ 2 := by
    have hwf_int : Integrable (fun q => ‖w q‖ * ‖F_w q‖) μ_n := by
      have h1 : Integrable (fun q => (1 / 2 : ℝ) * (‖w q‖ ^ 2 + ‖F_w q‖ ^ 2)) μ_n :=
        (integrable_add_fn hw_sq_int hFw_sq_int).const_mul (1 / 2)
      refine h1.mono'
        ((Lp.aestronglyMeasurable w).norm.mul (Lp.aestronglyMeasurable F_w).norm)
        (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hsq := sq_nonneg (‖w q‖ - ‖F_w q‖)
      have hid : (1 / 2 : ℝ) * (‖w q‖ ^ 2 + ‖F_w q‖ ^ 2) - ‖w q‖ * ‖F_w q‖ =
          (1 / 2 : ℝ) * (‖w q‖ - ‖F_w q‖) ^ 2 := by ring
      linarith only [hsq, hid]
    have hg_wf_int (α : ShellSelection.Index n) :
        Integrable (fun q => (2 : ℝ) ^ α.1.val * ((g_fam α q) ^ 2 * (‖w q‖ * ‖F_w q‖))) μ_n := by
      refine (hwf_int.bdd_mul (c := ‖g_fam α‖ ^ 2)
        ((g_fam α).continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun q => ?_)).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hc := (g_fam α).norm_coe_le_norm q
      rw [Real.norm_eq_abs] at hc
      exact (sq_abs (g_fam α q)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc 2)
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun α _ => hg_wf_int α]
    have hFw_norm_eq : ‖F_w‖ ^ 2 = ∫ q, ‖F_w q‖ ^ 2 ∂μ_n := by
      have h := norm_sq_toLp (Lp.memLp F_w)
      rwa [Lp.toLp_coeFn] at h
    rw [hFw_norm_eq]
    refine (integral_mono (integrable_finsetSum _ fun α _ => hg_wf_int α)
      (integrable_add_fn (hcnt4_y_int.const_mul 5) (hFw_sq_int.const_mul 5)) fun q => ?_).trans_eq
      (by rw [integral_add (hcnt4_y_int.const_mul 5) (hFw_sq_int.const_mul 5),
        integral_const_mul, integral_const_mul])
    dsimp only
    have hpull : (∑ α : ShellSelection.Index n,
          (2 : ℝ) ^ α.1.val * ((g_fam α q) ^ 2 * (‖w q‖ * ‖F_w q‖))) =
        (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
          (‖w q‖ * ‖F_w q‖) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    have h10 := hraw_sum_10_q q
    have hnn_N := hN4a_nn q
    have h2_le_4 : (1 + N_4a q) ^ 2 ≤ (1 + N_4a q) ^ 4 :=
      pow_le_pow_right₀ (by linarith only [hnn_N]) (by norm_num)
    calc (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) * (‖w q‖ * ‖F_w q‖)
        ≤ (10 * (1 + N_4a q)) * (‖w q‖ * ‖F_w q‖) :=
          mul_le_mul_of_nonneg_right h10 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ 5 * ((1 + N_4a q) ^ 2 * ‖w q‖ ^ 2) + 5 * ‖F_w q‖ ^ 2 := by
          have hsq := sq_nonneg ((1 + N_4a q) * ‖w q‖ - ‖F_w q‖)
          have hid : 5 * ((1 + N_4a q) ^ 2 * ‖w q‖ ^ 2) + 5 * ‖F_w q‖ ^ 2 -
              (10 * (1 + N_4a q)) * (‖w q‖ * ‖F_w q‖) =
              5 * ((1 + N_4a q) * ‖w q‖ - ‖F_w q‖) ^ 2 := by ring
          linarith only [hsq, hid]
      _ ≤ 5 * ((1 + N_4a q) ^ 4 * ‖w q‖ ^ 2) + 5 * ‖F_w q‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right h2_le_4 (sq_nonneg ‖w q‖)
          linarith only [hm]
  have hsum_ims :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        ∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) ≤
        (C_dims * ((C_cnt_grad + C_sh) / a ^ 2)) *
          ∫ q, (1 + N_4a q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n := by
    simp_rw [norm_sq_mult_eq]
    have hint_α (α : ShellSelection.Index n) :
        Integrable (fun q => (2 : ℝ) ^ α.1.val *
          (∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2)) μ_n :=
      (integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun d _ =>
          integrable_gate_sq_slice ((G_fam α).d i d) w).const_mul _
    have heq_α (α : ShellSelection.Index n) :
        (2 : ℝ) ^ α.1.val *
          (∑ i : Fin n, ∑ d : Fin 3, ∫ q, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n) =
        ∫ q, (2 : ℝ) ^ α.1.val *
          (∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n := by
      rw [integral_const_mul,
        integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun d _ => integrable_gate_sq_slice ((G_fam α).d i d) w]
      refine congrArg ((2 : ℝ) ^ α.1.val * ·) (Finset.sum_congr rfl fun i _ => ?_)
      exact (integral_finsetSum _ fun d _ =>
        integrable_gate_sq_slice ((G_fam α).d i d) w).symm
    rw [Finset.sum_congr rfl fun α _ => heq_α α,
      ← integral_finsetSum _ fun α _ => hint_α α, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun α _ => hint_α α)
      (hcnt4_y_int.const_mul _) fun q => ?_
    dsimp only
    have hpull : (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2 * ‖w q‖ ^ 2) =
        (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2) * ‖w q‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      exact congrArg ((2 : ℝ) ^ α.1.val * ·)
        (Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm)
    rw [hpull]
    have h3_le_4 : (1 + N_4a q) ^ 3 ≤ (1 + N_4a q) ^ 4 :=
      pow_le_pow_right₀ (by linarith only [hN4a_nn q]) (by norm_num)
    calc (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            ∑ i : Fin n, ∑ d : Fin 3, ((G_fam α).d i d q) ^ 2) * ‖w q‖ ^ 2
        ≤ (C_dims * ((C_cnt_grad + C_sh) / a ^ 2) * (1 + N_4a q) ^ 3) * ‖w q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hims_q q) (sq_nonneg _)
      _ ≤ C_dims * ((C_cnt_grad + C_sh) / a ^ 2) * ((1 + N_4a q) ^ 4 * ‖w q‖ ^ 2) := by
          have hm := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3_le_4 (sq_nonneg ‖w q‖))
            (show 0 ≤ C_dims * ((C_cnt_grad + C_sh) / a ^ 2) by positivity)
          linarith only [hm]
  have hsum_daux :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        (3 * M_aux₁ ^ 2 *
          ∫ q, (g_fam α q) ^ 2 * ((1 + N_in q) * ‖w q‖ ^ 2) ∂μ_n)) ≤
        (15 * M_aux₁ ^ 2) * (∫ q, (1 + N_4a q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) +
          (15 * M_aux₁ ^ 2) * (∫ q, (1 + N_in q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) := by
    have hint_α (α : ShellSelection.Index n) :
        Integrable (fun q => (2 : ℝ) ^ α.1.val *
          (3 * M_aux₁ ^ 2 * ((g_fam α q) ^ 2 * ((1 + N_in q) * ‖w q‖ ^ 2)))) μ_n := by
      have hb1 : Integrable (fun q => (1 + N_in q) * ((g_fam α q) ^ 2 * ‖w q‖ ^ 2)) μ_n := by
        refine (integrable_gate_sq_slice (g_fam α) w).bdd_mul (c := 1 + (n : ℝ))
          ((measurable_taggedCount (measurableSet_radialCoreBall S c r_in)).const_add
            1).aestronglyMeasurable
          (ae_of_all _ fun q => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hNin_nn q])]
        linarith [LocalBudget.taggedCount_le_card (radialCoreBall S c r_in) q]
      exact ((hb1.congr (ae_of_all _ fun q => by dsimp only; ring)).const_mul
        (3 * M_aux₁ ^ 2)).const_mul _
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun α _ => hint_α α]
    refine (integral_mono (integrable_finsetSum _ fun α _ => hint_α α)
      (integrable_add_fn (hcnt4_y_int.const_mul (15 * M_aux₁ ^ 2))
        (hcnt4_c_int.const_mul (15 * M_aux₁ ^ 2)))
      fun q => ?_).trans_eq
      (by rw [integral_add (hcnt4_y_int.const_mul _) (hcnt4_c_int.const_mul _),
        integral_const_mul, integral_const_mul])
    dsimp only
    have hpull : (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          (3 * M_aux₁ ^ 2 * ((g_fam α q) ^ 2 * ((1 + N_in q) * ‖w q‖ ^ 2)))) =
        3 * M_aux₁ ^ 2 *
          ((∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
            ((1 + N_in q) * ‖w q‖ ^ 2)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    have h10 := hraw_sum_10_q q
    have h2_le_4_y : (1 + N_4a q) ^ 2 ≤ (1 + N_4a q) ^ 4 :=
      pow_le_pow_right₀ (by linarith only [hN4a_nn q]) (by norm_num)
    have h2_le_4_c : (1 + N_in q) ^ 2 ≤ (1 + N_in q) ^ 4 :=
      pow_le_pow_right₀ (by linarith only [hNin_nn q]) (by norm_num)
    have hprod_le : (1 + N_4a q) * (1 + N_in q) ≤
        (1 / 2 : ℝ) * (1 + N_4a q) ^ 4 + (1 / 2 : ℝ) * (1 + N_in q) ^ 4 := by
      have hsq := sq_nonneg ((1 + N_4a q) - (1 + N_in q))
      have hid : (1 / 2 : ℝ) * (1 + N_4a q) ^ 2 + (1 / 2 : ℝ) * (1 + N_in q) ^ 2 -
          (1 + N_4a q) * (1 + N_in q) =
          (1 / 2 : ℝ) * ((1 + N_4a q) - (1 + N_in q)) ^ 2 := by ring
      linarith only [hsq, hid, h2_le_4_y, h2_le_4_c]
    calc 3 * M_aux₁ ^ 2 *
            ((∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
              ((1 + N_in q) * ‖w q‖ ^ 2))
        ≤ 3 * M_aux₁ ^ 2 * ((10 * (1 + N_4a q)) * ((1 + N_in q) * ‖w q‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h10
              (mul_nonneg (by linarith [hNin_nn q]) (sq_nonneg _)))
            (by positivity)
      _ = 30 * M_aux₁ ^ 2 * ‖w q‖ ^ 2 * ((1 + N_4a q) * (1 + N_in q)) := by ring
      _ ≤ 30 * M_aux₁ ^ 2 * ‖w q‖ ^ 2 *
            ((1 / 2 : ℝ) * (1 + N_4a q) ^ 4 + (1 / 2 : ℝ) * (1 + N_in q) ^ 4) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 15 * M_aux₁ ^ 2 * ((1 + N_4a q) ^ 4 * ‖w q‖ ^ 2) +
            15 * M_aux₁ ^ 2 * ((1 + N_in q) ^ 4 * ‖w q‖ ^ 2) := by ring
  have hsum_mass :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        ((C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) * ‖mult S (g_fam α) w‖ ^ 2)) ≤
        (10 * C_ins + 7290 * C_trial) * ∫ q, (1 + N_4a q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n := by
    simp_rw [norm_sq_mult_eq, ← integral_const_mul]
    rw [← integral_finsetSum _ fun α _ =>
      ((integrable_gate_sq_slice (g_fam α) w).const_mul _).const_mul _]
    refine integral_mono
      (integrable_finsetSum _ fun α _ =>
        ((integrable_gate_sq_slice (g_fam α) w).const_mul _).const_mul _)
      (hcnt4_y_int.const_mul _) fun q => ?_
    dsimp only
    have hcap_on_active (α : ShellSelection.Index n) :
        (g_fam α q) ^ 2 * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3) ≤
          (g_fam α q) ^ 2 * (729 * (1 + N_4a q) ^ 3) := by
      by_cases hg0 : g_fam α q = 0
      · simp [hg0]
      · have h2j := hactive_q α q hg0
        have hnn := hN4a_nn q
        have hcap1 : 1 + 4 * (2 : ℝ) ^ α.1.val ≤ 9 * (1 + N_4a q) := by
          dsimp [N_4a] at hnn ⊢
          linarith
        have hpow := pow_le_pow_left₀ (by positivity) hcap1 3
        have h729 : (9 * (1 + N_4a q)) ^ 3 = 729 * (1 + N_4a q) ^ 3 := by ring
        rw [h729] at hpow
        exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    have hsum_pt :
        (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          ((C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
            ((g_fam α q) ^ 2 * ‖w q‖ ^ 2))) ≤
          (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
            ((C_ins + C_trial * (729 * (1 + N_4a q) ^ 3)) * ‖w q‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun α _ => ?_
      calc (2 : ℝ) ^ α.1.val *
            ((C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
              ((g_fam α q) ^ 2 * ‖w q‖ ^ 2))
          = ((2 : ℝ) ^ α.1.val * ‖w q‖ ^ 2) *
              (C_ins * (g_fam α q) ^ 2 +
                C_trial * ((g_fam α q) ^ 2 * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3))) := by ring
        _ ≤ ((2 : ℝ) ^ α.1.val * ‖w q‖ ^ 2) *
              (C_ins * (g_fam α q) ^ 2 +
                C_trial * ((g_fam α q) ^ 2 * (729 * (1 + N_4a q) ^ 3))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcap_on_active α) hC_trial))
              (mul_nonneg (by positivity) (sq_nonneg _))
        _ = ((2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
              ((C_ins + C_trial * (729 * (1 + N_4a q) ^ 3)) * ‖w q‖ ^ 2) := by ring
    have h10 := hraw_sum_10_q q
    have hnn_N := hN4a_nn q
    have h1_le_3 : (1 : ℝ) ≤ (1 + N_4a q) ^ 3 := by
      have h1 : 1 ≤ 1 + N_4a q := by linarith
      have hpow := pow_le_pow_left₀ zero_le_one h1 3
      rwa [one_pow] at hpow
    refine hsum_pt.trans ?_
    calc (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) *
          ((C_ins + C_trial * (729 * (1 + N_4a q) ^ 3)) * ‖w q‖ ^ 2)
        ≤ (10 * (1 + N_4a q)) *
            ((C_ins * (1 + N_4a q) ^ 3 + C_trial * (729 * (1 + N_4a q) ^ 3)) * ‖w q‖ ^ 2) := by
          have hnn_1N : 0 ≤ 1 + N_4a q := by linarith
          have hnn_rhs : 0 ≤ ((C_ins + C_trial * (729 * (1 + N_4a q) ^ 3)) * ‖w q‖ ^ 2) :=
            mul_nonneg (add_nonneg hC_ins (mul_nonneg hC_trial
              (mul_nonneg (by norm_num) (pow_nonneg hnn_1N 3)))) (sq_nonneg ‖w q‖)
          refine mul_le_mul h10 ?_ hnn_rhs (mul_nonneg (by norm_num) hnn_1N)
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖w q‖)
          exact add_le_add (le_mul_of_one_le_right hC_ins h1_le_3) le_rfl
      _ = (10 * C_ins + 7290 * C_trial) * ((1 + N_4a q) ^ 4 * ‖w q‖ ^ 2) := by ring
  have hF_rest_int : Integrable (fun q => F_rest q * ‖w q‖ ^ 2) μ_n := by
    refine hw_sq_int.bdd_mul (c := B_F) hF_rest_meas.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    have hfb := hF_rest_bounds q
    rw [Real.norm_eq_abs, abs_of_nonneg hfb.1]
    exact hfb.2
  have hsum_osc :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        (C_osc * (4 * (2 : ℝ) ^ α.1.val) *
          ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
            ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n)) ≤
        (40 * C_osc) * (∫ q, (1 + N_4a q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) +
          (40 * C_osc * (24 * Real.pi * b_self)) * ‖w‖ ^ 2 +
          (120 * C_osc) * ∫ q, F_rest q * ‖w q‖ ^ 2 ∂μ_n := by
    have hF_rest_bdd (q : SectorConfig n) :
        Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) ≤
          Real.sqrt (3 * B_F + 24 * Real.pi * b_self) :=
      Real.sqrt_le_sqrt (by linarith [(hF_rest_bounds q).2])
    have hint_osc_α (α : ShellSelection.Index n) :
        Integrable (fun q => (2 : ℝ) ^ α.1.val *
          (C_osc * (4 * (2 : ℝ) ^ α.1.val) *
            (Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
              ((g_fam α q) ^ 2 * ‖w q‖ ^ 2)))) μ_n := by
      have hsqrt_meas :
          Measurable (fun q => Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self)) :=
        Real.continuous_sqrt.measurable.comp ((hF_rest_meas.const_mul 3).add measurable_const)
      refine (((integrable_gate_sq_slice (g_fam α) w).bdd_mul
        (c := Real.sqrt (3 * B_F + 24 * Real.pi * b_self))
        hsqrt_meas.aestronglyMeasurable
        (ae_of_all _ fun q => ?_)).const_mul _).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hF_rest_bdd q
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun α _ => hint_osc_α α]
    have hw_norm_eq : ‖w‖ ^ 2 = ∫ q, ‖w q‖ ^ 2 ∂μ_n := by
      have h := norm_sq_toLp (Lp.memLp w)
      rwa [Lp.toLp_coeFn] at h
    rw [hw_norm_eq]
    let g_maj (q : SectorConfig n) : ℝ :=
      (40 * C_osc) * ((1 + N_4a q) ^ 4 * ‖w q‖ ^ 2) +
        (40 * C_osc * (24 * Real.pi * b_self)) * ‖w q‖ ^ 2 +
        (120 * C_osc) * (F_rest q * ‖w q‖ ^ 2)
    have hgmaj_int : Integrable g_maj μ_n :=
      integrable_add_fn
        (integrable_add_fn (hcnt4_y_int.const_mul _) (hw_sq_int.const_mul _))
        (hF_rest_int.const_mul _)
    refine (integral_mono (integrable_finsetSum _ fun α _ => hint_osc_α α) hgmaj_int
      fun q => ?_).trans_eq ?_
    · dsimp only [g_maj]
      have hact_sq (α : ShellSelection.Index n) :
          (2 : ℝ) ^ α.1.val * (4 * (2 : ℝ) ^ α.1.val) * (g_fam α q) ^ 2 ≤
            8 * (1 + N_4a q) * ((2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) := by
        by_cases hg0 : g_fam α q = 0
        · simp [hg0]
        · have h2j : (2 : ℝ) ^ α.1.val ≤ 2 * (1 + N_4a q) := hactive_q α q hg0
          have hm := mul_le_mul_of_nonneg_right h2j
            (show 0 ≤ 4 * ((2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) by positivity)
          calc (2 : ℝ) ^ α.1.val * (4 * (2 : ℝ) ^ α.1.val) * (g_fam α q) ^ 2
              = (2 : ℝ) ^ α.1.val * (4 * ((2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2)) := by ring
            _ ≤ (2 * (1 + N_4a q)) * (4 * ((2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2)) := hm
            _ = 8 * (1 + N_4a q) * ((2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) := by ring
      have hsum_α_le :
          (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            (C_osc * (4 * (2 : ℝ) ^ α.1.val) *
              (Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                ((g_fam α q) ^ 2 * ‖w q‖ ^ 2)))) ≤
            C_osc * ‖w q‖ ^ 2 * Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
              (80 * (1 + N_4a q) ^ 2) := by
        calc (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
              (C_osc * (4 * (2 : ℝ) ^ α.1.val) *
                (Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                  ((g_fam α q) ^ 2 * ‖w q‖ ^ 2))))
            = C_osc * ‖w q‖ ^ 2 * Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                ∑ α : ShellSelection.Index n,
                  (2 : ℝ) ^ α.1.val * (4 * (2 : ℝ) ^ α.1.val) * (g_fam α q) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ C_osc * ‖w q‖ ^ 2 * Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                (8 * (1 + N_4a q) *
                  ∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val * (g_fam α q) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (mul_nonneg hC_osc (sq_nonneg _)) (Real.sqrt_nonneg _))
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun α _ => hact_sq α
          _ ≤ C_osc * ‖w q‖ ^ 2 * Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                (8 * (1 + N_4a q) * (10 * (1 + N_4a q))) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hraw_sum_10_q q)
                  (mul_nonneg (by norm_num) (by linarith [hN4a_nn q])))
                (mul_nonneg (mul_nonneg hC_osc (sq_nonneg _)) (Real.sqrt_nonneg _))
          _ = C_osc * ‖w q‖ ^ 2 * Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                (80 * (1 + N_4a q) ^ 2) := by ring
      refine hsum_α_le.trans ?_
      have hF_nn_q : 0 ≤ 3 * F_rest q + 24 * Real.pi * b_self := by
        have := (hF_rest_bounds q).1
        positivity
      have hsq_amgm := sq_nonneg
        (Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) - (1 + N_4a q) ^ 2)
      have hsq_sqrt : (Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self)) ^ 2 =
          3 * F_rest q + 24 * Real.pi * b_self := Real.sq_sqrt hF_nn_q
      have hprod_le :
          2 * (Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) * (1 + N_4a q) ^ 2) ≤
            (3 * F_rest q + 24 * Real.pi * b_self) + (1 + N_4a q) ^ 4 := by
        have hid : ((Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self)) ^ 2 +
              (1 + N_4a q) ^ 4) -
            2 * (Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) * (1 + N_4a q) ^ 2) =
            (Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) - (1 + N_4a q) ^ 2) ^ 2 := by
          ring
        rw [hsq_sqrt] at hid
        linarith only [hsq_amgm, hid]
      have hm := mul_le_mul_of_nonneg_left hprod_le
        (show 0 ≤ 40 * C_osc * ‖w q‖ ^ 2 by positivity)
      linarith only [hm]
    · dsimp only [g_maj]
      rw [integral_add (integrable_add_fn (hcnt4_y_int.const_mul _) (hw_sq_int.const_mul _))
          (hF_rest_int.const_mul _),
        integral_add (hcnt4_y_int.const_mul _) (hw_sq_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
  have hsum_α_all :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        (∑ i : Fin n, ∑ d : Fin 3,
          ∫ q, (radialCoreBall S y₀ (stripRadius lo a α.2)).indicator
            (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S (mult S (g_fam α) w_aux) i d q‖ ^ 2 ∂μ_n)) ≤
        4 * ((∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            ∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖F_w q‖) ∂μ_n) +
          (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            ∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) +
          (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            (3 * M_aux₁ ^ 2 *
              ∫ q, (g_fam α q) ^ 2 * ((1 + N_in q) * ‖w q‖ ^ 2) ∂μ_n)) +
          (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            ((C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
              ‖mult S (g_fam α) w‖ ^ 2)) +
          (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
            (C_osc * (4 * (2 : ℝ) ^ α.1.val) *
              ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n))) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun α _ =>
      mul_le_mul_of_nonneg_left (hα_bound α) (by positivity)).trans_eq ?_
    simp_rw [mul_left_comm ((2 : ℝ) ^ _) (4 : ℝ)]
    rw [← Finset.mul_sum]
    congr 1
    dsimp only [μ_n, N_in]
    simp only [mul_add, Finset.sum_add_distrib]
  have hsum_G_aux_le :
      (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
        ∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w_aux‖ ^ 2) ≤
        (∑ α : ShellSelection.Index n, (2 : ℝ) ^ α.1.val *
          ∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) :=
    Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hG_w_aux_le_w α i d)
      (by positivity)
  have hreal_le :
      (∫ q, ((1 + taggedCount U_a q) *
        ∑ i : Fin n, U_a.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S w_aux i d q‖ ^ 2) ∂μ_n) ≤
        K_cnt4_y * (∫ q, (1 + N_4a q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) +
          K_cnt4_c * (∫ q, (1 + N_in q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) +
          K_rhs * ‖F_w‖ ^ 2 +
          K_self * ‖w‖ ^ 2 +
          K_fld * ∫ q, F_rest q * ‖w q‖ ^ 2 ∂μ_n := by
    have hims_nn :
        0 ≤ (C_dims * ((C_cnt_grad + C_sh) / a ^ 2)) *
          ∫ q, (1 + N_4a q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n :=
      mul_nonneg (by positivity)
        (integral_nonneg fun q =>
          mul_nonneg (pow_nonneg (by linarith [hN4a_nn q]) 4) (sq_nonneg _))
    dsimp only [μ_n, U_a, N_4a, N_in, K_cnt4_y, K_cnt4_c, K_rhs, K_self, K_fld]
      at hprod_step hsum_α_all hsum_G_aux_le hsum_res hsum_ims hsum_daux hsum_mass hsum_osc
        hims_nn ⊢
    linarith only [hprod_step, hsum_α_all, hsum_G_aux_le,
      hsum_res, hsum_ims, hsum_daux, hsum_mass, hsum_osc, hims_nn]
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int (ae_of_all _ hlhs_nn)]
  have hnn1 : 0 ≤ K_cnt4_y * (∫ q, (1 + N_4a q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) :=
    mul_nonneg hK_cnt4_y (integral_nonneg fun q =>
      mul_nonneg (pow_nonneg (by linarith [hN4a_nn q]) 4) (sq_nonneg _))
  have hnn2 : 0 ≤ K_cnt4_c * (∫ q, (1 + N_in q) ^ 4 * ‖w q‖ ^ 2 ∂μ_n) :=
    mul_nonneg hK_cnt4_c (integral_nonneg fun q =>
      mul_nonneg (pow_nonneg (by linarith [hNin_nn q]) 4) (sq_nonneg _))
  have hnn3 : 0 ≤ K_rhs * ‖F_w‖ ^ 2 := mul_nonneg hK_rhs (sq_nonneg _)
  have hnn4 : 0 ≤ K_self * ‖w‖ ^ 2 := mul_nonneg hK_self (sq_nonneg _)
  have hnn5 : 0 ≤ K_fld * ∫ q, F_rest q * ‖w q‖ ^ 2 ∂μ_n :=
    mul_nonneg hK_fld (integral_nonneg fun q =>
      mul_nonneg (hF_rest_bounds q).1 (sq_nonneg _))
  have hfld_enn :
      ENNReal.ofReal (K_fld * ∫ q, F_rest q * ‖w q‖ ^ 2 ∂μ_n) =
        ENNReal.ofReal K_fld *
          ∫⁻ q, ENNReal.ofReal (‖w q‖ ^ 2) * ENNReal.ofReal (F_rest q) ∂μ_n := by
    rw [ENNReal.ofReal_mul hK_fld,
      ofReal_integral_eq_lintegral_ofReal hF_rest_int (ae_of_all _ fun q =>
        mul_nonneg (hF_rest_bounds q).1 (sq_nonneg _))]
    congr 1
    refine lintegral_congr fun q => ?_
    rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal hreal_le).trans_eq ?_
  dsimp only [N_4a, N_in]
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4) hnn5,
    ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4,
    ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3,
    ENNReal.ofReal_add hnn1 hnn2, hfld_enn]

private theorem collar_res_pair_le {S : Lattice} {n : ℕ}
    (g h_aux : Rep n) (h01 : ∀ q : SectorConfig n, 0 ≤ h_aux q ∧ h_aux q ≤ 1)
    (w F_w : SpaceSpinL2 S n) :
    (inner ℂ (mult S (g * h_aux) w) (mult S (g * h_aux) F_w)).re ≤
      ∫ q, (g q) ^ 2 * (‖w q‖ * ‖F_w q‖) ∂fermionConfigMeasure S n := by
  let μ_n := fermionConfigMeasure S n
  let ψ : Rep n := g * h_aux
  have hw_sq_int : Integrable (fun q => ‖w q‖ ^ 2) μ_n :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  have hFw_sq_int : Integrable (fun q => ‖F_w q‖ ^ 2) μ_n :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F_w)).1 (Lp.memLp F_w)
  rw [L2.inner_def]
  change RCLike.re (∫ q, inner ℂ ((mult S ψ w) q) ((mult S ψ F_w) q) ∂μ_n) ≤ _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) (mult S ψ w) (mult S ψ F_w))]
  have hwf_int : Integrable (fun q => ‖w q‖ * ‖F_w q‖) μ_n := by
    have h1 : Integrable (fun q => (1 / 2 : ℝ) * (‖w q‖ ^ 2 + ‖F_w q‖ ^ 2)) μ_n :=
      (integrable_add_fn hw_sq_int hFw_sq_int).const_mul (1 / 2)
    refine h1.mono'
      ((Lp.aestronglyMeasurable w).norm.mul (Lp.aestronglyMeasurable F_w).norm)
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hsq := sq_nonneg (‖w q‖ - ‖F_w q‖)
    have hid : (1 / 2 : ℝ) * (‖w q‖ ^ 2 + ‖F_w q‖ ^ 2) - ‖w q‖ * ‖F_w q‖ =
        (1 / 2 : ℝ) * (‖w q‖ - ‖F_w q‖) ^ 2 := by ring
    linarith only [hsq, hid]
  have hrhs_int : Integrable (fun q => (g q) ^ 2 * (‖w q‖ * ‖F_w q‖)) μ_n := by
    refine hwf_int.bdd_mul (c := ‖g‖ ^ 2)
      (g.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hc := g.norm_coe_le_norm q
    rw [Real.norm_eq_abs] at hc
    exact (sq_abs (g q)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc 2)
  refine integral_mono_ae
    (L2.integrable_inner (𝕜 := ℂ) (mult S ψ w) (mult S ψ F_w)).re hrhs_int ?_
  filter_upwards [mult_ae S ψ w, mult_ae S ψ F_w] with q hwq hFq
  change (inner ℂ ((mult S ψ w) q) ((mult S ψ F_w) q)).re ≤ _
  rw [hwq, hFq]
  have hle := (Complex.re_le_norm _).trans
    (norm_inner_le_norm ((ψ q : ℂ) * w q) ((ψ q : ℂ) * F_w q))
  refine hle.trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hq01 := h01 q
  have hψ_sq : |ψ q| ^ 2 ≤ (g q) ^ 2 := by
    change |g q * h_aux q| ^ 2 ≤ (g q) ^ 2
    rw [abs_mul, mul_pow, sq_abs, abs_of_nonneg hq01.1]
    have hh2 : (h_aux q) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ hq01.1 hq01.2 2
      simpa using this
    exact (mul_le_mul_of_nonneg_left hh2 (sq_nonneg _)).trans_eq (mul_one _)
  calc |ψ q| * ‖w q‖ * (|ψ q| * ‖F_w q‖)
      = |ψ q| ^ 2 * (‖w q‖ * ‖F_w q‖) := by ring
    _ ≤ (g q) ^ 2 * (‖w q‖ * ‖F_w q‖) :=
        mul_le_mul_of_nonneg_right hψ_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem collar_comm_split_le {S : Lattice} {n : ℕ} {c : Phys} {r_in M_aux₁ : ℝ}
    {g h_aux : Rep n} (G : Derivatives S g) (D_aux : Derivatives S h_aux)
    (h01 : ∀ q : SectorConfig n, 0 ≤ h_aux q ∧ h_aux q ≤ 1)
    (hDaux_sq_sum : ∀ q : SectorConfig n,
      (∑ i : Fin n, ∑ d : Fin 3, (D_aux.d i d q) ^ 2) ≤
        3 * M_aux₁ ^ 2 * (1 + taggedCount (radialCoreBall S c r_in) q))
    (w : SpaceSpinL2 S n) :
    (1 / 2 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((productJet G D_aux).d i d) w‖ ^ 2) ≤
      (∑ i : Fin n, ∑ d : Fin 3, ‖mult S (G.d i d) w‖ ^ 2) +
        3 * M_aux₁ ^ 2 *
          ∫ q, (g q) ^ 2 *
            ((1 + taggedCount (radialCoreBall S c r_in) q) * ‖w q‖ ^ 2)
            ∂fermionConfigMeasure S n := by
  let μ_n := fermionConfigMeasure S n
  let Dψ : Derivatives S (g * h_aux) := productJet G D_aux
  simp_rw [norm_sq_mult_eq]
  have hint_lhs : Integrable (fun q =>
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ d : Fin 3, (Dψ.d i d q) ^ 2 * ‖w q‖ ^ 2) μ_n :=
    (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun d _ => integrable_gate_sq_slice (Dψ.d i d) w).const_mul _
  have hint_G : Integrable (fun q =>
      ∑ i : Fin n, ∑ d : Fin 3, (G.d i d q) ^ 2 * ‖w q‖ ^ 2) μ_n :=
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun d _ => integrable_gate_sq_slice (G.d i d) w
  have hint_aux : Integrable (fun q =>
      3 * M_aux₁ ^ 2 *
        ((g q) ^ 2 *
          ((1 + taggedCount (radialCoreBall S c r_in) q) * ‖w q‖ ^ 2))) μ_n := by
    refine ((integrable_gate_sq_slice g w).bdd_mul (c := 1 + (n : ℝ))
      ((measurable_taggedCount (measurableSet_radialCoreBall S c r_in)).const_add
        1).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)).const_mul (3 * M_aux₁ ^ 2) |>.congr
      (ae_of_all _ fun q => by dsimp only; ring)
    have hnn : 0 ≤ 1 + taggedCount (radialCoreBall S c r_in) q := by
      linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S c r_in) q]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    linarith [LocalBudget.taggedCount_le_card (radialCoreBall S c r_in) q]
  have hlhs_eq :
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3, ∫ q, (Dψ.d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n) =
        ∫ q, (1 / 2 : ℝ) * ∑ i : Fin n, ∑ d : Fin 3, (Dψ.d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n := by
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun d _ => integrable_gate_sq_slice (Dψ.d i d) w]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    exact (integral_finsetSum _ fun d _ => integrable_gate_sq_slice (Dψ.d i d) w).symm
  have hrhs_eq :
      (∑ i : Fin n, ∑ d : Fin 3, ∫ q, (G.d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n) +
        3 * M_aux₁ ^ 2 *
          (∫ q, (g q) ^ 2 *
            ((1 + taggedCount (radialCoreBall S c r_in) q) * ‖w q‖ ^ 2) ∂μ_n) =
        ∫ q, ((∑ i : Fin n, ∑ d : Fin 3, (G.d i d q) ^ 2 * ‖w q‖ ^ 2) +
          3 * M_aux₁ ^ 2 *
            ((g q) ^ 2 *
              ((1 + taggedCount (radialCoreBall S c r_in) q) * ‖w q‖ ^ 2))) ∂μ_n := by
    rw [integral_add hint_G hint_aux, integral_const_mul,
      integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun d _ => integrable_gate_sq_slice (G.d i d) w]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_finsetSum _ fun d _ => integrable_gate_sq_slice (G.d i d) w).symm
  rw [hlhs_eq, hrhs_eq]
  refine integral_mono hint_lhs (integrable_add_fn hint_G hint_aux) fun q => ?_
  dsimp only
  have hq01 := h01 q
  have hh_sq : (h_aux q) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hq01.1 hq01.2 2
    simpa using this
  have hpt_id (i : Fin n) (d : Fin 3) :
      (1 / 2 : ℝ) * (Dψ.d i d q) ^ 2 ≤
        (G.d i d q) ^ 2 + (g q) ^ 2 * (D_aux.d i d q) ^ 2 := by
    change (1 / 2 : ℝ) * (G.d i d q * h_aux q + g q * D_aux.d i d q) ^ 2 ≤ _
    have hsq := sq_nonneg (G.d i d q * h_aux q - g q * D_aux.d i d q)
    have hid : ((G.d i d q * h_aux q) ^ 2 + (g q * D_aux.d i d q) ^ 2) -
        (1 / 2 : ℝ) * (G.d i d q * h_aux q + g q * D_aux.d i d q) ^ 2 =
        (1 / 2 : ℝ) * (G.d i d q * h_aux q - g q * D_aux.d i d q) ^ 2 := by
      ring
    have h1 : (1 / 2 : ℝ) * (G.d i d q * h_aux q + g q * D_aux.d i d q) ^ 2 ≤
        (G.d i d q) ^ 2 * (h_aux q) ^ 2 + (g q) ^ 2 * (D_aux.d i d q) ^ 2 := by
      have hm1 : (G.d i d q * h_aux q) ^ 2 = (G.d i d q) ^ 2 * (h_aux q) ^ 2 := by ring
      have hm2 : (g q * D_aux.d i d q) ^ 2 = (g q) ^ 2 * (D_aux.d i d q) ^ 2 := by ring
      rw [← hm1, ← hm2]
      linarith only [hsq, hid]
    exact h1.trans (add_le_add
      ((mul_le_mul_of_nonneg_left hh_sq (sq_nonneg _)).trans_eq (mul_one _)) le_rfl)
  calc (1 / 2 : ℝ) * ∑ i : Fin n, ∑ d : Fin 3, (Dψ.d i d q) ^ 2 * ‖w q‖ ^ 2
      = ∑ i : Fin n, ∑ d : Fin 3, ((1 / 2 : ℝ) * (Dψ.d i d q) ^ 2) * ‖w q‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
    _ ≤ ∑ i : Fin n, ∑ d : Fin 3,
          ((G.d i d q) ^ 2 + (g q) ^ 2 * (D_aux.d i d q) ^ 2) * ‖w q‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ =>
          mul_le_mul_of_nonneg_right (hpt_id i d) (sq_nonneg _)
    _ = (∑ i : Fin n, ∑ d : Fin 3, (G.d i d q) ^ 2 * ‖w q‖ ^ 2) +
          ((g q) ^ 2 * ‖w q‖ ^ 2) *
            (∑ i : Fin n, ∑ d : Fin 3, (D_aux.d i d q) ^ 2) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (∑ i : Fin n, ∑ d : Fin 3, (G.d i d q) ^ 2 * ‖w q‖ ^ 2) +
          ((g q) ^ 2 * ‖w q‖ ^ 2) *
            (3 * M_aux₁ ^ 2 * (1 + taggedCount (radialCoreBall S c r_in) q)) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hDaux_sq_sum q)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = (∑ i : Fin n, ∑ d : Fin 3, (G.d i d q) ^ 2 * ‖w q‖ ^ 2) +
          3 * M_aux₁ ^ 2 *
            ((g q) ^ 2 *
              ((1 + taggedCount (radialCoreBall S c r_in) q) * ‖w q‖ ^ 2)) := by ring

private theorem collar_reinsertion_field_int_le {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    {b_self B_F : ℝ}
    (F_loc : SectorConfig N → ℝ) (F_rest : SectorConfig n → ℝ)
    (hF_meas : Measurable F_loc) (hF_rest_meas : Measurable F_rest)
    (hF_loc_le : ∀ x : SectorConfig N, F_loc x ≤ B_F)
    (hF_rest_le : ∀ q : SectorConfig n, F_rest q ≤ B_F)
    (hF_loc_le_rest : ∀ x : SectorConfig (n + 1),
      F_loc (x ∘ Fin.cast hN) ≤ 3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self)
    (f₀ : Lp ℂ 2 (spaceSpinMeasure S)) (hf₀_norm : ‖f₀‖ = 1)
    (g : Rep n) (w w_aux : SpaceSpinL2 S n)
    (hw_aux_sq_le_ae : ∀ᵐ q ∂fermionConfigMeasure S n, ‖w_aux q‖ ^ 2 ≤ ‖w q‖ ^ 2) :
    (∫ x, Real.sqrt (F_loc (x ∘ Fin.cast hN)) *
        ‖(insertMode S n f₀ (mult S g w_aux)) x‖ ^ 2
      ∂fermionConfigMeasure S (n + 1)) ≤
      ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
        ((g q) ^ 2 * ‖w q‖ ^ 2) ∂fermionConfigMeasure S n := by
  let μ_n := fermionConfigMeasure S n
  let μ₁ := spaceSpinMeasure S
  let u_α := mult S g w_aux
  have hd_pres := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) 0
  have hf0_sq_eq1 : (∫ p₁, ‖f₀ p₁‖ ^ 2 ∂μ₁) = 1 := by
    have h := norm_sq_toLp (Lp.memLp f₀)
    rw [Lp.toLp_coeFn, hf₀_norm, one_pow] at h
    exact h.symm
  have hF_rest_bdd (q : SectorConfig n) :
      Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) ≤
        Real.sqrt (3 * B_F + 24 * Real.pi * b_self) :=
    Real.sqrt_le_sqrt (by linarith [hF_rest_le q])
  have hsqrt_meas :
      Measurable (fun q => Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self)) :=
    Real.continuous_sqrt.measurable.comp ((hF_rest_meas.const_mul 3).add measurable_const)
  have hrhs_w_aux_int : Integrable
      (fun q => Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
        ((g q) ^ 2 * ‖w_aux q‖ ^ 2)) μ_n := by
    refine (integrable_gate_sq_slice g w_aux).bdd_mul
      (c := Real.sqrt (3 * B_F + 24 * Real.pi * b_self))
      hsqrt_meas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hF_rest_bdd q
  have hrhs_w_int : Integrable
      (fun q => Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
        ((g q) ^ 2 * ‖w q‖ ^ 2)) μ_n := by
    refine (integrable_gate_sq_slice g w).bdd_mul
      (c := Real.sqrt (3 * B_F + 24 * Real.pi * b_self))
      hsqrt_meas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hF_rest_bdd q
  have hprod_eq :
      (∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
        ((g q) ^ 2 * ‖w_aux q‖ ^ 2) ∂μ_n) =
      ∫ x, Real.sqrt (3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self) *
        ‖(insertMode S n f₀ u_α) x‖ ^ 2 ∂fermionConfigMeasure S (n + 1) := by
    calc (∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
          ((g q) ^ 2 * ‖w_aux q‖ ^ 2) ∂μ_n)
        = (∫ p₁, ‖f₀ p₁‖ ^ 2 ∂μ₁) *
            (∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
              ((g q) ^ 2 * ‖w_aux q‖ ^ 2) ∂μ_n) := by
          rw [hf0_sq_eq1, one_mul]
      _ = ∫ p, ‖f₀ p.1‖ ^ 2 * (Real.sqrt (3 * F_rest p.2 + 24 * Real.pi * b_self) *
            ((g p.2) ^ 2 * ‖w_aux p.2‖ ^ 2)) ∂(μ₁.prod μ_n) :=
          (integral_prod_mul _ _).symm
      _ = ∫ x, ‖f₀ (x 0)‖ ^ 2 *
            (Real.sqrt (3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self) *
              ((g (x ∘ Fin.succ)) ^ 2 * ‖w_aux (x ∘ Fin.succ)‖ ^ 2))
            ∂fermionConfigMeasure S (n + 1) :=
          (hd_pres.integral_comp' (fun p : (Cell × Fin 2) × SectorConfig n =>
            ‖f₀ p.1‖ ^ 2 * (Real.sqrt (3 * F_rest p.2 + 24 * Real.pi * b_self) *
              ((g p.2) ^ 2 * ‖w_aux p.2‖ ^ 2)))).symm
      _ = ∫ x, Real.sqrt (3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self) *
            ‖(insertMode S n f₀ u_α) x‖ ^ 2 ∂fermionConfigMeasure S (n + 1) := by
          refine integral_congr_ae ?_
          have htail : QuasiMeasurePreserving (fun x : SectorConfig (n + 1) => x ∘ Fin.succ)
              (fermionConfigMeasure S (n + 1)) μ_n :=
            Measure.quasiMeasurePreserving_snd.comp hd_pres.quasiMeasurePreserving
          filter_upwards [insertMode_ae S f₀ u_α,
            htail.ae (mult_ae S g w_aux)] with x hx huq
          have huq' : u_α (x ∘ Fin.succ) =
              (g (x ∘ Fin.succ) : ℂ) * w_aux (x ∘ Fin.succ) := huq
          rw [hx, huq', norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs]
          ring
  have hΨ_sq_int : Integrable (fun x => ‖(insertMode S n f₀ u_α) x‖ ^ 2)
      (fermionConfigMeasure S (n + 1)) :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (insertMode S n f₀ u_α))).1
      (Lp.memLp (insertMode S n f₀ u_α))
  have hlhs_int : Integrable
      (fun x => Real.sqrt (F_loc (x ∘ Fin.cast hN)) * ‖(insertMode S n f₀ u_α) x‖ ^ 2)
      (fermionConfigMeasure S (n + 1)) := by
    have hsm : Measurable (fun x : SectorConfig (n + 1) =>
        Real.sqrt (F_loc (x ∘ Fin.cast hN))) :=
      Real.continuous_sqrt.measurable.comp
        (hF_meas.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))
    refine hΨ_sq_int.bdd_mul (c := Real.sqrt B_F) hsm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hF_loc_le _)
  have hrhs_x_int : Integrable
      (fun x => Real.sqrt (3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self) *
        ‖(insertMode S n f₀ u_α) x‖ ^ 2)
      (fermionConfigMeasure S (n + 1)) := by
    have hsm : Measurable (fun x : SectorConfig (n + 1) =>
        Real.sqrt (3 * F_rest (x ∘ Fin.succ) + 24 * Real.pi * b_self)) :=
      Real.continuous_sqrt.measurable.comp
        (((hF_rest_meas.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)).const_mul
          3).add measurable_const)
    refine hΨ_sq_int.bdd_mul (c := Real.sqrt (3 * B_F + 24 * Real.pi * b_self))
      hsm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hF_rest_bdd _
  have hstep1 :
      (∫ x, Real.sqrt (F_loc (x ∘ Fin.cast hN)) * ‖(insertMode S n f₀ u_α) x‖ ^ 2
        ∂fermionConfigMeasure S (n + 1)) ≤
      ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
        ((g q) ^ 2 * ‖w_aux q‖ ^ 2) ∂μ_n := by
    rw [hprod_eq]
    exact integral_mono hlhs_int hrhs_x_int fun x =>
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hF_loc_le_rest x)) (sq_nonneg _)
  refine hstep1.trans (integral_mono_ae hrhs_w_aux_int hrhs_w_int ?_)
  filter_upwards [hw_aux_sq_le_ae] with q hq
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (Real.sqrt_nonneg _)

/-- **Non-circular fixed-patch `(1 + N_a)`-weighted kinetic bound on `(h_aux • u)`:**
for any auxiliary gap mask `(h_aux, D_aux)` satisfying `CollarMaskData S c r_a r_in M_aux₁ M_aux₂`
with `a ≤ r_eq < r_a < r_in ≤ 8 * a`, combining `slice_graph_of_localHoleWeakEquation` on
`ψ_α = g_fam α * h_aux` (which involves `F_rhs` directly with **zero `∇ u` commutator**) with
empty-hole packet reinsertion into `radialCoreBall S c a` bounds the `(1 + N_a)`-weighted slice
gradient energy of `mult S h_aux (columnSlice u k σ)` uniformly across all patch centres `y₀`. -/
theorem collar_patch_weighted_kinetic_le {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {δ r_η a r_a r_in M_aux₁ M_aux₂ : ℝ}
    (hη : GreenSmear r_η η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2 * r_η ≤ δ) (ha : 0 < a) (hra : 4 * r_η ≤ a)
    (ha_ra : a ≤ r_a) (hra_rin : r_a ≤ r_in)
    (hM_aux₁ : 0 ≤ M_aux₁)
    (C_mass C_rhs C_fld C_cnt4 : ℝ)
    (_hC_mass : 0 ≤ C_mass) (_hC_rhs : 0 ≤ C_rhs) (hC_fld : 0 ≤ C_fld) (hC_cnt4 : 0 ≤ C_cnt4) :
    ∃ C_pkin : ℝ, 0 ≤ C_pkin ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c y₀ : Phys) {r_eq : ℝ},
        r_eq < r_a →
        ChartFits (Λ.supercell l hl) (8 * a) →
        ∀ (h_aux : Rep (spectators M l)) (D_aux : Derivatives (Λ.supercell l hl) h_aux),
          CollarMaskData (Λ.supercell l hl) c r_a r_in M_aux₁ M_aux₂ h_aux D_aux →
          ∀ (u F_rhs : ColumnSpace (Λ.supercell l hl) (spectators M l)),
            SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c) u →
            LocalHoleWeakEquation E c r_eq u F_rhs →
            ‖u‖ ≤ C_mass →
            ‖F_rhs‖ ≤ C_rhs →
            (∀ v₀ : Phys,
              (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall v₀ a)
                    (smearChart (Λ.supercell l hl) E.cell.green η (chargeList M hl x)
                      (toCoord (Λ.supercell l hl) c)))
                  ∂jetTagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
                    (cellPoint (Λ.supercell l hl) c) u) ≤
                ENNReal.ofReal C_fld) →
            (∀ y' : Phys,
              (∫ w, ((1 + taggedCount (radialCoreBall (Λ.supercell l hl) y' a) w.2.2 : ℝ) ^ 4) *
                  ‖u w‖ ^ 2
                ∂columnMeasure (Λ.supercell l hl) (spectators M l)) ≤ C_cnt4) →
            (∑' k : ℕ, ∑ σ : Fin 2,
              ∫⁻ q, ENNReal.ofReal
                  ((1 + taggedCount (radialCoreBall (Λ.supercell l hl) y₀ a) q) *
                    ∑ i : Fin (spectators M l),
                      (radialCoreBall (Λ.supercell l hl) y₀ a).indicator (fun _ => (1 : ℝ)) (q i).1 *
                      ∑ d : Fin 3,
                        ‖hardySectorGradient (Λ.supercell l hl)
                          (mult (Λ.supercell l hl) h_aux (columnSlice u k σ)) i d q‖ ^ 2)
                ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) ≤
              ENNReal.ofReal C_pkin := by
  classical
  let _ := M.fintypeSite
  have hr_in_nn : 0 ≤ r_in := le_trans (le_trans ha.le ha_ra) hra_rin
  obtain ⟨C_trial, C_osc, hC_trial, hC_osc, htrial⟩ :=
    ket_insideKinetic_le_excess M η hη hδ hsep hrδ ha hra
  obtain ⟨A_pkt, ψ_pkt, _, C_ins, hC_ins, hA_closed, hA_sub, hψ_sm, hψ_rad,
    hψ_supp, hψ_unit, _, _, hpkt_bound⟩ := exists_holePacket_profile M ha
  obtain ⟨b_self, hb_self, hshort_data⟩ := short_kernel_uniform_data Λ η hη hδ hsep hrδ
    (show 4 * r_η < 4 * r_η + 1 by linarith) newtonEnclosedMassLaw euclidean_newton_poisson
    (green_off_pole_of_weyl harmonicWeylLaw euclidean_newton_poisson)
  obtain ⟨B_nuc, hB_nuc, hBnuc_bound⟩ := ground_nuclear_field_bound M η
  obtain ⟨C_cnt_grad, C_sh, C_dims, hC_cnt_grad, hC_sh, hC_dims, hraw_fam⟩ :=
    exists_rawGate_family_bounds
  let K_cnt4_y : ℝ :=
    64 * (5 + 10 * C_ins + 7290 * C_trial + 40 * C_osc +
      15 * M_aux₁ ^ 2 +
      2 * C_dims * ((C_cnt_grad + C_sh) / a ^ 2))
  let K_cnt4_c : ℝ := 64 * (15 * M_aux₁ ^ 2)
  let K_rhs : ℝ := 320
  let K_self : ℝ := 64 * (40 * C_osc * (24 * Real.pi * b_self))
  let K_fld : ℝ := 64 * (120 * C_osc)
  let C_pkin : ℝ :=
    K_cnt4_y * ((polyGridConst (a / 2) (4 * a)) ^ 5 * C_cnt4) +
      K_cnt4_c * ((polyGridConst (a / 2) r_in) ^ 5 * C_cnt4) +
      K_rhs * C_rhs ^ 2 +
      K_self * C_mass ^ 2 +
      K_fld * (4913 * C_fld)
  have hK_cnt4_y : 0 ≤ K_cnt4_y := by dsimp [K_cnt4_y]; positivity
  have hK_cnt4_c : 0 ≤ K_cnt4_c := by dsimp [K_cnt4_c]; positivity
  have hK_rhs : 0 ≤ K_rhs := by dsimp [K_rhs]; positivity
  have hK_self : 0 ≤ K_self := by dsimp [K_self]; positivity
  have hK_fld : 0 ≤ K_fld := by dsimp [K_fld]; positivity
  have hpg_4a : 0 ≤ polyGridConst (a / 2) (4 * a) := polyGridConst_nonneg (half_pos ha) (4 * a)
  have hpg_in : 0 ≤ polyGridConst (a / 2) r_in := polyGridConst_nonneg (half_pos ha) r_in
  have hC_pkin_nn : 0 ≤ C_pkin :=
    add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg
            (mul_nonneg hK_cnt4_y (mul_nonneg (pow_nonneg hpg_4a 5) hC_cnt4))
            (mul_nonneg hK_cnt4_c (mul_nonneg (pow_nonneg hpg_in 5) hC_cnt4)))
          (mul_nonneg hK_rhs (sq_nonneg C_rhs)))
        (mul_nonneg hK_self (sq_nonneg C_mass)))
      (mul_nonneg hK_fld (mul_nonneg (by norm_num) hC_fld))
  refine ⟨C_pkin, hC_pkin_nn, ?_⟩
  intro l hl E c y₀ r_eq hr_eq_ra hfit h_aux D_aux haux_data u F_rhs
    hu_dom heq hu_norm hF_norm hu_fld hu_cnt4
  let S := Λ.supercell l hl
  let n := spectators M l
  let N := M.q * l ^ 3
  have hN : N = n + 1 := particles_succ M hl
  let z₀ : Cell := cellPoint S c
  let μ_n := fermionConfigMeasure S n
  let U_a : Set Cell := radialCoreBall S y₀ a
  have hUa_meas : MeasurableSet U_a := measurableSet_radialCoreBall S y₀ a
  have h16a : 16 * a < greenInjectivityRadius S := greenInjectivityRadius_gt_of_chartFits hfit
  have h4a_inj : 4 * a < greenInjectivityRadius S := by linarith
  have ha32_inj : a / 32 < greenInjectivityRadius S := by linarith
  obtain ⟨f₀, Hf₀, hf₀_rad, hf₀_norm, hf₀_core, hKf₀_core, hf₀_kin⟩ :=
    shellPacket_of_profile (show 0 < a / 32 by positivity) hA_closed hA_sub hψ_sm hψ_rad
      hψ_supp hψ_unit S ha32_inj 0 z₀
  let C_core : Set (Cell × Fin 2) := shellPacketCore S z₀ 0 A_pkt
  have hC_sub : ∀ p ∈ C_core, p.1 ∈ radialCoreBall S c (a / 32) :=
    fun _ hp => shellPacketCore_subset_radialCoreBall hA_sub hp
  obtain ⟨lo, hlo1, hlo2, hno_pkt_band⟩ := exists_packet_avoiding_collar_interval ha hfit c y₀
  obtain ⟨g_fam, G_fam, hsym_fam, hcollar_fam, hcap_fam, hraw_lower_q, hraw_sum_10_q,
    hims_q, hactive_q⟩ := hraw_fam S n ha hlo1 hlo2 h4a_inj y₀
  let F_loc : SectorConfig N → ℝ := fun x =>
    WardShell.fieldEnergy (closedBall (0 : Phys) (4 * a))
      (smearChart S E.cell.green η (chargeList M hl x) (toCoord S y₀))
  let F_rest (q : SectorConfig n) : ℝ :=
    WardShell.fieldEnergy (closedBall (0 : Phys) (4 * a))
      (smearChart S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) (toCoord S y₀))
  let B_F : ℝ :=
    2 * B_nuc ^ 2 * volume.real (closedBall (0 : Phys) (4 * a)) +
      2 * ((N : ℝ) ^ 2 * (4 * Real.pi * b_self))
  have hK0_le : symmetricSmearPair S E.cell.green η 0 ≤ b_self :=
    (hshort_data l hl E.cell.green E.cell.green_eq).1
  obtain ⟨hBF_nn, hF_meas, hF_rest_meas, hF_bounds, hF_perm, hF_loc_le_rest⟩ :=
    fieldEnergy_chargeList_properties M η hl E ha hb_self hfit
      (hBnuc_bound l hl E.cell.green E.cell.green_eq) hK0_le c y₀
  -- Pointwise bound on `∑ i, ∑ d, (D_aux.d i d q) ^ 2` by `3 * M_aux₁ ^ 2 * (1 + N_{r_in} q)`
  have hDaux_sq_sum (q : SectorConfig n) :
      (∑ i : Fin n, ∑ d : Fin 3, (D_aux.d i d q) ^ 2) ≤
        3 * M_aux₁ ^ 2 * (1 + taggedCount (radialCoreBall S c r_in) q) := by
    have hi (i : Fin n) (d : Fin 3) :
        (D_aux.d i d q) ^ 2 ≤
          M_aux₁ ^ 2 * (radialCoreBall S c r_in).indicator (fun _ => (1 : ℝ)) (q i).1 := by
      have hle := haux_data.d_le i d q
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [sq_abs] at hsq
      refine hsq.trans_eq ?_
      by_cases hmem : (q i).1 ∈ radialCoreBall S c r_in
      · rw [indicator_of_mem hmem, mul_one, mul_one]
      · rw [indicator_of_notMem hmem, mul_zero, zero_pow two_ne_zero, mul_zero]
    calc (∑ i : Fin n, ∑ d : Fin 3, (D_aux.d i d q) ^ 2)
        ≤ ∑ i : Fin n, ∑ _d : Fin 3,
            M_aux₁ ^ 2 * (radialCoreBall S c r_in).indicator (fun _ => (1 : ℝ)) (q i).1 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hi i d
      _ = 3 * M_aux₁ ^ 2 *
            (∑ i : Fin n, (radialCoreBall S c r_in).indicator (fun _ => (1 : ℝ)) (q i).1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
      _ = 3 * M_aux₁ ^ 2 * taggedCount (radialCoreBall S c r_in) q := by
          rw [LocalBudget.taggedCount_eq_sum]
      _ ≤ 3 * M_aux₁ ^ 2 * (1 + taggedCount (radialCoreBall S c r_in) q) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Slice-by-slice weighted gradient bound on `w_aux = mult S h_aux w`
  have hslice_bound (k_lvl : ℕ) (σ : Fin 2) :
      let w := columnSlice u k_lvl σ
      let F_w := columnSlice F_rhs k_lvl σ
      let w_aux := mult S h_aux w
      (∫⁻ q, ENNReal.ofReal
          ((1 + taggedCount U_a q) *
            ∑ i : Fin n, U_a.indicator (fun _ => (1 : ℝ)) (q i).1 *
              ∑ d : Fin 3, ‖hardySectorGradient S w_aux i d q‖ ^ 2) ∂μ_n) ≤
        ENNReal.ofReal (K_cnt4_y *
          ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * a)) q) ^ 4) * ‖w q‖ ^ 2 ∂μ_n) +
        ENNReal.ofReal (K_cnt4_c *
          ∫ q, ((1 + taggedCount (radialCoreBall S c r_in) q) ^ 4) * ‖w q‖ ^ 2 ∂μ_n) +
        ENNReal.ofReal (K_rhs * ‖F_w‖ ^ 2) +
        ENNReal.ofReal (K_self * ‖w‖ ^ 2) +
        ENNReal.ofReal K_fld *
          ∫⁻ q, ENNReal.ofReal (‖w q‖ ^ 2) * ENNReal.ofReal (F_rest q) ∂μ_n := by
    intro w F_w w_aux
    have hwF : w ∈ FermionSpace S n := hu_dom.fermion k_lvl σ
    have hw_auxF : w_aux ∈ FermionSpace S n :=
      mult_mem_fermion h_aux haux_data.symm hwF
    obtain ⟨hw_aux2, _, _, _⟩ :=
      slice_graph_of_localHoleWeakEquation hη hδ hsep hrδ ha hra E hfit hr_eq_ra hu_dom heq
        h_aux D_aux haux_data.zero_of_inside k_lvl σ
    have hw_sq_int : Integrable (fun q => ‖w q‖ ^ 2) μ_n :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
    have hFw_sq_int : Integrable (fun q => ‖F_w q‖ ^ 2) μ_n :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F_w)).1 (Lp.memLp F_w)
    have hcnt4_y_int : Integrable
        (fun q => ((1 + taggedCount (radialCoreBall S y₀ (4 * a)) q) ^ 4) * ‖w q‖ ^ 2) μ_n := by
      refine hw_sq_int.bdd_mul (c := (1 + (n : ℝ)) ^ 4)
        (((measurable_taggedCount (measurableSet_radialCoreBall S y₀ (4 * a))).const_add 1).pow_const
          4).aestronglyMeasurable (ae_of_all _ fun q => ?_)
      have hnn : 0 ≤ 1 + taggedCount (radialCoreBall S y₀ (4 * a)) q := by
        linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ (4 * a)) q]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 4)]
      exact pow_le_pow_left₀ hnn
        (by linarith [LocalBudget.taggedCount_le_card (radialCoreBall S y₀ (4 * a)) q]) 4
    have hcnt4_c_int : Integrable
        (fun q => ((1 + taggedCount (radialCoreBall S c r_in) q) ^ 4) * ‖w q‖ ^ 2) μ_n := by
      refine hw_sq_int.bdd_mul (c := (1 + (n : ℝ)) ^ 4)
        (((measurable_taggedCount (measurableSet_radialCoreBall S c r_in)).const_add 1).pow_const
          4).aestronglyMeasurable (ae_of_all _ fun q => ?_)
      have hnn : 0 ≤ 1 + taggedCount (radialCoreBall S c r_in) q := by
        linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S c r_in) q]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 4)]
      exact pow_le_pow_left₀ hnn
        (by linarith [LocalBudget.taggedCount_le_card (radialCoreBall S c r_in) q]) 4
    have hw_aux_sq_le_ae : ∀ᵐ q ∂μ_n, ‖w_aux q‖ ^ 2 ≤ ‖w q‖ ^ 2 := by
      filter_upwards [mult_ae S h_aux w] with q hq
      change ‖(mult S h_aux w) q‖ ^ 2 ≤ ‖w q‖ ^ 2
      rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have h01 := haux_data.mem_Icc q
      have hsq1 : (h_aux q) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ h01.1 h01.2 2
        simpa using this
      exact (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)).trans_eq (one_mul _)
    -- Per-selector `α` reinsertion + local weak equation on `ψ_α = g_fam α * h_aux`
    have hα_bound (α : ShellSelection.Index n) :
        let u_α := mult S (g_fam α) w_aux
        let U_α := radialCoreBall S y₀ (stripRadius lo a α.2)
        (∑ i : Fin n, ∑ d : Fin 3,
          ∫ q, U_α.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ‖hardySectorGradient S u_α i d q‖ ^ 2 ∂μ_n) ≤
          4 * ((∫ q, (g_fam α q) ^ 2 * (‖w q‖ * ‖F_w q‖) ∂μ_n) +
            (∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((G_fam α).d i d) w‖ ^ 2) +
            3 * M_aux₁ ^ 2 *
              (∫ q, (g_fam α q) ^ 2 *
                ((1 + taggedCount (radialCoreBall S c r_in) q) * ‖w q‖ ^ 2) ∂μ_n) +
            (C_ins + C_trial * ((1 + 4 * (2 : ℝ) ^ α.1.val) ^ 3)) *
              ‖mult S (g_fam α) w‖ ^ 2 +
            C_osc * (4 * (2 : ℝ) ^ α.1.val) *
              ∫ q, Real.sqrt (3 * F_rest q + 24 * Real.pi * b_self) *
                ((g_fam α q) ^ 2 * ‖w q‖ ^ 2) ∂μ_n) := by
      intro u_α U_α
      let ψ_α : Rep n := g_fam α * h_aux
      let Dψ_α : Derivatives S ψ_α := productJet (G_fam α) D_aux
      have hψ_α_supp : ∀ q : SectorConfig n,
          taggedCount (radialCoreBall S c r_a) q ≠ 0 → ψ_α q = 0 := by
        intro q hcnt
        change g_fam α q * h_aux q = 0
        rw [haux_data.zero_of_inside q hcnt, mul_zero]
      have hu_α_eq : u_α = mult S ψ_α w := mult_mul S (g_fam α) h_aux w
      obtain ⟨hψ_α2, _, hU_hole_int', hres_id'⟩ :=
        slice_graph_of_localHoleWeakEquation hη hδ hsep hrδ ha hra E hfit hr_eq_ra hu_dom heq
          ψ_α Dψ_α hψ_α_supp k_lvl σ
      have hu_α2 : sectorMemH2 S u_α := by
        rw [hu_α_eq]
        exact hψ_α2
      have hU_hole_int :
          Integrable (fun q => (jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) *
            ‖u_α q‖ ^ 2) μ_n := by
        rw [hu_α_eq]
        exact hU_hole_int'
      have hres_id :
          (sectorKin S u_α u_α).re +
              (∫ q, (jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) * ‖u_α q‖ ^ 2
                ∂μ_n) =
            (inner ℂ (mult S ψ_α w) (mult S ψ_α F_w)).re +
              (1 / 2 : ℝ) * ∑ i : Fin n, ∑ d : Fin 3, ‖mult S (Dψ_α.d i d) w‖ ^ 2 := by
        simpa only [hu_α_eq] using hres_id'
      have hu_αF : u_α ∈ FermionSpace S n :=
        mult_mem_fermion (g_fam α) (hsym_fam α) hw_auxF
      have hu_α_hole : ∀ᵐ q ∂μ_n, u_α q ≠ 0 → taggedCount (radialCoreBall S c a) q = 0 := by
        filter_upwards [mult_ae S ψ_α w] with q hq hne
        have hψ_ne : ψ_α q ≠ 0 := by
          intro h0
          apply hne
          rw [hu_α_eq]
          rw [hq, h0, Complex.ofReal_zero, zero_mul]
        have hcnt_ra : taggedCount (radialCoreBall S c r_a) q = 0 := by
          by_contra hcnt_ne
          exact hψ_ne (hψ_α_supp q hcnt_ne)
        have hsub : radialCoreBall S c a ⊆ radialCoreBall S c r_a :=
          radialCoreBall_mono S (by simp; linarith)
        have hle : taggedCount (radialCoreBall S c a) q ≤ taggedCount (radialCoreBall S c r_a) q := by
          rw [LocalBudget.taggedCount_eq_sum, LocalBudget.taggedCount_eq_sum]
          exact Finset.sum_le_sum fun i _ =>
            indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) (q i).1
        exact le_antisymm (hle.trans_eq hcnt_ra)
          (LocalBudget.taggedCount_nonneg (radialCoreBall S c a) q)
      let t_α := stripRadius lo a α.2
      let width_α := stripWidth a (ShellSelection.shellCount α.1.val)
      have hbounds_α := stripRadius_bounds ha hlo1 hlo2 α.2
      have hw_α_pos : 0 < width_α := stripWidth_pos ha (ShellSelection.shellCount_pos α.1.val)
      have hℓ_pos : 0 < width_α / 2 := half_pos hw_α_pos
      have hu_α_collar : ∀ᵐ q ∂μ_n, ∀ (r : Fin n) (pos : Phys),
          S.lift id pos = (q r).1 → |‖pos - y₀‖ - t_α| ≤ width_α / 2 → u_α q = 0 := by
        filter_upwards [mult_ae S (g_fam α) w_aux] with q huq r pos hlift hcol
        change (mult S (g_fam α) w_aux) q = 0
        rw [huq, hcollar_fam α q r pos hlift hcol, Complex.ofReal_zero, zero_mul]
      let K_cap_α : ℝ := 4 * (2 : ℝ) ^ α.1.val
      have hu_α_cap : ∀ᵐ q ∂μ_n, u_α q ≠ 0 → taggedCount U_α q + 1 ≤ K_cap_α := by
        filter_upwards [mult_ae S (g_fam α) w_aux] with q huq hne
        refine hcap_fam α q fun hg0 => hne ?_
        change (mult S (g_fam α) w_aux) q = 0
        rw [huq, hg0, Complex.ofReal_zero, zero_mul]
      have hno_pkt_α : ∀ pos ∈ closedBall y₀ (3 * a),
          cellPoint S pos ∈ radialCoreBall S c (a / 32) → ¬ |‖pos - y₀‖ - t_α| ≤ width_α / 2 := by
        intro pos hpos3 hpkt hcol
        apply hno_pkt_band pos hpos3 hpkt
        obtain ⟨hc1, hc2⟩ := abs_le.mp hcol
        constructor <;> linarith [hbounds_α.2.2.2.2, hbounds_α.2.1, hw_α_pos]
      obtain ⟨hΨ_α, _⟩ := insertMode_graph S f₀ Hf₀ u_α hu_α2
      have hmY := memLp_coulomb_cast_mul E.cell.green_eq (insertMode S n f₀ u_α) hΨ_α
      let Y : SpaceSpinL2 S (n + 1) := hmY.toLp _
      have hpack_α := hpkt_bound l hl E.cell.green_eq z₀ hf₀_rad Hf₀ hf₀_kin u_α hu_α2 Y hmY.coeFn_toLp
      have hket_inst : ∀ Φ : SpaceSpinL2 S N,
          Φ ∈ FermionSpace S N → sectorMemH1 S Φ →
          (∀ᵐ x ∂fermionConfigMeasure S N, ∀ (p : Fin N) (pos : Phys),
            S.lift id pos = (x p).1 → |‖pos - y₀‖ - t_α| ≤ width_α / 2 → Φ x = 0) →
          (∀ᵐ x ∂fermionConfigMeasure S N,
            Φ x ≠ 0 → taggedCount (radialCoreBall S y₀ t_α) x ≤ K_cap_α) →
          (1 / 4 : ℝ) * (∑ p : Fin N, ∑ d : Fin 3,
              ∫ x, (radialCoreBall S y₀ t_α).indicator (fun _ => (1 : ℝ)) (x p).1 *
                ‖hardySectorGradient S Φ p d x‖ ^ 2 ∂fermionConfigMeasure S N) ≤
            ((sectorKin S Φ Φ).re +
              (∫ x, coulomb M l hl E.cell.green x * ‖Φ x‖ ^ 2 ∂fermionConfigMeasure S N) -
              E.groundEnergy * ‖Φ‖ ^ 2) +
              C_trial * ((1 + K_cap_α) ^ 3) * ‖Φ‖ ^ 2 +
              C_osc * K_cap_α *
                ∫ x, Real.sqrt (F_loc x) * ‖Φ x‖ ^ 2 ∂fermionConfigMeasure S N := by
        intro Φ hΦF hΦ1 hcol hcap
        exact htrial l hl E y₀ hbounds_α.1 (by linarith [hbounds_α.2.2.1, hw_α_pos])
          hℓ_pos (by dsimp [K_cap_α]; positivity) hfit Φ hΦF hΦ1 hcol hcap
      have htrans := reinsertion_transfer_of_eq hN ha (by dsimp [K_cap_α]; positivity)
        hC_osc hBF_nn (coulomb M l hl E.cell.green) E.coulomb_perm_ae
        F_loc hF_meas hF_bounds hF_perm hket_inst hno_pkt_α
        (by linarith [hbounds_α.2.2.1, hw_α_pos] : t_α + width_α / 2 ≤ 3 * a)
        f₀ Hf₀ hf₀_norm hC_sub hf₀_core hKf₀_core u_α hu_αF hu_α2 hu_α_hole hu_α_collar hu_α_cap
        Y hmY.coeFn_toLp (jetHoleCoulomb M l hl E.cell.green z₀) hU_hole_int hpack_α
      have hres_pair := collar_res_pair_le (g_fam α) h_aux haux_data.mem_Icc w F_w
      have hcomm_split := collar_comm_split_le (G_fam α) D_aux haux_data.mem_Icc hDaux_sq_sum w
      have hu_α_norm_le : ‖u_α‖ ^ 2 ≤ ‖mult S (g_fam α) w‖ ^ 2 := by
        rw [norm_sq_mult_eq, norm_sq_mult_eq]
        refine integral_mono_ae (integrable_gate_sq_slice (g_fam α) w_aux)
          (integrable_gate_sq_slice (g_fam α) w) ?_
        filter_upwards [hw_aux_sq_le_ae] with q hq
        exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      have hfld_int_out := collar_reinsertion_field_int_le hN F_loc F_rest hF_meas hF_rest_meas
        (fun x => (hF_bounds x).2) (fun q => (hF_bounds (tagJoin hN ((z₀, 0), q))).2)
        hF_loc_le_rest f₀ hf₀_norm (g_fam α) w w_aux hw_aux_sq_le_ae
      rw [hres_id] at htrans
      have hmul_mass := mul_le_mul_of_nonneg_left hu_α_norm_le
        (show 0 ≤ C_ins + C_trial * ((1 + K_cap_α) ^ 3) by dsimp [K_cap_α]; positivity)
      have hmul_fld := mul_le_mul_of_nonneg_left hfld_int_out
        (show 0 ≤ C_osc * K_cap_α by dsimp [K_cap_α]; positivity)
      dsimp only [K_cap_α] at htrans hmul_mass hmul_fld
      linarith only [htrans, hres_pair, hcomm_split, hmul_mass, hmul_fld]
    exact collar_slice_weighted_kinetic_of_gateFamily ha hC_ins hC_trial hC_osc hC_dims
      hC_cnt_grad hC_sh hM_aux₁ hb_self hBF_nn c y₀ hlo1 hlo2 g_fam G_fam
      hraw_lower_q hraw_sum_10_q hims_q hactive_q F_rest hF_rest_meas
      (fun q => hF_bounds (tagJoin hN ((z₀, 0), q))) w F_w w_aux hw_aux2 hw_aux_sq_le_ae hα_bound
  -- Sum `hslice_bound` over `(k_lvl : ℕ)` and `(σ : Fin 2)` in `ℝ≥0∞`
  have hhasSum_to_tsum {f : ℕ → ℝ} {s : ℝ} (hf : ∀ k, 0 ≤ f k) (h : HasSum f s) :
      (∑' k, ENNReal.ofReal (f k)) = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf h.summable, h.tsum_eq]
  have htsum_cnt4_ball (y' : Phys) (R' : ℝ) (hR' : 0 ≤ R') (K_c : ℝ) (hK_c : 0 ≤ K_c) :
      (∑' k_lvl : ℕ, ∑ σ : Fin 2,
        ENNReal.ofReal (K_c *
          ∫ q, ((1 + taggedCount (radialCoreBall S y' R') q) ^ 4) *
            ‖columnSlice u k_lvl σ q‖ ^ 2 ∂μ_n)) ≤
        ENNReal.ofReal (K_c * ((polyGridConst (a / 2) R') ^ 5 * C_cnt4)) := by
    have hu_sq : Integrable (fun w : ColumnIndex n => ‖u w‖ ^ 2) (columnMeasure S n) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
    have hint_col : Integrable
        (fun w : ColumnIndex n =>
          ((1 + taggedCount (radialCoreBall S y' R') w.2.2 : ℝ) ^ 4) * ‖u w‖ ^ 2)
        (columnMeasure S n) := by
      refine hu_sq.bdd_mul (c := (1 + (n : ℝ)) ^ 4)
        ((((measurable_taggedCount (measurableSet_radialCoreBall S y' R')).comp
          (measurable_snd.comp measurable_snd)).const_add 1).pow_const 4).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      have hnn : 0 ≤ 1 + taggedCount (radialCoreBall S y' R') w.2.2 := by
        linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y' R') w.2.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 4)]
      exact pow_le_pow_left₀ hnn
        (by linarith [LocalBudget.taggedCount_le_card (radialCoreBall S y' R') w.2.2]) 4
    have hsum_col : HasSum
        (fun k_lvl => ∑ σ : Fin 2, K_c *
          ∫ q, ((1 + taggedCount (radialCoreBall S y' R') q) ^ 4) *
            ‖columnSlice u k_lvl σ q‖ ^ 2 ∂μ_n)
        (K_c * ∫ w, ((1 + taggedCount (radialCoreBall S y' R') w.2.2 : ℝ) ^ 4) *
          ‖u w‖ ^ 2 ∂columnMeasure S n) := by
      refine ((hasSum_integral_columnSlices hint_col).mul_left K_c).congr_fun fun k_lvl => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => congrArg (K_c * ·) (integral_congr_ae ?_)
      filter_upwards [columnSlice_ae u k_lvl σ] with q hq
      rw [hq]
    have hrew (k_lvl : ℕ) :
        (∑ σ : Fin 2, ENNReal.ofReal (K_c *
          ∫ q, ((1 + taggedCount (radialCoreBall S y' R') q) ^ 4) *
            ‖columnSlice u k_lvl σ q‖ ^ 2 ∂μ_n)) =
          ENNReal.ofReal (∑ σ : Fin 2, K_c *
            ∫ q, ((1 + taggedCount (radialCoreBall S y' R') q) ^ 4) *
              ‖columnSlice u k_lvl σ q‖ ^ 2 ∂μ_n) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        mul_nonneg hK_c (integral_nonneg fun q =>
          mul_nonneg (pow_nonneg
            (by linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y' R') q]) 4)
            (sq_nonneg _))).symm
    simp_rw [hrew]
    rw [hhasSum_to_tsum
      (fun _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg hK_c (integral_nonneg fun q =>
          mul_nonneg (pow_nonneg
            (by linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y' R') q]) 4)
            (sq_nonneg _)))
      hsum_col]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (ball_count_moment_le_of_patch ha hR' 4 u hu_cnt4 y') hK_c)
  have htsum_norm_sq (v_col : ColumnSpace S n) {C_v : ℝ} (hv_le : ‖v_col‖ ≤ C_v)
      (K_v : ℝ) (hK_v : 0 ≤ K_v) :
      (∑' k_lvl : ℕ, ∑ σ : Fin 2, ENNReal.ofReal (K_v * ‖columnSlice v_col k_lvl σ‖ ^ 2)) ≤
        ENNReal.ofReal (K_v * C_v ^ 2) := by
    have hsum_v : HasSum (fun k_lvl => ∑ σ : Fin 2, K_v * ‖columnSlice v_col k_lvl σ‖ ^ 2)
        (K_v * ‖v_col‖ ^ 2) :=
      ((hasSum_norm_sq_columnSlice v_col).mul_left K_v).congr_fun fun _ =>
        (Finset.mul_sum _ _ _).symm
    have hrew (k_lvl : ℕ) :
        (∑ σ : Fin 2, ENNReal.ofReal (K_v * ‖columnSlice v_col k_lvl σ‖ ^ 2)) =
          ENNReal.ofReal (∑ σ : Fin 2, K_v * ‖columnSlice v_col k_lvl σ‖ ^ 2) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg hK_v (sq_nonneg _)).symm
    simp_rw [hrew]
    rw [hhasSum_to_tsum (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg hK_v (sq_nonneg _))
      hsum_v]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v_col) hv_le 2) hK_v)
  have htsum_fld :
      (∑' k_lvl : ℕ, ∑ σ : Fin 2,
        ENNReal.ofReal K_fld *
          ∫⁻ q, ENNReal.ofReal (‖columnSlice u k_lvl σ q‖ ^ 2) * ENNReal.ofReal (F_rest q) ∂μ_n) ≤
        ENNReal.ofReal (K_fld * (4913 * C_fld)) := by
    have hspin_eq (σ : Fin 2) (q : SectorConfig n) :
        F_loc (tagJoin hN ((z₀, σ), q)) = F_rest q := by
      dsimp only [F_loc, F_rest]
      have hcl_eq : chargeList M hl (tagJoin hN ((z₀, σ), q)) =
          chargeList M hl (tagJoin hN ((z₀, 0), q)) := by
        unfold chargeList
        congr 1
        rw [List.ofFn_inj]
        funext p
        simp only [tagJoin_apply]
        cases Fin.cast hN p using Fin.cases with
        | zero => rfl
        | succ m => rfl
      rw [hcl_eq]
    have hpull_eq :
        (∑' k_lvl : ℕ, ∑ σ : Fin 2,
          ENNReal.ofReal K_fld *
            ∫⁻ q, ENNReal.ofReal (‖columnSlice u k_lvl σ q‖ ^ 2) * ENNReal.ofReal (F_rest q) ∂μ_n) =
          ENNReal.ofReal K_fld *
            ∫⁻ x, ENNReal.ofReal (F_loc x) ∂jetTagConfigLaw S hN z₀ u := by
      rw [lintegral_jetTagConfigLaw_eq_tsum hN z₀ u hF_meas.ennreal_ofReal,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun k_lvl => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      refine congrArg (ENNReal.ofReal K_fld * ·) (lintegral_congr fun q => ?_)
      rw [← hspin_eq σ q]
    rw [hpull_eq, ENNReal.ofReal_mul hK_fld]
    exact mul_le_mul_of_nonneg_left
      (ball_four_mul_restoredField_le_of_patch ha hu_fld y₀) zero_le
  -- Assemble total `tsum` inequality
  calc (∑' k_lvl : ℕ, ∑ σ : Fin 2,
        ∫⁻ q, ENNReal.ofReal
            ((1 + taggedCount U_a q) *
              ∑ i : Fin n, U_a.indicator (fun _ => (1 : ℝ)) (q i).1 *
                ∑ d : Fin 3,
                  ‖hardySectorGradient S (mult S h_aux (columnSlice u k_lvl σ)) i d q‖ ^ 2) ∂μ_n)
      ≤ ∑' k_lvl : ℕ, ∑ σ : Fin 2,
          (ENNReal.ofReal (K_cnt4_y *
              ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * a)) q) ^ 4) *
                ‖columnSlice u k_lvl σ q‖ ^ 2 ∂μ_n) +
            ENNReal.ofReal (K_cnt4_c *
              ∫ q, ((1 + taggedCount (radialCoreBall S c r_in) q) ^ 4) *
                ‖columnSlice u k_lvl σ q‖ ^ 2 ∂μ_n) +
            ENNReal.ofReal (K_rhs * ‖columnSlice F_rhs k_lvl σ‖ ^ 2) +
            ENNReal.ofReal (K_self * ‖columnSlice u k_lvl σ‖ ^ 2) +
            ENNReal.ofReal K_fld *
              ∫⁻ q, ENNReal.ofReal (‖columnSlice u k_lvl σ q‖ ^ 2) *
                ENNReal.ofReal (F_rest q) ∂μ_n) :=
        tsum_le_tsum fun k_lvl => Finset.sum_le_sum fun σ _ => hslice_bound k_lvl σ
    _ = (∑' k_lvl : ℕ, ∑ σ : Fin 2,
          ENNReal.ofReal (K_cnt4_y *
            ∫ q, ((1 + taggedCount (radialCoreBall S y₀ (4 * a)) q) ^ 4) *
              ‖columnSlice u k_lvl σ q‖ ^ 2 ∂μ_n)) +
        (∑' k_lvl : ℕ, ∑ σ : Fin 2,
          ENNReal.ofReal (K_cnt4_c *
            ∫ q, ((1 + taggedCount (radialCoreBall S c r_in) q) ^ 4) *
              ‖columnSlice u k_lvl σ q‖ ^ 2 ∂μ_n)) +
        (∑' k_lvl : ℕ, ∑ σ : Fin 2,
          ENNReal.ofReal (K_rhs * ‖columnSlice F_rhs k_lvl σ‖ ^ 2)) +
        (∑' k_lvl : ℕ, ∑ σ : Fin 2,
          ENNReal.ofReal (K_self * ‖columnSlice u k_lvl σ‖ ^ 2)) +
        (∑' k_lvl : ℕ, ∑ σ : Fin 2,
          ENNReal.ofReal K_fld *
            ∫⁻ q, ENNReal.ofReal (‖columnSlice u k_lvl σ q‖ ^ 2) *
              ENNReal.ofReal (F_rest q) ∂μ_n) := by
        simp only [Finset.sum_add_distrib, tsum_add]
    _ ≤ ENNReal.ofReal (K_cnt4_y * ((polyGridConst (a / 2) (4 * a)) ^ 5 * C_cnt4)) +
          ENNReal.ofReal (K_cnt4_c * ((polyGridConst (a / 2) r_in) ^ 5 * C_cnt4)) +
          ENNReal.ofReal (K_rhs * C_rhs ^ 2) +
          ENNReal.ofReal (K_self * C_mass ^ 2) +
          ENNReal.ofReal (K_fld * (4913 * C_fld)) :=
        add_le_add
          (add_le_add
            (add_le_add
              (add_le_add
                (htsum_cnt4_ball y₀ (4 * a) (by positivity) K_cnt4_y hK_cnt4_y)
                (htsum_cnt4_ball c r_in hr_in_nn K_cnt4_c hK_cnt4_c))
              (htsum_norm_sq F_rhs hF_norm K_rhs hK_rhs))
            (htsum_norm_sq u hu_norm K_self hK_self))
          htsum_fld
    _ = ENNReal.ofReal C_pkin := by
        have h1 : 0 ≤ K_cnt4_y * ((polyGridConst (a / 2) (4 * a)) ^ 5 * C_cnt4) :=
          mul_nonneg hK_cnt4_y (mul_nonneg (pow_nonneg hpg_4a 5) hC_cnt4)
        have h2 : 0 ≤ K_cnt4_c * ((polyGridConst (a / 2) r_in) ^ 5 * C_cnt4) :=
          mul_nonneg hK_cnt4_c (mul_nonneg (pow_nonneg hpg_in 5) hC_cnt4)
        have h3 : 0 ≤ K_rhs * C_rhs ^ 2 := mul_nonneg hK_rhs (sq_nonneg C_rhs)
        have h4 : 0 ≤ K_self * C_mass ^ 2 := mul_nonneg hK_self (sq_nonneg C_mass)
        have h5 : 0 ≤ K_fld * (4913 * C_fld) :=
          mul_nonneg hK_fld (mul_nonneg (by norm_num) hC_fld)
        rw [← ENNReal.ofReal_add h1 h2,
          ← ENNReal.ofReal_add (add_nonneg h1 h2) h3,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h3) h4,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4) h5]

end ThermalCrystals.Ground.FieldWeightedJets
