module

public import ThermalCrystals.TaggedHessianShortTagCost
public import ThermalCrystals.CountCalibratedTrialEnergy
public import ThermalCrystals.Ground.ChartSourceField
public import ThermalCrystals.Ground.ColumnLawIntegrals
public import ThermalCrystals.Ground.CellFourierSeries
public import ThermalCrystals.GibbsTrialCoulomb
public import ThermalCrystals.GibbsNonvacuity.TagEstimate
public import ThermalCrystals.CountChartProfile
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.L2Norm

/-!
# The equation of a column away from its holes, and collar masks

A column solves the equation `(K + U - E₀) u = F` weakly outside a ball about the hole when the
equation holds against every smoothly cut-off plane wave that vanishes if a spectator is in a
slightly larger ball. If `u` has finite energy, then for every smooth cutoff `ψ` of this kind `ψ
u` has two derivatives in `L²`, solves the equation with the commutator of the kinetic energy and
`ψ` as an additional source, and satisfies the energy identity. The Coulomb potential multiplies
functions of finite energy into `L²` by the Hardy inequality.

A collar mask is a smooth function of the spectators that vanishes when one of them is in an inner
ball and whose derivatives vanish outside an outer ball. The source and the localization
error are bounded for a weight times such a mask.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier Transport LocalEnergy RadialCountCutoff Crowding

open Spectator TaggedHessian ForceBalance

/-! ## The product rule and the Coulomb potential for functions of finite energy -/

/-- Two successive multiplications are the multiplication by the product. -/
theorem mult_mul {N : ℕ} (S : Lattice) (g₁ g₂ : Rep N) (w : SpaceSpinL2 S N) :
    mult S g₁ (mult S g₂ w) = mult S (g₁ * g₂) w := by
  apply Lp.ext
  filter_upwards [mult_ae S g₁ (mult S g₂ w), mult_ae S g₂ w, mult_ae S (g₁ * g₂) w]
    with q h1 h2 h12
  rw [h1, h2, h12, ContinuousMap.mul_apply, Complex.ofReal_mul, mul_assoc]

/-- A smooth function times a plane wave has two derivatives in `L²`. -/
theorem mult_sectorMode_memH2 {N : ℕ} (S : Lattice) {ψ : Rep N} (Dψ : Derivatives S ψ)
    (s : SectorSpin N) (m : SectorFreq N) :
    sectorMemH2 S (mult S ψ (sectorMode S s m)) :=
  (SmoothMultiplier.graph_mult S Dψ (sectorMode S s m) (sectorMode_memH2 S s m)).choose

/-- The first derivatives of the finite Fourier sums of a function in `H¹` converge in `L²`. -/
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
    Tendsto (fun M => SmoothMultiplier.correction S Dψ (sectorTruncate S M w)) atTop
      (𝓝 (SmoothMultiplier.correction S Dψ w)) := by
  unfold SmoothMultiplier.correction
  refine Tendsto.const_smul ?_ (-(1 / 2 : ℂ))
  refine tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun d _ => ?_
  have h1 : Tendsto (fun M => mult S (Dψ.dd i d) (sectorTruncate S M w)) atTop
      (𝓝 (mult S (Dψ.dd i d) w)) :=
    ((mult S (Dψ.dd i d)).continuous.tendsto w).comp (sectorTruncate_tendsto_L2 S w)
  have h2 : Tendsto
      (fun M => (2 : ℂ) • mult S (Dψ.d i d) (WeightedDerivatives.first S (sectorTruncate S M w) i d)) atTop
      (𝓝 ((2 : ℂ) • mult S (Dψ.d i d) (WeightedDerivatives.first S w i d))) := by
    simp_rw [modeGradient_eq_hardySectorGradient]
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
    have hprod := (SmoothMultiplier.directional_product S Dψ u_M hu_M i d).1
    rw [modeGradient_eq_hardySectorGradient, modeGradient_eq_hardySectorGradient] at hprod
    have hv_M1 : sectorMemH1 S (mult S ψ u_M) :=
      (SmoothMultiplier.graph_mult S Dψ u_M hu_M).choose.memH1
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

/-- Multiplication by a `C²` function preserves `H¹`. -/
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

/-- For `w` in `H¹` the pairing of `ψ w` with the commutator of the kinetic energy and `ψ` applied
to `w` has real part `½ ∑ ‖(∂ψ) w‖²`. -/
theorem correction_pair_of_memH1 {N : ℕ} (S : Lattice) {ψ : Rep N}
    (Dψ : Derivatives S ψ) (w : SpaceSpinL2 S N) (hw1 : sectorMemH1 S w) :
    (inner ℂ (mult S ψ w) (SmoothMultiplier.correction S Dψ w)).re =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ d : Fin 3, ‖mult S (Dψ.d i d) w‖ ^ 2 := by
  have hstep (M : ℕ) :
      (inner ℂ (mult S ψ (sectorTruncate S M w))
          (SmoothMultiplier.correction S Dψ (sectorTruncate S M w))).re =
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ d : Fin 3,
          ‖mult S (Dψ.d i d) (sectorTruncate S M w)‖ ^ 2 :=
    SmoothMultiplier.correction_pair S Dψ (sectorTruncate S M w) (sectorTruncate_memH2 S M w)
  have hlim_lhs : Tendsto
      (fun M => (inner ℂ (mult S ψ (sectorTruncate S M w))
        (SmoothMultiplier.correction S Dψ (sectorTruncate S M w))).re)
      atTop (𝓝 (inner ℂ (mult S ψ w) (SmoothMultiplier.correction S Dψ w)).re) :=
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

/-- The commutator of the kinetic energy with a smooth function `ψ`, tested against a plane wave:
for `w` in `H¹` and `Φ = ψ e_m`, the Fourier coefficient of `ψ w` times `|p_m|²/2` is `⟨K Φ, w⟩`
plus the Fourier coefficient of the commutator term. -/
theorem sectorKin_mult_mode_commutator_of_memH1 {N : ℕ} (S : Lattice) {ψ : Rep N}
    (Dψ : Derivatives S ψ) (w : SpaceSpinL2 S N) (hw1 : sectorMemH1 S w)
    (s : SectorSpin N) (m : SectorFreq N) :
    let Φ := mult S ψ (sectorMode S s m)
    (sectorSymbol S m : ℂ) * sectorCoeff S (mult S ψ w) s m =
      inner ℂ (sectorKinOp S Φ (mult_sectorMode_memH2 S Dψ s m)) w +
        sectorCoeff S (SmoothMultiplier.correction S Dψ w) s m := by
  intro Φ
  let φ := sectorMode S s m
  have hΦ2 : sectorMemH2 S Φ := mult_sectorMode_memH2 S Dψ s m
  have hstep (M : ℕ) :
      (sectorSymbol S m : ℂ) * sectorCoeff S (mult S ψ (sectorTruncate S M w)) s m =
        inner ℂ (sectorKinOp S Φ hΦ2) (sectorTruncate S M w) +
          sectorCoeff S (SmoothMultiplier.correction S Dψ (sectorTruncate S M w)) s m := by
    let u_M := sectorTruncate S M w
    have hu_M : sectorMemH2 S u_M := sectorTruncate_memH2 S M w
    obtain ⟨hv_M, hK_M⟩ := SmoothMultiplier.graph_mult S Dψ u_M hu_M
    have hcoeff := (sectorCoeff_kinOp S (mult S ψ u_M) hv_M s m).symm
    rw [hcoeff, hK_M]
    change inner ℂ φ (mult S ψ (sectorKinOp S u_M hu_M) + SmoothMultiplier.correction S Dψ u_M) = _
    rw [inner_add_right]
    congr 1
    rw [← SmoothMultiplier.mult_symm S ψ φ (sectorKinOp S u_M hu_M)]
    change inner ℂ Φ (sectorKinOp S u_M hu_M) = inner ℂ (sectorKinOp S Φ hΦ2) u_M
    rw [← sectorKin_eq_inner_kinOp S Φ u_M hΦ2.memH1 hu_M,
      ← sectorKin_conj S u_M Φ,
      sectorKin_eq_inner_kinOp S u_M Φ hu_M.memH1 hΦ2,
      inner_conj_symm]
  have hlim_lhs : Tendsto
      (fun M => (sectorSymbol S m : ℂ) * sectorCoeff S (mult S ψ (sectorTruncate S M w)) s m)
      atTop (𝓝 ((sectorSymbol S m : ℂ) * sectorCoeff S (mult S ψ w) s m)) :=
    (((innerSL ℂ φ).continuous.tendsto _).comp
      (((mult S ψ).continuous.tendsto w).comp (sectorTruncate_tendsto_L2 S w))).const_mul _
  have hlim_rhs : Tendsto
      (fun M => inner ℂ (sectorKinOp S Φ hΦ2) (sectorTruncate S M w) +
        sectorCoeff S (SmoothMultiplier.correction S Dψ (sectorTruncate S M w)) s m)
      atTop (𝓝 (inner ℂ (sectorKinOp S Φ hΦ2) w +
        sectorCoeff S (SmoothMultiplier.correction S Dψ w) s m)) :=
    (((innerSL ℂ (sectorKinOp S Φ hΦ2)).continuous.tendsto w).comp
      (sectorTruncate_tendsto_L2 S w)).add
      (((innerSL ℂ φ).continuous.tendsto _).comp (correction_truncate_tendsto S Dψ hw1))
  exact tendsto_nhds_unique (hlim_lhs.congr hstep) hlim_rhs

private theorem cell_univ_subset_radialCoreBall (S : Lattice) :
    (Set.univ : Set Cell) ⊆
      torusBall S 0 (∑ d : Fin 3, ‖fromCoord S (Pi.single d (1 : ℝ))‖) := by
  intro θ _
  let x := chartPoint S 0 θ
  refine ⟨x, ?_, reducePosition_chartPoint S 0 θ⟩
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
        torusBall S (0 + integerGrid (a / 8) ⌈R_cell / (a / 8)⌉₊ g) (a / 4) := by
      refine (cell_univ_subset_radialCoreBall S).trans ?_
      simpa only [h2a8] using torusBall_subset_grid S 0 R_cell ha8
    have hW : WindowFit S a :=
      windowFit_of_le_four_mul hfit (by linarith : a ≤ 4 * a)
    have hρa : 2 * r_η ≤ a := by linarith
    obtain ⟨L_cut, hL_cut, hcut_deriv⟩ := ballCount_fderiv_bound (div_pos ha four_pos)
    let term_g (g : GridCell) (q : SectorConfig n) : ℝ≥0∞ :=
      ENNReal.ofReal
        ((torusBall S (0 + integerGrid (a / 8) ⌈R_cell / (a / 8)⌉₊ g) (a / 4)).indicator
          (fun _ => (1 : ℝ)) (q k).1 *
          w_short ((q k).1 - τ q) ^ 2) *
        ENNReal.ofReal (‖v q‖ ^ 2)
    have hterm_meas (g : GridCell) : Measurable (term_g g) := by
      have hm_ind : Measurable fun q : SectorConfig n =>
          (torusBall S (0 + integerGrid (a / 8) ⌈R_cell / (a / 8)⌉₊ g) (a / 4)).indicator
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
    let y_g := (0 : Phys) + integerGrid (a / 8) ⌈R_cell / (a / 8)⌉₊ g
    let b_g := windowChartBase S y_g
    let P_g : Cell → Phys := chartLift S b_g
    let χ_g : Phys → ℝ := ballCount y_g (a / 4)
    let U_g : Set Cell := torusBall S y_g (a / 4)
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
            (positiveShort_window S η hη hρa hk_a2).1 hne
          have hshort_le : w_short (τ q - (q k).1) ≤ ‖P_g (τ q) - P_g (q k).1‖⁻¹ :=
            hW.positiveShort_le η hη hρa ha y_g hτ_a hk_a
          rw [hχ_one, one_pow, one_mul]
          exact pow_le_pow_left₀ (hw_nn _) hshort_le 2
      · rw [indicator_of_notMem hk_in (fun _ => (1 : ℝ)), zero_mul]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hAm : Measurable fun q : SectorConfig n => P_g (τ q) :=
      (measurePreserving_hardyChartPosition S b_g).measurable.comp hτm
    have hA_upd : ∀ (x : SectorConfig n) r,
        P_g (τ (Function.update x k r)) = P_g (τ x) :=
      fun x r => congrArg P_g (hτ x r)
    have hfpw := fibre_pole_weighted S b_g k χ_g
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
      rw [heq, lintegral_enorm_sq_Lp]
      exact ENNReal.ofReal_lt_top
    have hfin_d (d : Fin 3) :
        (∫⁻ q, ENNReal.ofReal (‖hardySectorGradient S v k d q‖ ^ 2) ∂μ_n) < (⊤ : ℝ≥0∞) := by
      have heq : (fun q => ENNReal.ofReal (‖hardySectorGradient S v k d q‖ ^ 2)) =
          fun q => ‖hardySectorGradient S v k d q‖ₑ ^ 2 := by
        funext q
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq, lintegral_enorm_sq_Lp]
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

/-- The Coulomb energy of the spectators minus the ground-state energy multiplies `H¹` into `L²`,
by the Hardy inequality. -/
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

/-- **The weak equation away from the hole.** For every radius `r_buf > r_eq` and every smooth
function `ψ` of the spectators that vanishes if one of them is in the ball of radius `r_buf` about
`c`, the equation `(K + U - E₀) u = F_rhs` holds against `Φ = ψ e_m` for every plane wave `e_m`.
Here `U` is the Coulomb energy of the spectators with the tag at `c`. Both sides are continuous in
`u` and `F_rhs`, and `u` need not have derivatives. -/
def LocalHoleWeakEquation {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (r_eq : ℝ)
    (u F_rhs : ColumnSpace (Λ.supercell l hl) (spectators M l)) : Prop :=
  let S := Λ.supercell l hl
  let n := spectators M l
  ∀ (r_buf : ℝ), r_eq < r_buf →
    ∀ (ψ : Rep n) (Dψ : Derivatives S ψ),
      (∀ q : SectorConfig n, electronCount (torusBall S c r_buf) q ≠ 0 → ψ q = 0) →
      ∀ (k_lvl : ℕ) (σ : Fin 2) (s : SectorSpin n) (m : SectorFreq n),
        let Φ := mult S ψ (sectorMode S s m)
        inner ℂ (sectorKinOp S Φ (mult_sectorMode_memH2 S Dψ s m))
            (columnSlice u k_lvl σ) +
          (∫ q, conj (Φ q) *
            (((jetHoleCoulomb M l hl E.cell.green (reducePosition S c) q -
                E.groundEnergy : ℝ) : ℂ) *
              columnSlice u k_lvl σ q)
            ∂fermionConfigMeasure S n) =
          inner ℂ Φ (columnSlice F_rhs k_lvl σ)

/-- The weak equation from its form version: the test functions there are all `Φ` in `H¹` that
vanish if a spectator is in the ball of radius `r_buf`. -/
theorem localHoleWeakEquation_of_sectorKin {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys} {r_eq : ℝ}
    {u F_rhs : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hH1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 (Λ.supercell l hl) (columnSlice u k σ))
    (hform : ∀ (r_buf : ℝ), r_eq < r_buf →
      ∀ (k_lvl : ℕ) (σ : Fin 2)
        (Φ : SpaceSpinL2 (Λ.supercell l hl) (spectators M l)),
        sectorMemH1 (Λ.supercell l hl) Φ →
        (∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
          electronCount (torusBall (Λ.supercell l hl) c r_buf) q ≠ 0 → Φ q = 0) →
        sectorKin (Λ.supercell l hl) Φ (columnSlice u k_lvl σ) +
          (∫ q, conj (Φ q) *
            (((jetHoleCoulomb M l hl E.cell.green (reducePosition (Λ.supercell l hl) c) q -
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
      electronCount (torusBall S c r_buf) q ≠ 0 → Φ q = 0 := by
    filter_upwards [mult_ae S ψ (sectorMode S s m)] with q hq hcnt
    change (mult S ψ (sectorMode S s m)) q = 0
    rw [hq, hψ q hcnt, Complex.ofReal_zero, zero_mul]
  have hkin_eq : inner ℂ (sectorKinOp S Φ hΦ2) (columnSlice u k_lvl σ) =
      sectorKin S Φ (columnSlice u k_lvl σ) := by
    rw [← inner_conj_symm, ← sectorKin_eq_inner_kinOp S (columnSlice u k_lvl σ) Φ
      (hH1 k_lvl σ) hΦ2, sectorKin_conj]
  dsimp only
  change inner ℂ (sectorKinOp S Φ hΦ2) (columnSlice u k_lvl σ) + _ = _
  rw [hkin_eq]
  exact hform r_buf hr_buf k_lvl σ Φ hΦ2.memH1 hΦ_supp

/-- The weak equation from the pointwise equation almost everywhere outside the balls of radius
`r_buf > r_eq`, for `u` in `H²`. -/
theorem localHoleWeakEquation_of_ae_on_hole {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys} {r_eq : ℝ}
    {u F_rhs : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hH2 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH2 (Λ.supercell l hl) (columnSlice u k σ))
    (hae : ∀ (r_buf : ℝ), r_eq < r_buf →
      ∀ (k_lvl : ℕ) (σ : Fin 2),
        ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
          electronCount (torusBall (Λ.supercell l hl) c r_buf) q = 0 →
          columnSlice F_rhs k_lvl σ q =
            sectorKinOp (Λ.supercell l hl) (columnSlice u k_lvl σ) (hH2 k_lvl σ) q +
              ((jetHoleCoulomb M l hl E.cell.green (reducePosition (Λ.supercell l hl) c) q -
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
    jetHoleCoulomb M l hl E.cell.green (reducePosition S c) q - E.groundEnergy
  rw [sectorKin_eq_inner_kinOp S Φ w hΦ1 (hH2 k_lvl σ)]
  have hdiff_ae : ∀ᵐ q ∂μ_n,
      conj (Φ q) * ((V_hole q : ℂ) * w q) =
        inner ℂ (Φ q) (columnSlice F_rhs k_lvl σ q) - inner ℂ (Φ q) (Kw q) := by
    filter_upwards [hΦ_supp, hae r_buf hr_buf k_lvl σ] with q hsupp hF
    by_cases hcnt : electronCount (torusBall S c r_buf) q = 0
    · rw [RCLike.inner_apply', RCLike.inner_apply', hF hcnt]
      ring
    · rw [hsupp hcnt, RCLike.inner_apply', RCLike.inner_apply', map_zero, zero_mul, zero_mul,
        zero_mul, sub_self]
  rw [integral_congr_ae hdiff_ae,
    integral_sub (L2.integrable_inner (𝕜 := ℂ) Φ (columnSlice F_rhs k_lvl σ))
      (L2.integrable_inner (𝕜 := ℂ) Φ Kw),
    ← L2.inner_def, ← L2.inner_def]
  ring

/-- **Regularity away from the hole.** Let `u` be in the form domain and solve the weak equation
outside the ball of radius `r_eq`, and let `ψ` be smooth and vanish if a spectator is in the ball
of radius `r_buf > r_eq`. Then each slice `v = ψ w` of `ψ u` is in `H²` and
satisfies the energy identity `⟨v, K v⟩ + ∫ (U - E₀) |v|² = Re ⟨v, ψ F⟩ + ½ ∑ ‖(∂ψ) w‖²`. -/
theorem slice_memH2_of_localHoleWeakEquation {Λ : Lattice} {M : NeutralMotif Λ}
    {η : NeutralSmear} {δ r_η a : ℝ} (hη : GreenSmear r_η η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2 * r_η ≤ δ) (ha : 0 < a) (hra : 4 * r_η ≤ a)
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (hfit : ChartFits (Λ.supercell l hl) (8 * a))
    {c : Phys} {r_eq r_buf : ℝ} (hr_buf : r_eq < r_buf)
    {u F_rhs : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hu_dom : SpectatorFormDomain E (reducePosition (Λ.supercell l hl) c) u)
    (heq : LocalHoleWeakEquation E c r_eq u F_rhs)
    (ψ : Rep (spectators M l)) (Dψ : Derivatives (Λ.supercell l hl) ψ)
    (hψ_supp : ∀ q : SectorConfig (spectators M l),
      electronCount (torusBall (Λ.supercell l hl) c r_buf) q ≠ 0 → ψ q = 0)
    (k_lvl : ℕ) (σ : Fin 2) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let z₀ := reducePosition S c
    let w := columnSlice u k_lvl σ
    let F_w := columnSlice F_rhs k_lvl σ
    let v := mult S ψ w
    sectorMemH2 S v ∧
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
  let H_kin : SpaceSpinL2 S n := mult S ψ F_w + SmoothMultiplier.correction S Dψ w - Vv_lp
  have hcoeff (s : SectorSpin n) (m : SectorFreq n) :
      sectorCoeff S H_kin s m = (sectorSymbol S m : ℂ) * sectorCoeff S v s m := by
    let φ := sectorMode S s m
    let Φ := mult S ψ φ
    have hΦ2 : sectorMemH2 S Φ := mult_sectorMode_memH2 S Dψ s m
    have h1 : sectorCoeff S (mult S ψ F_w) s m = inner ℂ Φ F_w := by
      change inner ℂ φ (mult S ψ F_w) = inner ℂ (mult S ψ φ) F_w
      exact (SmoothMultiplier.mult_symm S ψ φ F_w).symm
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
    change inner ℂ φ (mult S ψ F_w + SmoothMultiplier.correction S Dψ w - Vv_lp) = _
    rw [inner_sub_right, inner_add_right]
    change sectorCoeff S (mult S ψ F_w) s m +
        sectorCoeff S (SmoothMultiplier.correction S Dψ w) s m -
        sectorCoeff S Vv_lp s m =
      (sectorSymbol S m : ℂ) * sectorCoeff S v s m
    rw [h1, h2, ← hweak, hcomm]
    ring
  obtain ⟨hv2, hK_eq⟩ := SmoothMultiplier.graph_of_coeff S v H_kin hcoeff
  have hres_vec : mult S ψ F_w + SmoothMultiplier.correction S Dψ w = sectorKinOp S v hv2 + Vv_lp := by
    rw [hK_eq]
    dsimp only [H_kin]
    abel
  have hres_ae : ∀ᵐ q ∂μ_n,
      (mult S ψ F_w + SmoothMultiplier.correction S Dψ w) q =
        sectorKinOp S v hv2 q + (V_hole q : ℂ) * v q := by
    have hvec_ae : ⇑(mult S ψ F_w + SmoothMultiplier.correction S Dψ w) =ᵐ[μ_n]
        ⇑(sectorKinOp S v hv2 + Vv_lp) := by
      rw [hres_vec]
    filter_upwards [hvec_ae, Lp.coeFn_add (sectorKinOp S v hv2) Vv_lp, hVv_memLp.coeFn_toLp]
      with q h1 h2 h3
    rw [h1, h2, Pi.add_apply, h3]
  obtain ⟨hint, hsplit⟩ :=
    graph_form_split V_hole v (mult S ψ F_w + SmoothMultiplier.correction S Dψ w) hv2 hres_ae
  refine ⟨hv2, hint, ?_⟩
  rw [hsplit, inner_add_right, Complex.add_re, correction_pair_of_memH1 S Dψ w hw1]

/-! ## Collar masks -/

/-- A smooth symmetric function of the spectators with values in `[0, 1]` that vanishes if a
spectator is in the ball of radius `r_in` about `c`, and whose derivatives in the position of one
spectator vanish when it is outside the ball of radius `r_out`. -/
structure IsCollarMask {n : ℕ} (S : Lattice) (c : Phys) (r_in r_out M₁ M₂ : ℝ)
    (h_mask : Rep n) (D_mask : Derivatives S h_mask) : Prop where
  symm : ∀ (π : Equiv.Perm (Fin n)) (q : SectorConfig n), h_mask (q ∘ π) = h_mask q
  mem_Icc : ∀ q : SectorConfig n, 0 ≤ h_mask q ∧ h_mask q ≤ 1
  zero_of_inside :
    ∀ q : SectorConfig n, electronCount (torusBall S c r_in) q ≠ 0 → h_mask q = 0
  d_zero_of_inside :
    ∀ (i : Fin n) (d : Fin 3) (q : SectorConfig n),
      electronCount (torusBall S c r_in) q ≠ 0 → D_mask.d i d q = 0
  dd_zero_of_inside :
    ∀ (i : Fin n) (d : Fin 3) (q : SectorConfig n),
      electronCount (torusBall S c r_in) q ≠ 0 → D_mask.dd i d q = 0
  d_le :
    ∀ (i : Fin n) (d : Fin 3) (q : SectorConfig n),
      |D_mask.d i d q| ≤ M₁ * (torusBall S c r_out).indicator (fun _ => (1 : ℝ)) (q i).1
  dd_le :
    ∀ (i : Fin n) (d : Fin 3) (q : SectorConfig n),
      |D_mask.dd i d q| ≤ M₂ * (torusBall S c r_out).indicator (fun _ => (1 : ℝ)) (q i).1

/-- A collar mask remains one with a larger outer radius. -/
theorem IsCollarMask.mono_out {n : ℕ} {S : Lattice} {c : Phys}
    {r_in r_out r_out' M₁ M₂ : ℝ} {h_mask : Rep n} {D_mask : Derivatives S h_mask}
    (h : IsCollarMask S c r_in r_out M₁ M₂ h_mask D_mask)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hr : r_out ≤ r_out') :
    IsCollarMask S c r_in r_out' M₁ M₂ h_mask D_mask := by
  have hsub : torusBall S c r_out ⊆ torusBall S c r_out' :=
    torusBall_mono S (by simp; linarith)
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

/-! ## The source and the localization error for a weight times a mask -/

/-- The pairing of the source with the column, both multiplied by a weight `g` times a mask with
values in `[0, 1]`, is at most the integral of `g² |w| |F|`. -/
theorem source_pairing_le {S : Lattice} {n : ℕ}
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

/-- The localization error of a weight `g` times a mask is at most twice that of `g` plus a term
with the number of spectators in the inner ball, for a mask whose gradient is bounded by this
number. -/
theorem localization_error_le {S : Lattice} {n : ℕ} {c : Phys} {r_in M_aux₁ : ℝ}
    {g h_aux : Rep n} (G : Derivatives S g) (D_aux : Derivatives S h_aux)
    (h01 : ∀ q : SectorConfig n, 0 ≤ h_aux q ∧ h_aux q ≤ 1)
    (hDaux_sq_sum : ∀ q : SectorConfig n,
      (∑ i : Fin n, ∑ d : Fin 3, (D_aux.d i d q) ^ 2) ≤
        3 * M_aux₁ ^ 2 * (1 + electronCount (torusBall S c r_in) q))
    (w : SpaceSpinL2 S n) :
    (1 / 2 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3, ‖mult S ((productJet G D_aux).d i d) w‖ ^ 2) ≤
      (∑ i : Fin n, ∑ d : Fin 3, ‖mult S (G.d i d) w‖ ^ 2) +
        3 * M_aux₁ ^ 2 *
          ∫ q, (g q) ^ 2 *
            ((1 + electronCount (torusBall S c r_in) q) * ‖w q‖ ^ 2)
            ∂fermionConfigMeasure S n := by
  let μ_n := fermionConfigMeasure S n
  let Dψ : Derivatives S (g * h_aux) := productJet G D_aux
  simp_rw [norm_sq_mult]
  have hint_lhs : Integrable (fun q =>
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ d : Fin 3, (Dψ.d i d q) ^ 2 * ‖w q‖ ^ 2) μ_n :=
    (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun d _ => integrable_symbol_sq (Dψ.d i d) w).const_mul _
  have hint_G : Integrable (fun q =>
      ∑ i : Fin n, ∑ d : Fin 3, (G.d i d q) ^ 2 * ‖w q‖ ^ 2) μ_n :=
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun d _ => integrable_symbol_sq (G.d i d) w
  have hint_mask : Integrable (fun q =>
      3 * M_aux₁ ^ 2 *
        ((g q) ^ 2 *
          ((1 + electronCount (torusBall S c r_in) q) * ‖w q‖ ^ 2))) μ_n := by
    refine ((integrable_symbol_sq g w).bdd_mul (c := 1 + (n : ℝ))
      ((measurable_electronCount (measurableSet_radialCoreBall S c r_in)).const_add
        1).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)).const_mul (3 * M_aux₁ ^ 2) |>.congr
      (ae_of_all _ fun q => by dsimp only; ring)
    have hnn : 0 ≤ 1 + electronCount (torusBall S c r_in) q := by
      linarith [electronCount_nonneg (torusBall S c r_in) q]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    linarith [electronCount_le_card (torusBall S c r_in) q]
  have hlhs_eq :
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ d : Fin 3, ∫ q, (Dψ.d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n) =
        ∫ q, (1 / 2 : ℝ) * ∑ i : Fin n, ∑ d : Fin 3, (Dψ.d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n := by
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun d _ => integrable_symbol_sq (Dψ.d i d) w]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    exact (integral_finsetSum _ fun d _ => integrable_symbol_sq (Dψ.d i d) w).symm
  have hrhs_eq :
      (∑ i : Fin n, ∑ d : Fin 3, ∫ q, (G.d i d q) ^ 2 * ‖w q‖ ^ 2 ∂μ_n) +
        3 * M_aux₁ ^ 2 *
          (∫ q, (g q) ^ 2 *
            ((1 + electronCount (torusBall S c r_in) q) * ‖w q‖ ^ 2) ∂μ_n) =
        ∫ q, ((∑ i : Fin n, ∑ d : Fin 3, (G.d i d q) ^ 2 * ‖w q‖ ^ 2) +
          3 * M_aux₁ ^ 2 *
            ((g q) ^ 2 *
              ((1 + electronCount (torusBall S c r_in) q) * ‖w q‖ ^ 2))) ∂μ_n := by
    rw [integral_add hint_G hint_mask, integral_const_mul,
      integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun d _ => integrable_symbol_sq (G.d i d) w]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_finsetSum _ fun d _ => integrable_symbol_sq (G.d i d) w).symm
  rw [hlhs_eq, hrhs_eq]
  refine integral_mono hint_lhs (integrable_add_fn hint_G hint_mask) fun q => ?_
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
            (3 * M_aux₁ ^ 2 * (1 + electronCount (torusBall S c r_in) q)) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hDaux_sq_sum q)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = (∑ i : Fin n, ∑ d : Fin 3, (G.d i d q) ^ 2 * ‖w q‖ ^ 2) +
          3 * M_aux₁ ^ 2 *
            ((g q) ^ 2 *
              ((1 + electronCount (torusBall S c r_in) q) * ‖w q‖ ^ 2)) := by ring

end ThermalCrystals.Ground.FieldWeightedJets
