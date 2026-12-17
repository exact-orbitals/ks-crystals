import ThermalCrystals.Ground.MaskedJetPatchKinetic
import ThermalCrystals.SharedWedgeTranslateKinetic
import ThermalCrystals.SharedCountCalibratedSlater
import ThermalCrystals.LocalBlobCellWindow
import ThermalCrystals.PositiveShortUpper
import ThermalCrystals.SharedCountHardyPoleCover

/-!
# All-subset disjoint-bump trial comparison for collar-vanishing `N`-electron kets

Second building block of Layer A:
1. **Buffered `weightCLM` gradient vanishing:** if an `H¹` ket `Φ` vanishes a.e. whenever its
   translated configuration hits a set that covers an `ε`-neighbourhood of a measurable set `Ω`,
   then `hardySectorGradient S Φ i d` vanishes a.e. on `Ω`.
2. **Deterministic disjoint-bump row bank:** for any occupation `k : ℕ`, `0 < b`, and
   `ChartFits S (8 * b)`, constructs `k` smooth `cellMeasure S`-orthonormal spatial rows supported
   inside `radialCoreBall S y₀ (b / 8)` with total gradient cost `≤ C_bump * (1 + k)³ / b²` and
   pairwise Slater short-kernel separation `positiveShort S η (θ i - θ j) ≤ 32 * (1 + k) / b`.
3. **All-subset (`I : Finset (Fin N)`) trial comparison (`ket_insideKinetic_le_excess`):** for any
   antisymmetric `H¹` ket `Φ` vanishing on a two-sided spherical collar `|‖pos - y₀‖ - t| ≤ ℓ`
   (`b ≤ t ≤ 2 * b`, `0 < ℓ`) and having inside count `≤ K_cap` on `radialCoreBall S y₀ t`, bounds
   `(1 / 4)` of the localized inside kinetic energy of `Φ` by its excess energy
   `E.countFormEnergy Φ - E.groundEnergy * ‖Φ‖²`, `(1 + K_cap)³ ‖Φ‖²`, and `K_cap` times the
   `L¹(|Φ|²)` expectation of `√(fieldEnergy (closedBall 0 (4 * b)))`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open PhysicalBoundary GateKinetic Transport LocalBudget RadialCountGate BlobBudget
open PhysicalSpectator TaggedHessian ShellExcision

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private instance : μcell.IsNegInvariant :=
  ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

/-! ## 1. Buffered `weightCLM` gradient vanishing and outer-half collar transfer -/

/-- **Buffered `L²` gradient vanishing.** If an `H¹` vector `Φ` satisfies `Φ (sectorDisplace ... x)
= 0` for a.e. `x ∈ Ω` for every small displacement `|r| < ε` (`0 < ε`, `Ω` measurable), then
`hardySectorGradient S Φ i d` also vanishes for a.e. `x ∈ Ω`. -/
theorem hardySectorGradient_eq_zero_of_buffered_vanish {N : ℕ} (S : Lattice)
    (Φ : SpaceSpinL2 S N) (hΦ : sectorMemH1 S Φ) (i : Fin N) (d : Fin 3)
    {Ω : Set (SectorConfig N)} (hΩ : MeasurableSet Ω) {ε : ℝ} (hε : 0 < ε)
    (hbuf : ∀ r : ℝ, |r| < ε →
      ∀ᵐ x ∂fermionConfigMeasure S N, x ∈ Ω →
        Φ (sectorDisplace S (sectorAxis i d r) x) = 0) :
    ∀ᵐ x ∂fermionConfigMeasure S N, x ∈ Ω → hardySectorGradient S Φ i d x = 0 := by
  classical
  let a : SectorConfig N → ℝ := Ω.indicator (fun _ => (1 : ℝ))
  have ma : Measurable a := measurable_const.indicator hΩ
  have ha : ∀ x, |a x| ≤ 1 := fun x => by
    by_cases hx : x ∈ Ω <;> simp [a, hx]
  let L : SpaceSpinL2 S N →L[ℝ] SpaceSpinL2 S N :=
    (weightCLM S a ma 1 ha).restrictScalars ℝ
  have hder1 : HasDerivAt
      (fun r : ℝ => L (sectorTranslate S (sectorAxis i d r) Φ))
      (L (hardySectorGradient S Φ i d)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_sectorTranslate S Φ hΦ i d)
  have hev : (fun r : ℝ => L (sectorTranslate S (sectorAxis i d r) Φ)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => (0 : SpaceSpinL2 S N) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with r hr
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    have pres := sectorDisplace_preserving (N := N) S (sectorAxis i d r)
    apply Lp.ext
    filter_upwards [weightMul_ae S a ma 1 ha (sectorTranslate S (sectorAxis i d r) Φ),
      Lp.coeFn_compMeasurePreserving Φ pres,
      Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N),
      hbuf r hr] with x hw htr hz hvan
    change (weightMul S a ma 1 ha (sectorTranslate S (sectorAxis i d r) Φ)) x = _
    rw [hw, hz, Pi.zero_apply]
    change (a x : ℂ) *
      (Lp.compMeasurePreserving (sectorDisplace S (sectorAxis i d r)) pres Φ) x = 0
    rw [htr, Function.comp_apply]
    by_cases hx : x ∈ Ω
    · rw [hvan hx, mul_zero]
    · simp [a, hx]
  have hder2 : HasDerivAt
      (fun r : ℝ => L (sectorTranslate S (sectorAxis i d r) Φ))
      (0 : SpaceSpinL2 S N) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : SpaceSpinL2 S N)).congr_of_eventuallyEq hev
  have hzero : weightMul S a ma 1 ha (hardySectorGradient S Φ i d) = 0 :=
    hder1.unique hder2
  have hzero_ae : ⇑(weightMul S a ma 1 ha (hardySectorGradient S Φ i d)) =ᵐ[fermionConfigMeasure S N]
      ⇑(0 : SpaceSpinL2 S N) := by rw [hzero]
  filter_upwards [weightMul_ae S a ma 1 ha (hardySectorGradient S Φ i d),
    hzero_ae, Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N)] with x hw heq hz hx
  have h1 : (a x : ℂ) * hardySectorGradient S Φ i d x = 0 := by
    rw [← hw, heq, hz, Pi.zero_apply]
  simpa [a, hx] using h1

/-- Two-sided value vanishing of an `H¹` ket `Φ` on the spherical collar `|‖pos - y₀‖ - t| ≤ ℓ`
(`0 < ℓ`) automatically implies both value and gradient vanishing on the outer half-collar
`t ≤ ‖pos - y₀‖ ≤ t + ℓ / 2`, matching `shell_pole_hardy`. -/
theorem outer_half_collar_shell_vanish {N : ℕ} (S : Lattice)
    (Φ : SpaceSpinL2 S N) (hΦ : sectorMemH1 S Φ) (y₀ : Phys) {t ℓ : ℝ} (hℓ : 0 < ℓ)
    (hcollar : ∀ᵐ x ∂fermionConfigMeasure S N, ∀ (i : Fin N) (pos : Phys),
      S.lift id pos = (x i).1 → |‖pos - y₀‖ - t| ≤ ℓ → Φ x = 0)
    (i : Fin N) :
    ∀ᵐ x ∂fermionConfigMeasure S N, ∀ pos : Phys,
      S.lift id pos = (x i).1 → t ≤ ‖pos - y₀‖ → ‖pos - y₀‖ ≤ t + ℓ / 2 →
      Φ x = 0 ∧ ∀ d : Fin 3, hardySectorGradient S Φ i d x = 0 := by
  let K_shell : Set Phys := {pos : Phys | t ≤ ‖pos - y₀‖ ∧ ‖pos - y₀‖ ≤ t + ℓ / 2}
  have hK_closed : IsClosed K_shell :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hK_sub : K_shell ⊆ closedBall y₀ (t + ℓ / 2) := by
    intro pos hpos
    rw [mem_closedBall, dist_eq_norm]
    exact hpos.2
  have hK_compact : IsCompact K_shell :=
    (isCompact_closedBall y₀ (t + ℓ / 2)).of_isClosed_subset hK_closed hK_sub
  let U_shell : Set Cell := greenProjection S '' K_shell
  have hU_meas : MeasurableSet U_shell :=
    (hK_compact.image (continuous_cellPoint S)).isClosed.measurableSet
  let Ω : Set (SectorConfig N) := {x : SectorConfig N | (x i).1 ∈ U_shell}
  have hΩ : MeasurableSet Ω := (measurable_fst.comp (measurable_pi_apply i)) hU_meas
  have hgrad (d : Fin 3) :
      ∀ᵐ x ∂fermionConfigMeasure S N, x ∈ Ω → hardySectorGradient S Φ i d x = 0 := by
    refine hardySectorGradient_eq_zero_of_buffered_vanish S Φ hΦ i d hΩ (half_pos hℓ)
      fun r hr => ?_
    have pres := sectorDisplace_preserving (N := N) S (sectorAxis i d r)
    filter_upwards [pres.quasiMeasurePreserving.ae hcollar] with x hx hxΩ
    obtain ⟨pos, ⟨ht1, ht2⟩, hproj⟩ := hxΩ
    let v : Phys := r • EuclideanSpace.single d (1 : ℝ)
    have hv_norm : ‖v‖ = |r| := by
      simp [v, norm_smul, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    let pos' : Phys := v + pos
    have hproj' : S.lift id pos' = (sectorDisplace S (sectorAxis i d r) x i).1 := by
      change greenProjection S (v + pos) =
        toCell (toCoord S (sectorAxis i d r i)) + (x i).1
      rw [projection_sum, hproj]
      simp [sectorAxis, v]
      rfl
    have hband' : |‖pos' - y₀‖ - t| ≤ ℓ := by
      have hdiff : |‖pos' - y₀‖ - ‖pos - y₀‖| ≤ |r| := by
        have h := abs_norm_sub_norm_le (pos' - y₀) (pos - y₀)
        have he : pos' - y₀ - (pos - y₀) = v := by dsimp [pos']; abel
        rwa [he, hv_norm] at h
      rw [abs_le] at hdiff ⊢
      constructor <;> linarith
    exact hx i pos' hproj' hband'
  filter_upwards [hcollar, ae_all_iff.mpr hgrad] with x hcol hgr pos hpos ht1 ht2
  have hxΩ : x ∈ Ω := ⟨pos, ⟨ht1, ht2⟩, hpos⟩
  have hband : |‖pos - y₀‖ - t| ≤ ℓ := by
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hcol i pos hpos hband, fun d => hgr d hxΩ⟩

/-! ## 2. Disjoint-bump spatial row bank on `radialCoreBall S y₀ (b / 8)` -/

private theorem eq_of_greenProjection_eq_of_norm_sub_lt (S : Lattice) {z₁ z₂ : Phys}
    (hproj : greenProjection S z₁ = greenProjection S z₂)
    (hsmall : ‖z₁ - z₂‖ < greenInjectivityRadius S) :
    z₁ = z₂ := by
  have heq : toCell (toCoord S (z₁ - z₂)) = 0 := by
    have hlin : toCoord S (z₁ - z₂) = toCoord S z₁ - toCoord S z₂ := by
      unfold toCoord
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub]
    rw [hlin]
    change toCell (toCoord S z₁) - toCell (toCoord S z₂) = 0
    exact sub_eq_zero.mpr hproj
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → ℤ, toCoord S (z₁ - z₂) = fun i => (m i : ℝ) := by
    choose m hm using fun i : Fin 3 =>
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrFun heq i)
    exact ⟨m, funext fun i => by simpa [one_mul] using (hm i).symm⟩
  have hvec : z₁ - z₂ = greenLatticeVector S m := by
    unfold greenLatticeVector
    rw [← hm, fromCoord_toCoord]
  have hm0 : m = 0 := by
    by_contra hne
    have hmin := (greenInjectivityRadius_spec S).2.2 m hne
    rw [← hvec] at hmin
    linarith [(greenInjectivityRadius_spec S).1]
  rw [hm0] at hvec
  have hz : greenLatticeVector S 0 = 0 := by
    change WithLp.toLp 2 (S.A.mulVec (0 : Fin 3 → ℝ)) = 0
    rw [Matrix.mulVec_zero]
    rfl
  rw [hz] at hvec
  exact sub_eq_zero.mp hvec

private theorem blobRoot_fderiv_apply {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (_ha : 0 < a)
    (y x v : Phys) :
    fderiv ℝ (blobRoot u a y) x v =
      a⁻¹ * (Real.sqrt ((a ^ 3)⁻¹) * fderiv ℝ u (a⁻¹ • (x - y)) v) := by
  have hsm_u : ContDiff ℝ ∞ u := hu.root_test.1
  have hdiff_u : DifferentiableAt ℝ u (a⁻¹ • (x - y)) :=
    (hsm_u.differentiable (by simp)) _
  let L : Phys →L[ℝ] Phys := a⁻¹ • ContinuousLinearMap.id ℝ Phys
  have harg : HasFDerivAt (fun z : Phys => a⁻¹ • (z - y)) L x :=
    ((hasFDerivAt_id x).sub_const y).const_smul a⁻¹
  have hcomp : HasFDerivAt (fun z : Phys => u (a⁻¹ • (z - y)))
      ((fderiv ℝ u (a⁻¹ • (x - y))).comp L) x :=
    hdiff_u.hasFDerivAt.comp x harg
  have hmul : HasFDerivAt (blobRoot u a y)
      (Real.sqrt ((a ^ 3)⁻¹) • ((fderiv ℝ u (a⁻¹ • (x - y))).comp L)) x :=
    (hcomp.const_smul (Real.sqrt ((a ^ 3)⁻¹))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [blobRoot, smul_eq_mul])
  rw [hmul.fderiv]
  simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

/-- Uniform deterministic disjoint-bump row bank: there exists a universal constant `C_bump ≥ 0`
such that for any `0 < b`, fitting supercell `ChartFits S (8 * b)`, smear `GreenSmear r_η η.profile`
with `4 * r_η ≤ b`, centre `y₀ : Phys`, and particle count `k : ℕ`, there exist `k` orthonormal
smooth rows `f : Fin k → C(Cell, ℝ)` with axis derivatives `df` supported inside
`radialCoreBall S y₀ (b / 8)`, total gradient energy `≤ C_bump * (1 + k)³ / b²`, and Slater
short-pair bound `≤ 32 * (1 + k) / b`. -/
theorem exists_disjointBumpRows :
    ∃ C_bump : ℝ, 0 ≤ C_bump ∧
      ∀ (S : Lattice) {b : ℝ} (_hb : 0 < b) (_hfit : ChartFits S (8 * b))
        (η : NeutralSmear) {r_η : ℝ} (_hη : GreenSmear r_η η.profile) (_hrb : 4 * r_η ≤ b)
        (y₀ : Phys) (k : ℕ),
        ∃ (f : Fin k → C(Cell, ℝ)) (df : Fin k → Fin 3 → C(Cell, ℝ)),
          (∀ (r : Fin k) (θ : Cell), θ ∉ radialCoreBall S y₀ (b / 8) → f r θ = 0) ∧
          (∀ (r : Fin k) (d : Fin 3) (θ : Cell),
            θ ∉ radialCoreBall S y₀ (b / 8) → df r d θ = 0) ∧
          (∀ (r : Fin k) (d : Fin 3) (θ : Cell) (t : ℝ),
            HasDerivAt (fun τ : ℝ => f r (toCell (toCoord S (τ • EuclideanSpace.single d 1)) + θ))
              (df r d (toCell (toCoord S (t • EuclideanSpace.single d 1)) + θ)) t) ∧
          (∀ r r' : Fin k, (∫ θ, f r θ * f r' θ ∂cellMeasure S) = if r = r' then 1 else 0) ∧
          ((∑ d : Fin 3, ∑ r : Fin k, ∫ θ, (df r d θ) ^ 2 ∂cellMeasure S) ≤
            C_bump * ((1 + (k : ℝ)) ^ 3 / b ^ 2)) ∧
          (∀ x : Fin k → Cell, boxSlater (fun r => (f r : Cell → ℝ)) x ≠ 0 →
            (∀ i : Fin k, x i ∈ radialCoreBall S y₀ (b / 8)) ∧
            (∀ i j : Fin k, i ≠ j →
              positiveShort S η (x i - x j) ≤ 32 * (1 + (k : ℝ)) / b)) := by
  classical
  obtain ⟨u, _, _, hu, _, _, _, _⟩ := ground_calibrated_core_shapes
  have hu_sm : ContDiff ℝ ∞ u := hu.root_test.1
  have hu_cp : HasCompactSupport u := hu.root_test.2.1
  let e_vec (d : Fin 3) : Phys := EuclideanSpace.single d (1 : ℝ)
  let du (d : Fin 3) (z : Phys) : ℝ := fderiv ℝ u z (e_vec d)
  have hdu_sm (d : Fin 3) : ContDiff ℝ ∞ (du d) :=
    (hu_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let E_u : ℝ := ∑ d : Fin 3, ∫ z, (du d z) ^ 2
  have hE_u_nn : 0 ≤ E_u :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine ⟨1024 * E_u, by positivity, ?_⟩
  intro S b hb hfit η r_η hη hrb y₀ k
  have h16 : 16 * b < greenInjectivityRadius S := greenInjectivityRadius_gt_of_chartFits hfit
  let a : ℝ := b / (32 * (1 + (k : ℝ)))
  have hk1_pos : 0 < 1 + (k : ℝ) := by positivity
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_le : a ≤ b / 32 := by
    dsimp [a]
    have hge : (32 : ℝ) ≤ 32 * (1 + (k : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_le_div_of_nonneg_left hb.le (by norm_num) hge
  have ha_small : a ≤ greenInjectivityRadius S := by linarith
  let ctr (r : Fin k) : Phys := y₀ + (((r : ℕ) : ℝ) * (3 * a)) • e_vec 0
  have hctr_norm (r : Fin k) : ‖ctr r - y₀‖ = ((r : ℕ) : ℝ) * (3 * a) := by
    have hsub : ctr r - y₀ = (((r : ℕ) : ℝ) * (3 * a)) • e_vec 0 := by dsimp [ctr]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
    simp [e_vec, EuclideanSpace.single, PiLp.norm_single]
  have hball_sub (r : Fin k) : closedBall (ctr r) a ⊆ closedBall y₀ (b / 8) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    have hr_lt : ((r : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast r.isLt
    have htri : ‖x - y₀‖ ≤ ‖x - ctr r‖ + ‖ctr r - y₀‖ := by
      calc ‖x - y₀‖ = ‖(x - ctr r) + (ctr r - y₀)‖ := by congr 1; abel
        _ ≤ ‖x - ctr r‖ + ‖ctr r - y₀‖ := norm_add_le _ _
    have hsum_le : a + ((r : ℕ) : ℝ) * (3 * a) ≤ b / 8 := by
      have h1 : a + ((r : ℕ) : ℝ) * (3 * a) ≤ 3 * (1 + (k : ℝ)) * a := by nlinarith
      have h2 : 3 * (1 + (k : ℝ)) * a = (3 / 32 : ℝ) * b := by
        dsimp [a]
        field_simp
      linarith
    rw [hctr_norm] at htri
    linarith
  have hblob_sm (r : Fin k) : ContDiff ℝ ∞ (blobRoot u a (ctr r)) := by
    have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha_pos.ne') (ctr r)
    exact contDiff_const.mul ht.1
  have hblob_supp (r : Fin k) : tsupport (blobRoot u a (ctr r)) ⊆ closedBall (ctr r) a := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have h : u (a⁻¹ • (x - ctr r)) ≠ 0 := fun h0 => hx (by simp [blobRoot, h0])
    have hb1 := hu.root_test.2.2 (subset_tsupport u h)
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha_pos), ← div_eq_inv_mul] at hb1
    rw [mem_closedBall, dist_eq_norm]
    simpa only [one_mul] using ((div_lt_iff₀ ha_pos).mp hb1).le
  have hblob_cp (r : Fin k) : HasCompactSupport (blobRoot u a (ctr r)) :=
    (isCompact_closedBall (ctr r) a).of_isClosed_subset (isClosed_tsupport _) (hblob_supp r)
  let P (r : Fin k) : WardPilot.Profile S :=
    compactPhysicalProfile S (hblob_sm r) (hblob_cp r)
  let f : Fin k → C(Cell, ℝ) := fun r => (P r).val
  let df : Fin k → Fin 3 → C(Cell, ℝ) := fun r d => (P r).d d
  -- Support of `f r` and `df r d` inside `radialCoreBall S y₀ (b / 8)`
  have hf_out (r : Fin k) (θ : Cell) (hθ : θ ∉ radialCoreBall S y₀ (b / 8)) : f r θ = 0 := by
    obtain ⟨v, rfl⟩ : ∃ v, toCell v = θ := toCell_surjective θ
    change periodizedSmear S (blobRoot u a (ctr r)) (toCell v) = 0
    rw [periodizedSmear_toCell]
    have hz (m : Fin 3 → ℤ) :
        blobRoot u a (ctr r) (fromCoord S (v + fun i => (m i : ℝ))) = 0 := by
      by_contra hne
      apply hθ
      have hmem := hball_sub r (hblob_supp r (subset_tsupport _ hne))
      refine ⟨fromCoord S (v + fun i => (m i : ℝ)), hmem, ?_⟩
      change toCell (toCoord S (fromCoord S (v + fun i => (m i : ℝ)))) = toCell v
      rw [toCoord_fromCoord]
      funext i
      change ((v i + (m i : ℝ) : ℝ) : UnitAddCircle) = (v i : UnitAddCircle)
      rw [AddCircle.coe_add, show ((m i : ℝ) : UnitAddCircle) = 0 from
        (AddCircle.coe_eq_zero_iff _).mpr ⟨m i, by simp⟩, add_zero]
    convert (tsum_zero : ∑' _ : Fin 3 → ℤ, (0 : ℝ) = 0) with m
    exact hz m
  have hdf_out (r : Fin k) (d : Fin 3) (θ : Cell)
      (hθ : θ ∉ radialCoreBall S y₀ (b / 8)) : df r d θ = 0 := by
    obtain ⟨v, rfl⟩ : ∃ v, toCell v = θ := toCell_surjective θ
    change periodizedSmear S (fun x => fderiv ℝ (blobRoot u a (ctr r)) x (e_vec d)) (toCell v) = 0
    rw [periodizedSmear_toCell]
    have hz (m : Fin 3 → ℤ) :
        fderiv ℝ (blobRoot u a (ctr r)) (fromCoord S (v + fun i => (m i : ℝ))) (e_vec d) = 0 := by
      by_contra hne
      apply hθ
      have hts : fromCoord S (v + fun i => (m i : ℝ)) ∈ tsupport (blobRoot u a (ctr r)) :=
        tsupport_fderiv_apply_subset ℝ (e_vec d) (subset_tsupport _ hne)
      have hmem := hball_sub r (hblob_supp r hts)
      refine ⟨fromCoord S (v + fun i => (m i : ℝ)), hmem, ?_⟩
      change toCell (toCoord S (fromCoord S (v + fun i => (m i : ℝ)))) = toCell v
      rw [toCoord_fromCoord]
      funext i
      change ((v i + (m i : ℝ) : ℝ) : UnitAddCircle) = (v i : UnitAddCircle)
      rw [AddCircle.coe_add, show ((m i : ℝ) : UnitAddCircle) = 0 from
        (AddCircle.coe_eq_zero_iff _).mpr ⟨m i, by simp⟩, add_zero]
    convert (tsum_zero : ∑' _ : Fin 3 → ℤ, (0 : ℝ) = 0) with m
    exact hz m
  -- Axis derivatives
  have hdf_deriv (r : Fin k) (d : Fin 3) (θ : Cell) (t : ℝ) :
      HasDerivAt (fun τ : ℝ => f r (toCell (toCoord S (τ • EuclideanSpace.single d 1)) + θ))
        (df r d (toCell (toCoord S (t • EuclideanSpace.single d 1)) + θ)) t :=
    (P r).deriv d θ t
  -- Lift helper: if `f r θ ≠ 0`, there is a lift `z` with `greenProjection S z = θ` and `dist z (ctr r) < a`
  have hlift_of_ne (r : Fin k) {θ : Cell} (hne : f r θ ≠ 0) :
      ∃ z : Phys, greenProjection S z = θ ∧ dist z (ctr r) < a := by
    rcases cellWindow_common_lift hu S ha_pos ha_small (ctr r) θ with h0 | ⟨z, hproj, hdist, _⟩
    · exfalso
      apply hne
      change periodizedSmear S (blobRoot u a (ctr r)) θ = 0
      simpa only [mul_one] using h0 (fun _ => 1)
    · exact ⟨z, hproj, hdist⟩
  -- Pairwise centre separation
  have hctr_sep {r r' : Fin k} (hne : r ≠ r') : 3 * a ≤ ‖ctr r - ctr r'‖ := by
    have hdiff : ctr r - ctr r' = ((((r : ℕ) : ℝ) - ((r' : ℕ) : ℝ)) * (3 * a)) • e_vec 0 := by
      dsimp [ctr]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      ring
    have he0 : ‖e_vec 0‖ = 1 := by simp [e_vec, EuclideanSpace.single, PiLp.norm_single]
    have ha3 : 0 < 3 * a := by positivity
    rw [hdiff, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos ha3]
    have h1 : (1 : ℝ) ≤ |((r : ℕ) : ℝ) - ((r' : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : ((r : ℕ) : ℝ) + 1 ≤ ((r' : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : ((r' : ℕ) : ℝ) + 1 ≤ ((r : ℕ) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    nlinarith
  -- Orthonormality
  have horth (r r' : Fin k) :
      (∫ θ, f r θ * f r' θ ∂cellMeasure S) = if r = r' then 1 else 0 := by
    by_cases hrr : r = r'
    · subst hrr
      simp only [↓reduceIte]
      have hsq : (fun θ : Cell => f r θ * f r θ) =
          fun θ => (periodizedSmear S (fun x => blobRoot u a (ctr r) x * (1 : ℝ)) θ) ^ 2 := by
        funext θ
        simp only [f, P, compactPhysicalProfile, ContinuousMap.coe_mk, mul_one, sq]
      rw [hsq, cellWindow_multiplier_norm hu S ha_pos ha_small (ctr r)
        (p := fun _ => (1 : ℝ)) contDiff_const]
      simpa only [mul_one] using hu.mass
    · simp only [hrr, ↓reduceIte]
      refine integral_eq_zero_of_ae (ae_of_all _ fun θ => ?_)
      by_cases h1 : f r θ = 0
      · simp [h1]
      by_cases h2 : f r' θ = 0
      · simp [h2]
      obtain ⟨z₁, hp₁, hd₁⟩ := hlift_of_ne r h1
      obtain ⟨z₂, hp₂, hd₂⟩ := hlift_of_ne r' h2
      have hz₁_b : z₁ ∈ closedBall y₀ (b / 8) := hball_sub r (ball_subset_closedBall hd₁)
      have hz₂_b : z₂ ∈ closedBall y₀ (b / 8) := hball_sub r' (ball_subset_closedBall hd₂)
      rw [mem_closedBall, dist_eq_norm] at hz₁_b hz₂_b
      have hz_diff : ‖z₁ - z₂‖ < greenInjectivityRadius S := by
        have htri : ‖z₁ - z₂‖ ≤ ‖z₁ - y₀‖ + ‖z₂ - y₀‖ := by
          calc ‖z₁ - z₂‖ = ‖(z₁ - y₀) - (z₂ - y₀)‖ := by congr 1; abel
            _ ≤ ‖z₁ - y₀‖ + ‖z₂ - y₀‖ := norm_sub_le _ _
        linarith
      have heq_z : z₁ = z₂ :=
        eq_of_greenProjection_eq_of_norm_sub_lt S (hp₁.trans hp₂.symm) hz_diff
      rw [heq_z] at hd₁
      rw [dist_eq_norm] at hd₁ hd₂
      have hsep := hctr_sep hrr
      have htri : ‖ctr r - ctr r'‖ ≤ ‖z₂ - ctr r‖ + ‖z₂ - ctr r'‖ := by
        calc ‖ctr r - ctr r'‖ = ‖(ctr r - z₂) + (z₂ - ctr r')‖ := by congr 1; abel
          _ ≤ ‖ctr r - z₂‖ + ‖z₂ - ctr r'‖ := norm_add_le _ _
          _ = ‖z₂ - ctr r‖ + ‖z₂ - ctr r'‖ := by rw [norm_sub_rev]
      linarith
  -- Gradient energy bound
  have hgrad_le :
      (∑ d : Fin 3, ∑ r : Fin k, ∫ θ, (df r d θ) ^ 2 ∂cellMeasure S) ≤
        (1024 * E_u) * ((1 + (k : ℝ)) ^ 3 / b ^ 2) := by
    have heach (d : Fin 3) (r : Fin k) :
        (∫ θ, (df r d θ) ^ 2 ∂cellMeasure S) = a⁻¹ ^ 2 * ∫ z, (du d z) ^ 2 := by
      let g_dr : Phys → ℝ := fun x => fderiv ℝ (blobRoot u a (ctr r)) x (e_vec d)
      have hg_sm : ContDiff ℝ ∞ g_dr :=
        ((hblob_sm r).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hg_cp : HasCompactSupport g_dr := (hblob_cp r).fderiv_apply ℝ (e_vec d)
      have hpt (θ : Cell) : (df r d θ) ^ 2 = periodizedSmear S (fun x => (g_dr x) ^ 2) θ := by
        obtain ⟨v, rfl⟩ := toCell_surjective θ
        change (periodizedSmear S g_dr (toCell v)) ^ 2 =
          periodizedSmear S (fun x => (g_dr x) ^ 2) (toCell v)
        simp only [periodizedSmear_toCell]
        let xm (m : Fin 3 → ℤ) : Phys := fromCoord S (v + fun i => (m i : ℝ))
        change (∑' m : Fin 3 → ℤ, g_dr (xm m)) ^ 2 = ∑' m : Fin 3 → ℤ, (g_dr (xm m)) ^ 2
        by_cases hhit : ∃ m : Fin 3 → ℤ, g_dr (xm m) ≠ 0
        · obtain ⟨m₀, hm₀⟩ := hhit
          have hz_m (n : Fin 3 → ℤ) (hne : n ≠ m₀) : g_dr (xm n) = 0 := by
            by_contra hnn
            have hts₀ : xm m₀ ∈ closedBall (ctr r) a :=
              hblob_supp r (tsupport_fderiv_apply_subset ℝ (e_vec d) (subset_tsupport _ hm₀))
            have hts_n : xm n ∈ closedBall (ctr r) a :=
              hblob_supp r (tsupport_fderiv_apply_subset ℝ (e_vec d) (subset_tsupport _ hnn))
            rw [mem_closedBall, dist_eq_norm] at hts₀ hts_n
            have hsub_xm : xm n - xm m₀ = greenLatticeVector S (n - m₀) := by
              dsimp [xm]
              unfold greenLatticeVector
              have hlin : ∀ p q : Fin 3 → ℝ, fromCoord S (p - q) = fromCoord S p - fromCoord S q :=
                fun p q => by simp only [fromCoord, Matrix.mulVec_sub, WithLp.toLp_sub]
              rw [← hlin]
              congr 1
              ext i
              simp
            have hmin := (greenInjectivityRadius_spec S).2.2 (n - m₀) (sub_ne_zero.mpr hne)
            rw [← hsub_xm] at hmin
            have htri : ‖xm n - xm m₀‖ ≤ ‖xm n - ctr r‖ + ‖xm m₀ - ctr r‖ := by
              calc ‖xm n - xm m₀‖ = ‖(xm n - ctr r) - (xm m₀ - ctr r)‖ := by congr 1; abel
                _ ≤ ‖xm n - ctr r‖ + ‖xm m₀ - ctr r‖ := norm_sub_le _ _
            linarith [(greenInjectivityRadius_spec S).1]
          rw [tsum_eq_single m₀ fun n hn => hz_m n hn,
            tsum_eq_single m₀ fun n hn => by simp [hz_m n hn]]
        · push Not at hhit
          simp [hhit]
      simp_rw [hpt]
      rw [periodizedSmear_mass S (hg_sm.pow 2)
        (hg_cp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))]
      have hpoint_g (x : Phys) :
          (g_dr x) ^ 2 = a⁻¹ ^ 2 * ((a ^ 3)⁻¹ * (du d (a⁻¹ • (x - ctr r))) ^ 2) := by
        dsimp only [g_dr, du]
        rw [blobRoot_fderiv_apply hu ha_pos (ctr r) x (e_vec d)]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      simp_rw [hpoint_g]
      rw [integral_const_mul, integral_const_mul,
        integral_sub_right_eq_self (fun x : Phys => (du d (a⁻¹ • x)) ^ 2) (ctr r),
        Measure.integral_comp_inv_smul_of_nonneg volume (fun z : Phys => (du d z) ^ 2) ha_pos.le,
        finrank_euclideanSpace_fin, smul_eq_mul]
      have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha_pos.ne'
      field_simp [ha3]
    simp_rw [heach]
    have hsum_d :
        (∑ d : Fin 3, ∑ _r : Fin k, a⁻¹ ^ 2 * ∫ z, (du d z) ^ 2) =
          (k : ℝ) * a⁻¹ ^ 2 * E_u := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, E_u]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsum_d]
    have hainv : a⁻¹ ^ 2 = 1024 * (1 + (k : ℝ)) ^ 2 / b ^ 2 := by
      dsimp [a]
      field_simp
      ring
    rw [hainv]
    have hk_le : (k : ℝ) ≤ 1 + (k : ℝ) := by linarith
    calc (k : ℝ) * (1024 * (1 + (k : ℝ)) ^ 2 / b ^ 2) * E_u
        ≤ (1 + (k : ℝ)) * (1024 * (1 + (k : ℝ)) ^ 2 / b ^ 2) * E_u := by
          refine mul_le_mul_of_nonneg_right ?_ hE_u_nn
          exact mul_le_mul_of_nonneg_right hk_le (by positivity)
      _ = (1024 * E_u) * ((1 + (k : ℝ)) ^ 3 / b ^ 2) := by ring
  -- Slater support & short-pair bound
  have hslater (x : Fin k → Cell) (hx_ne : boxSlater (fun r => (f r : Cell → ℝ)) x ≠ 0) :
      (∀ i : Fin k, x i ∈ radialCoreBall S y₀ (b / 8)) ∧
      (∀ i j : Fin k, i ≠ j → positiveShort S η (x i - x j) ≤ 32 * (1 + (k : ℝ)) / b) := by
    have hdet_ne : (Matrix.of (fun r i : Fin k => f r (x i))).det ≠ 0 := by
      intro h0
      apply hx_ne
      simp [boxSlater, h0]
    rw [Matrix.det_apply'] at hdet_ne
    obtain ⟨σ, _, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet_ne
    have hrow_ne (i : Fin k) : f (σ i) (x i) ≠ 0 := by
      intro h0
      apply hterm_ne
      have hp0 : (∏ l : Fin k, Matrix.of (fun r j : Fin k => f r (x j)) (σ l) l) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
      rw [hp0, mul_zero]
    choose z hz_proj hz_dist using fun i : Fin k => hlift_of_ne (σ i) (hrow_ne i)
    have hz_ball (i : Fin k) : z i ∈ closedBall y₀ (b / 8) :=
      hball_sub (σ i) (ball_subset_closedBall (hz_dist i))
    refine ⟨fun i => ⟨z i, hz_ball i, hz_proj i⟩, fun i j hij => ?_⟩
    have hσ_ne : σ i ≠ σ j := σ.injective.ne hij
    have hc_sep := hctr_sep hσ_ne
    have hdi := hz_dist i
    have hdj := hz_dist j
    rw [dist_eq_norm] at hdi hdj
    have hzij_gt : a < ‖z i - z j‖ := by
      have htri : ‖ctr (σ i) - ctr (σ j)‖ ≤ ‖z i - ctr (σ i)‖ + ‖z i - z j‖ + ‖z j - ctr (σ j)‖ := by
        calc ‖ctr (σ i) - ctr (σ j)‖
            = ‖(ctr (σ i) - z i) + ((z i - z j) + (z j - ctr (σ j)))‖ := by congr 1; abel
          _ ≤ ‖ctr (σ i) - z i‖ + ‖(z i - z j) + (z j - ctr (σ j))‖ := norm_add_le _ _
          _ ≤ ‖ctr (σ i) - z i‖ + (‖z i - z j‖ + ‖z j - ctr (σ j)‖) :=
            add_le_add le_rfl (norm_add_le _ _)
          _ = ‖z i - ctr (σ i)‖ + ‖z i - z j‖ + ‖z j - ctr (σ j)‖ := by
            rw [norm_sub_rev]; ring
      linarith
    have hzij_le : ‖z i - z j‖ ≤ b / 4 := by
      have hb_i := hz_ball i
      have hb_j := hz_ball j
      rw [mem_closedBall, dist_eq_norm] at hb_i hb_j
      calc ‖z i - z j‖ = ‖(z i - y₀) - (z j - y₀)‖ := by congr 1; abel
        _ ≤ ‖z i - y₀‖ + ‖z j - y₀‖ := norm_sub_le _ _
        _ ≤ b / 4 := by linarith
    have hproj_diff : greenProjection S (z i - z j) = x i - x j := by
      rw [← hz_proj i, ← hz_proj j, PhysicalBoundary.greenProjection_sub]
    rw [← hproj_diff]
    have hr_pos := hη.radius_pos
    rcases lt_or_ge ‖z i - z j‖ (2 * r_η) with hnear | hfar
    · have hlat_sep : ∀ n : Fin 3 → ℤ, n ≠ 0 →
          4 * r_η < ‖fromCoord S (fun d => (n d : ℝ))‖ := by
        intro n hn
        have hmin := (greenInjectivityRadius_spec S).2.2 n hn
        change 2 * greenInjectivityRadius S ≤ ‖fromCoord S (fun d => (n d : ℝ))‖ at hmin
        linarith [(greenInjectivityRadius_spec S).1]
      have hne0 : z i - z j ≠ 0 := norm_pos_iff.mp (ha_pos.trans hzij_gt)
      obtain ⟨h1, h2⟩ := positiveShort_le_of_near_lift S η hη newtonEnclosedMassLaw
        hlat_sep (z i - z j) (z i - z j) rfl hnear hne0
      have hinv : ‖z i - z j‖⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos hzij_gt.le
      have hainv : a⁻¹ = 32 * (1 + (k : ℝ)) / b := by dsimp [a]; field_simp
      exact (h1.trans h2).trans (hinv.trans_eq hainv)
    · have hno_lift : ∀ z' : Phys,
          greenProjection S z' = greenProjection S (z i - z j) → ¬ ‖z'‖ < 2 * r_η := by
        intro z' hz' hlt
        have hdiff_lt : ‖z' - (z i - z j)‖ < greenInjectivityRadius S := by
          have htri := norm_sub_le z' (z i - z j)
          linarith
        have heq_z := eq_of_greenProjection_eq_of_norm_sub_lt S hz' hdiff_lt
        rw [heq_z] at hlt
        linarith
      have h0 := positiveShort_le_zero_of_no_near_lift S η hη newtonEnclosedMassLaw
        (z i - z j) hno_lift
      exact h0.trans (by positivity)
  exact ⟨f, df, hf_out, hdf_out, hdf_deriv, horth, hgrad_le, hslater⟩

/-! ## 3. Pointwise short/long Coulomb decomposition and move bound across `chamberJoin` -/

/-- Radial symmetry of `η` implies `shortKernel η.profile (-v) = shortKernel η.profile v`. -/
private theorem shortKernel_neg (η : NeutralSmear) (v : Phys) :
    shortKernel η.profile (-v) = shortKernel η.profile v := by
  have hmp_neg : MeasurePreserving (MeasurableEquiv.neg Phys) (volume : Measure Phys) volume :=
    Measure.measurePreserving_neg (volume : Measure Phys)
  have hd_neg (u : Phys) : greenDoubleSmear η.profile (-u) = greenDoubleSmear η.profile u := by
    change (∫ y, η.profile y * η.profile (-u - y)) = ∫ y, η.profile y * η.profile (u - y)
    rw [← hmp_neg.integral_comp' (fun y : Phys => η.profile y * η.profile (-u - y))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change η.profile (-y) * η.profile (-u - -y) = η.profile y * η.profile (u - y)
    have h1 : η.profile (-y) = η.profile y := η.radial (-y) y (norm_neg y)
    have h2 : η.profile (-u - -y) = η.profile (u - y) := by
      have he : -u - -y = -(u - y) := by abel
      rw [he]
      exact η.radial (-(u - y)) (u - y) (norm_neg (u - y))
    rw [h1, h2]
  change greenBareCoulomb (-v) - (∫ y, greenBareCoulomb y * greenDoubleSmear η.profile (-v - y)) =
    greenBareCoulomb v - ∫ y, greenBareCoulomb y * greenDoubleSmear η.profile (v - y)
  have hb : greenBareCoulomb (-v) = greenBareCoulomb v := by
    simp [greenBareCoulomb, norm_neg]
  rw [hb]
  congr 1
  rw [← hmp_neg.integral_comp' (fun y : Phys => greenBareCoulomb y * greenDoubleSmear η.profile (-v - y))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change greenBareCoulomb (-y) * greenDoubleSmear η.profile (-v - -y) =
    greenBareCoulomb y * greenDoubleSmear η.profile (v - y)
  have hb_y : greenBareCoulomb (-y) = greenBareCoulomb y := by
    simp [greenBareCoulomb, norm_neg]
  have he : -v - -y = -(v - y) := by abel
  rw [hb_y, he, hd_neg]

/-- `positiveShort S η` is everywhere even on `Cell`. -/
theorem positiveShort_neg (S : Lattice) (η : NeutralSmear) (θ : Cell) :
    positiveShort S η (-θ) = positiveShort S η θ := by
  obtain ⟨x, rfl⟩ := toCell_surjective θ
  have hneg_cell : -toCell x = toCell (-x) := by
    funext i
    simp [toCell]
  unfold positiveShort
  simp only [hneg_cell, greenPeriodize_eq_periodizedSmear, periodizedSmear_toCell]
  refine congrArg (fun t : ℝ => max t 0) ?_
  rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have hcoord : (-x + fun i => ((-m) i : ℝ)) = -(x + fun i => (m i : ℝ)) := by
    funext i
    simp
    ring
  have hfrom : fromCoord S (-(x + fun i => (m i : ℝ))) =
      -fromCoord S (x + fun i => (m i : ℝ)) := by
    change WithLp.toLp 2 (S.A.mulVec (-(x + fun i => (m i : ℝ)))) = _
    rw [Matrix.mulVec_neg]
    rfl
  change shortKernel η.profile (fromCoord S (-x + fun i => ((-m) i : ℝ))) =
    shortKernel η.profile (fromCoord S (x + fun i => (m i : ℝ)))
  rw [hcoord, hfrom, shortKernel_neg]

/-- Pointwise dominance of `positiveShort S η` by the periodized `poleTruncCoulomb (2 * r_η)`. -/
theorem positiveShort_le_poleTruncCoulomb (S : Lattice) (η : NeutralSmear) {r_η : ℝ}
    (hη : GreenSmear r_η η.profile) (θ : Cell) :
    positiveShort S η θ ≤ greenPeriodize S (poleTruncCoulomb (2 * r_η)) θ := by
  have hpt (y : Phys) : shortKernel η.profile y ≤ poleTruncCoulomb (2 * r_η) y := by
    by_cases hy0 : y = 0
    · subst hy0
      have horig : shortKernel η.profile 0 ≤ 0 := by
        change greenBareCoulomb 0 - (∫ z, greenBareCoulomb z * greenDoubleSmear η.profile (0 - z)) ≤ 0
        have hb0 : greenBareCoulomb 0 = 0 := by simp [greenBareCoulomb]
        rw [hb0, zero_sub, neg_nonpos]
        exact integral_nonneg fun z => mul_nonneg (inv_nonneg.mpr (norm_nonneg z))
          ((greenDoubleSmear_data hη).nonneg _)
      simpa [poleTruncCoulomb] using horig
    · by_cases hy : ‖y‖ < 2 * r_η
      · simp only [poleTruncCoulomb, hy, ↓reduceIte]
        simpa only [greenBareCoulomb] using (shortKernel_bounds newtonEnclosedMassLaw hη hy0).2
      · simp only [poleTruncCoulomb, hy, ↓reduceIte]
        exact (shortKernel_zero_outside newtonEnclosedMassLaw hη (le_of_not_gt hy)).le
  have hnn : 0 ≤ greenPeriodize S (poleTruncCoulomb (2 * r_η)) θ :=
    tsum_nonneg fun _ => poleTruncCoulomb_nonneg _ _
  refine max_le ?_ hnn
  obtain ⟨x, rfl⟩ := toCell_surjective θ
  simp only [greenPeriodize_eq_periodizedSmear, periodizedSmear_toCell]
  have h2r := greenDoubleSmear_data hη
  have sf : Summable (fun m : Fin 3 → ℤ =>
      shortKernel η.profile (fromCoord S (x + fun i => (m i : ℝ)))) := by
    refine summable_of_ne_finset_zero (s := (translates_finite S x (2 * r_η)).toFinset) fun m hm => ?_
    by_contra hne
    apply hm
    rw [Set.Finite.mem_toFinset]
    change ‖fromCoord S (x + fun i => (m i : ℝ))‖ ≤ 2 * r_η
    by_contra! hgt
    exact hne (shortKernel_zero_outside newtonEnclosedMassLaw hη hgt.le)
  have sg : Summable (fun m : Fin 3 → ℤ =>
      poleTruncCoulomb (2 * r_η) (fromCoord S (x + fun i => (m i : ℝ)))) := by
    refine summable_of_ne_finset_zero (s := (translates_finite S x (2 * r_η)).toFinset) fun m hm => ?_
    by_contra hne
    apply hm
    rw [Set.Finite.mem_toFinset]
    change ‖fromCoord S (x + fun i => (m i : ℝ))‖ ≤ 2 * r_η
    by_contra! hgt
    exact hne (by simp [poleTruncCoulomb, not_lt_of_ge hgt.le])
  exact sf.tsum_le_tsum (fun m => hpt _) sg

/-- `shortNuclearPotential` of `positiveShort` is bounded pointwise by `nuclearPoleField` at
cutoff radius `2 * r_η`. -/
theorem shortNuclearPotential_le_nuclearPoleField {Λ : Lattice} (M : NeutralMotif Λ)
    {l : ℕ} (hl : 1 ≤ l) (η : NeutralSmear) {r_η : ℝ} (hη : GreenSmear r_η η.profile)
    (θ : Cell) :
    shortNuclearPotential M hl (positiveShort (Λ.supercell l hl) η) θ ≤
      nuclearPoleField M l hl (2 * r_η) θ := by
  let _ := M.fintypeSite
  unfold shortNuclearPotential nuclearPoleField
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun s _ => ?_
  exact mul_le_mul_of_nonneg_left
    (positiveShort_le_poleTruncCoulomb (Λ.supercell l hl) η hη _)
    (M.charge_pos s).le

/-- Zero short repulsion across the collar gap: if `θ_in ∈ radialCoreBall S y₀ (b / 8)`,
`θ_out ∉ radialCoreBall S y₀ t` with `b ≤ t`, and `4 * r_η ≤ b`, then
`positiveShort S η (θ_out - θ_in) = 0`. -/
theorem positiveShort_cross_eq_zero_of_sep (S : Lattice) (η : NeutralSmear) {r_η b t : ℝ}
    (hη : GreenSmear r_η η.profile) (hrb : 4 * r_η ≤ b) (hbt : b ≤ t) (y₀ : Phys)
    {θ_in θ_out : Cell} (hin : θ_in ∈ radialCoreBall S y₀ (b / 8))
    (hout : θ_out ∉ radialCoreBall S y₀ t) :
    positiveShort S η (θ_out - θ_in) = 0 := by
  obtain ⟨u_in, hu_in, hproj_in⟩ := hin
  change greenProjection S u_in = θ_in at hproj_in
  obtain ⟨v_out, hproj_out⟩ : ∃ v_out : Phys, greenProjection S v_out = θ_out := by
    obtain ⟨a, rfl⟩ := toCell_surjective θ_out
    exact ⟨fromCoord S a, by change toCell (toCoord S (fromCoord S a)) = toCell a; rw [toCoord_fromCoord]⟩
  have hdiff_proj : greenProjection S (v_out - u_in) = θ_out - θ_in := by
    rw [PhysicalBoundary.greenProjection_sub, hproj_out, hproj_in]
  have hno_near : ∀ z' : Phys,
      greenProjection S z' = greenProjection S (v_out - u_in) → ¬ ‖z'‖ < 2 * r_η := by
    intro z' hz' hlt
    apply hout
    refine ⟨u_in + z', ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hu_in ⊢
      have hsub : u_in + z' - y₀ = (u_in - y₀) + z' := by abel
      rw [hsub]
      have htri := norm_add_le (u_in - y₀) z'
      linarith [hη.radius_pos]
    · change greenProjection S (u_in + z') = θ_out
      rw [projection_sum, hproj_in, hz', hdiff_proj]
      abel
  have hle0 := positiveShort_le_zero_of_no_near_lift S η hη newtonEnclosedMassLaw
    (v_out - u_in) hno_near
  rw [hdiff_proj] at hle0
  exact le_antisymm hle0 (le_max_right _ _)

private theorem chamberJoin_inl {N k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N)
    (y : SectorConfig k) (b_ext : SectorConfig m) (i : Fin k) :
    chamberJoin e (y, b_ext) (e (Sum.inl i)) = y i := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e)
    (Sum.elim y b_ext) (e (Sum.inl i)) = y i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem chamberJoin_inr {N k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N)
    (y : SectorConfig k) (b_ext : SectorConfig m) (s : Fin m) :
    chamberJoin e (y, b_ext) (e (Sum.inr s)) = b_ext s := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e)
    (Sum.elim y b_ext) (e (Sum.inr s)) = b_ext s
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- Long-range smeared move bound across `chamberJoin`: moving `k` inside slots from
`y` (`∀ i, (y i).1 ∈ radialCoreBall S y₀ t`, `t ≤ 2 * b`) to `z`
(`∀ i, (z i).1 ∈ radialCoreBall S y₀ (b / 8)`) changes `coulomb M l hl (symmetricSmearPair ...)`
by at most `(k : ℝ) * 4 * b * √(smearMass) * √(fieldEnergy (closedBall 0 (4 * b))) +
96 * A_drop * b² * k²`, evaluated at the single original configuration `chamberJoin e (y, b_ext)`. -/
theorem coulomb_smearPair_move_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (G : Cell → ℝ) (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (η : NeutralSmear) {r_η b t A_drop : ℝ}
    (hη : GreenSmear r_η η.profile) (hb : 0 < b) (hrb : 4 * r_η ≤ b) (ht2 : t ≤ 2 * b)
    (hA_nn : 0 ≤ A_drop)
    (hdrop : ∀ v w : Phys,
      |symmetricSmearPair (Λ.supercell l hl) G η (greenProjection (Λ.supercell l hl) v) -
        symmetricSmearPair (Λ.supercell l hl) G η (greenProjection (Λ.supercell l hl) w)| ≤
          A_drop * (‖v‖ ^ 2 + ‖w‖ ^ 2))
    (y₀ : Phys) {k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin (M.q * l ^ 3))
    (y z : SectorConfig k) (b_ext : SectorConfig m)
    (hy_in : ∀ i : Fin k, (y i).1 ∈ radialCoreBall (Λ.supercell l hl) y₀ t)
    (hz_in : ∀ i : Fin k, (z i).1 ∈ radialCoreBall (Λ.supercell l hl) y₀ (b / 8)) :
    let S := Λ.supercell l hl
    let K := symmetricSmearPair S G η
    let x₀ := chamberJoin e (y, b_ext)
    coulomb M l hl K (chamberJoin e (z, b_ext)) - coulomb M l hl K x₀ ≤
      (k : ℝ) * (4 * b * Real.sqrt (WardShell.smearMass η.profile)) *
        Real.sqrt (WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
          (smearChart S G η (chargeList M hl x₀) (toCoord S y₀))) +
      (96 * A_drop * b ^ 2) * (k : ℝ) ^ 2 := by
  classical
  let _ := M.fintypeSite
  intro S K x₀
  have hKeven : ∀ θ : Cell, K (-θ) = K θ := symmetricSmearPair_neg S G η
  rw [coulomb_chamberJoin_eq M l hl hKeven e z b_ext,
    coulomb_chamberJoin_eq M l hl hKeven e y b_ext]
  -- Relate `chamberPotential M hl K b_ext θ` to `doubleSmearPotential S G η (chargeList M hl x₀) θ`
  have hpot_eq (θ : Cell) :
      BlobBudget.chamberPotential M hl K b_ext θ =
        -doubleSmearPotential S G η (chargeList M hl x₀) θ -
          ∑ r : Fin k, K (θ - (y r).1) := by
    have hsnap := doubleSmearPotential_chargeList_snapshot (hl := hl) G η x₀ θ
    have hall : (∑ p : Fin (M.q * l ^ 3), K (θ - (x₀ p).1)) =
        (∑ r : Fin k, K (θ - (y r).1)) + ∑ s : Fin m, K ((b_ext s).1 - θ) := by
      rw [← e.sum_comp (fun p => K (θ - (x₀ p).1)), Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun r _ => ?_)
        (Finset.sum_congr rfl fun s _ => ?_)
      · change K (θ - (chamberJoin e (y, b_ext) (e (Sum.inl r))).1) = _
        rw [chamberJoin_inl e y b_ext r]
      · change K (θ - (chamberJoin e (y, b_ext) (e (Sum.inr s))).1) = _
        rw [chamberJoin_inr e y b_ext s, ← hKeven ((b_ext s).1 - θ), neg_sub]
    unfold BlobBudget.chamberPotential
    have hsn_def : snapshotPotential M hl K x₀ θ =
        (∑ p : Fin (M.q * l ^ 3), K (θ - (x₀ p).1)) -
          ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
            M.charge a * K (θ - toCell (toCoord S (M.nuclearPosition l j a))) := rfl
    linarith [hsnap, hsn_def, hall]
  -- Choose physical lifts in `closedBall y₀ (2 * b)` for all `y i` and `z i`
  choose uy huy_t huy_proj using hy_in
  choose uz huz_b huz_proj using hz_in
  change ∀ i : Fin k, greenProjection S (uy i) = (y i).1 at huy_proj
  change ∀ i : Fin k, greenProjection S (uz i) = (z i).1 at huz_proj
  have huy_2b (i : Fin k) : ‖uy i - y₀‖ ≤ 2 * b := by
    have h := huy_t i
    rw [mem_closedBall, dist_eq_norm] at h
    linarith
  have huz_2b (i : Fin k) : ‖uz i - y₀‖ ≤ 2 * b := by
    have h := huz_b i
    rw [mem_closedBall, dist_eq_norm] at h
    linarith
  -- Pair drop bound between any two points in `closedBall y₀ (2 * b)`
  have hK_diff_le {u₁ u₂ v₁ v₂ : Phys}
      (hu₁ : ‖u₁ - y₀‖ ≤ 2 * b) (hu₂ : ‖u₂ - y₀‖ ≤ 2 * b)
      (hv₁ : ‖v₁ - y₀‖ ≤ 2 * b) (hv₂ : ‖v₂ - y₀‖ ≤ 2 * b) :
      |K (greenProjection S u₁ - greenProjection S u₂) -
        K (greenProjection S v₁ - greenProjection S v₂)| ≤ 32 * A_drop * b ^ 2 := by
    rw [← PhysicalBoundary.greenProjection_sub, ← PhysicalBoundary.greenProjection_sub]
    have hd := hdrop (u₁ - u₂) (v₁ - v₂)
    have h1 : ‖u₁ - u₂‖ ≤ 4 * b := by
      calc ‖u₁ - u₂‖ = ‖(u₁ - y₀) - (u₂ - y₀)‖ := by congr 1; abel
        _ ≤ ‖u₁ - y₀‖ + ‖u₂ - y₀‖ := norm_sub_le _ _
        _ ≤ 4 * b := by linarith
    have h2 : ‖v₁ - v₂‖ ≤ 4 * b := by
      calc ‖v₁ - v₂‖ = ‖(v₁ - y₀) - (v₂ - y₀)‖ := by congr 1; abel
        _ ≤ ‖v₁ - y₀‖ + ‖v₂ - y₀‖ := norm_sub_le _ _
        _ ≤ 4 * b := by linarith
    have hs1 : ‖u₁ - u₂‖ ^ 2 ≤ 16 * b ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
    have hs2 : ‖v₁ - v₂‖ ^ 2 ≤ 16 * b ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by ring)
    exact hd.trans (by nlinarith)
  -- Oscillation of `doubleSmearPotential` between `uy i` and `uz i`
  let F_x₀ : ℝ := WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
    (smearChart S G η (chargeList M hl x₀) (toCoord S y₀))
  have hF_nn : 0 ≤ F_x₀ := integral_nonneg fun _ => sq_nonneg _
  have hsm_nn : 0 ≤ WardShell.smearMass η.profile := integral_nonneg fun _ => sq_nonneg _
  have hsupp_η : tsupport η.profile ⊆ closedBall 0 r_η :=
    closure_minimal (hη.support_ball.trans ball_subset_closedBall) isClosed_closedBall
  have hosc_each (i : Fin k) :
      doubleSmearPotential S G η (chargeList M hl x₀) (y i).1 -
        doubleSmearPotential S G η (chargeList M hl x₀) (z i).1 ≤
      (4 * b * Real.sqrt (WardShell.smearMass η.profile)) * Real.sqrt F_x₀ := by
    have hchart (u : Phys) :
        toCell (toCoord S y₀ + toCoord S (u - y₀)) = greenProjection S u := by
      rw [show toCoord S (u - y₀) = toCoord S u - toCoord S y₀ from Matrix.mulVec_sub _ _ _,
        add_sub_cancel]
      rfl
    have hosc_sq := doubleSmear_oscillation_sq S hG η (chargeList M hl x₀) (toCoord S y₀)
      (isCompact_closedBall (0 : Phys) (4 * b)) (h := b / 2) (by positivity)
      (y := uy i - y₀) (z := uz i - y₀)
      (by rw [mem_closedBall, dist_zero_right]; linarith [huy_2b i])
      (by rw [mem_closedBall, dist_zero_right]; linarith [huz_2b i])
      (by
        intro v hv t ht
        have ht' := hsupp_η ht
        rw [mem_closedBall, dist_zero_right] at hv ht' ⊢
        exact (norm_sub_le v t).trans (by linarith))
    rw [hchart (uy i), hchart (uz i), huy_proj i, huz_proj i] at hosc_sq
    have hrhs_eq :
        64 * (b / 2) ^ 2 * WardShell.smearMass η.profile * F_x₀ =
          ((4 * b * Real.sqrt (WardShell.smearMass η.profile)) * Real.sqrt F_x₀) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hsm_nn, Real.sq_sqrt hF_nn]
      ring
    rw [hrhs_eq] at hosc_sq
    have hnn_r : 0 ≤ (4 * b * Real.sqrt (WardShell.smearMass η.profile)) * Real.sqrt F_x₀ :=
      by positivity
    exact le_of_sq_le_sq hosc_sq hnn_r
  -- Bound inside-pair difference sum (`≤ 32 * A_drop * b² * k²`)
  have hinside_pairs :
      (∑ i : Fin k, ∑ r ∈ Finset.Iio i, K ((z i).1 - (z r).1)) -
        (∑ i : Fin k, ∑ r ∈ Finset.Iio i, K ((y i).1 - (y r).1)) ≤
      (32 * A_drop * b ^ 2) * (k : ℝ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc (∑ i : Fin k, ((∑ r ∈ Finset.Iio i, K ((z i).1 - (z r).1)) -
            ∑ r ∈ Finset.Iio i, K ((y i).1 - (y r).1)))
        = ∑ i : Fin k, ∑ r ∈ Finset.Iio i,
            (K ((z i).1 - (z r).1) - K ((y i).1 - (y r).1)) :=
          Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ i : Fin k, ∑ _r ∈ Finset.Iio i, (32 * A_drop * b ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => ?_
          rw [← huz_proj i, ← huz_proj r, ← huy_proj i, ← huy_proj r]
          exact (le_abs_self _).trans (hK_diff_le (huz_2b i) (huz_2b r) (huy_2b i) (huy_2b r))
      _ ≤ ∑ _i : Fin k, ∑ _r : Fin k, (32 * A_drop * b ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => by positivity
      _ = (32 * A_drop * b ^ 2) * (k : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- Bound `chamberPotential` difference sum
  have hpot_diff :
      (∑ i : Fin k, BlobBudget.chamberPotential M hl K b_ext (z i).1) -
        (∑ i : Fin k, BlobBudget.chamberPotential M hl K b_ext (y i).1) ≤
      (k : ℝ) * (4 * b * Real.sqrt (WardShell.smearMass η.profile)) * Real.sqrt F_x₀ +
        (64 * A_drop * b ^ 2) * (k : ℝ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hterm (i : Fin k) :
        BlobBudget.chamberPotential M hl K b_ext (z i).1 -
          BlobBudget.chamberPotential M hl K b_ext (y i).1 ≤
        (4 * b * Real.sqrt (WardShell.smearMass η.profile)) * Real.sqrt F_x₀ +
          (64 * A_drop * b ^ 2) * (k : ℝ) := by
      rw [hpot_eq (z i).1, hpot_eq (y i).1]
      have hrewrite :
          (-doubleSmearPotential S G η (chargeList M hl x₀) (z i).1 -
              ∑ r : Fin k, K ((z i).1 - (y r).1)) -
            (-doubleSmearPotential S G η (chargeList M hl x₀) (y i).1 -
              ∑ r : Fin k, K ((y i).1 - (y r).1)) =
          (doubleSmearPotential S G η (chargeList M hl x₀) (y i).1 -
            doubleSmearPotential S G η (chargeList M hl x₀) (z i).1) +
          ∑ r : Fin k, (K ((y i).1 - (y r).1) - K ((z i).1 - (y r).1)) := by
        rw [Finset.sum_sub_distrib]
        ring
      rw [hrewrite]
      have hcross_sum :
          ∑ r : Fin k, (K ((y i).1 - (y r).1) - K ((z i).1 - (y r).1)) ≤
            (64 * A_drop * b ^ 2) * (k : ℝ) := by
        calc ∑ r : Fin k, (K ((y i).1 - (y r).1) - K ((z i).1 - (y r).1))
            ≤ ∑ _r : Fin k, (32 * A_drop * b ^ 2) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [← huy_proj i, ← huy_proj r, ← huz_proj i]
              exact (le_abs_self _).trans (hK_diff_le (huy_2b i) (huy_2b r) (huz_2b i) (huy_2b r))
          _ = (32 * A_drop * b ^ 2) * (k : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
          _ ≤ (64 * A_drop * b ^ 2) * (k : ℝ) := by
              have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
              have hprod_nn : 0 ≤ A_drop * b ^ 2 * (k : ℝ) :=
                mul_nonneg (mul_nonneg hA_nn (sq_nonneg b)) hk_nn
              linarith
      linarith [hosc_each i]
    calc (∑ i : Fin k, (BlobBudget.chamberPotential M hl K b_ext (z i).1 -
            BlobBudget.chamberPotential M hl K b_ext (y i).1))
        ≤ ∑ _i : Fin k, ((4 * b * Real.sqrt (WardShell.smearMass η.profile)) * Real.sqrt F_x₀ +
            (64 * A_drop * b ^ 2) * (k : ℝ)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (k : ℝ) * (4 * b * Real.sqrt (WardShell.smearMass η.profile)) * Real.sqrt F_x₀ +
            (64 * A_drop * b ^ 2) * (k : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith

/-! ## 4. All-subset `I : Finset (Fin N)` trial comparison (`ket_insideKinetic_le_excess`) -/

private theorem insideLabels_maskChart {N : ℕ} (I : Finset (Fin N)) :
    insideLabels (maskChart I) = I := by
  classical
  ext k
  change k ∈ Finset.univ.image (fun i : Fin (innerCount I) => maskChart I (Sum.inl i)) ↔ k ∈ I
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Fintype.equivFin {k : Fin N // k ∈ I}).symm i).property
  · intro h
    exact ⟨Fintype.equivFin {k : Fin N // k ∈ I} ⟨k, h⟩, by simp [maskChart]⟩

private theorem measurableSet_labelChamber' {N : ℕ} (I : Finset (Fin N)) {U : Set Cell}
    (hU : MeasurableSet U) :
    MeasurableSet (labelChamber I U) := by
  have eqn : labelChamber I U =
      ⋂ i : Fin N, (if i ∈ I then (fun x : SectorConfig N => (x i).1) ⁻¹' U else
        (fun x : SectorConfig N => (x i).1) ⁻¹' Uᶜ) := by
    ext x
    simp only [Set.mem_iInter]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ I <;> simp [h]
  rw [eqn]
  refine MeasurableSet.iInter fun i => ?_
  split_ifs
  · exact (measurable_fst.comp (measurable_pi_apply i)) hU
  · exact (measurable_fst.comp (measurable_pi_apply i)) hU.compl

private theorem sum_indicator_labelChamber {N : ℕ} (U : Set Cell)
    (F : SectorConfig N → ℝ) (x : SectorConfig N) :
    (∑ I : Finset (Fin N), (labelChamber I U).indicator F x) = F x := by
  classical
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N => (x i).1 ∈ U
  have hiff (I : Finset (Fin N)) : x ∈ labelChamber I U ↔ A = I := by
    constructor
    · intro h; ext i; simpa [A] using h i
    · rintro rfl i; simp [A]
  simp only [Set.indicator, hiff]
  simp

private theorem continuous_localFieldEnergy {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (η : NeutralSmear)
    {O : Set Phys} (hO : IsCompact O) (p : Fin 3 → ℝ) :
    Continuous (fun x : SectorConfig (M.q * l ^ 3) =>
      WardShell.fieldEnergy O
        (smearChart (Λ.supercell l hl) E.cell.green η (chargeList M hl x) p)) := by
  let S := Λ.supercell l hl
  have hγ : Continuous (fun v : Phys => toCell (p + toCoord S v)) := by
    have hred : Continuous (toCoord S) :=
      (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    exact (continuous_pi fun i =>
      (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add hred)
  let g : SectorConfig (M.q * l ^ 3) × Phys → ℝ := fun q =>
    ‖neutralField S E.cell.green η (chargeList M hl q.1) (toCell (p + toCoord S q.2))‖ ^ 2
  have hg_cont : Continuous g :=
    ((E.cell.continuous_configurationField η).comp
      ((hγ.comp continuous_snd).prodMk continuous_fst)).norm.pow 2
  have hpar := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Phys)) (f := fun x v => g (x, v)) hg_cont hO
  refine hpar.congr fun x => ?_
  unfold WardShell.fieldEnergy
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only [g]
  have hgrad := smeared_chart_gradient S E.cell.green_eq η (chargeList M hl x) p v
  unfold smearChart
  rw [hgrad, norm_neg]

private theorem integrable_abs_coulomb_of_memH1 {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (u : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3))
    (hu : sectorMemH1 (Λ.supercell l hl) u) :
    Integrable (fun x => |coulomb M l hl E.cell.green x| * ‖u x‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)) := by
  let S := Λ.supercell l hl
  let N := M.q * l ^ 3
  have hkin_eq := sectorKinENN_of_hasDerivAt S u (hardySectorGradient S u)
    (fun i j => hasDerivAt_sectorTranslate S u hu i j)
  have hkin_lt : TraceForm.sectorKinENN S u < ⊤ := by
    rw [hkin_eq]
    exact ENNReal.ofReal_lt_top
  obtain ⟨a_cf, b_cf, _, _, hardy⟩ := E.cell.coulombFormBound
  have hG_m : AEStronglyMeasurable (coulomb M l hl E.cell.green) (fermionConfigMeasure S N) := by
    have hGe : coulomb M l hl E.cell.green =ᵐ[fermionConfigMeasure S N]
        coulomb M l hl (evenGreen E.cell.green_eq) :=
      coulomb_congr_ae M l hl (evenGreen_ae E.cell.green_eq).symm
    exact (coulomb_measurable_of M l hl
      (evenGreen_measurable E.cell.green_eq)).aestronglyMeasurable.congr hGe.symm
  refine (lintegral_ofReal_ne_top_iff_integrable
    ((continuous_abs.comp_aestronglyMeasurable hG_m).mul ((Lp.aestronglyMeasurable u).norm.pow 2))
    (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))).1 ?_
  exact ((hardy u).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hkin_lt, ENNReal.ofReal_lt_top⟩)).ne

private theorem move_potential_diff_le {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (η : NeutralSmear)
    {r_η b t K_cap A_drop : ℝ} (hη : GreenSmear r_η η.profile)
    (hb : 0 < b) (hrb : 4 * r_η ≤ b) (hbt : b ≤ t) (ht2 : t ≤ 2 * b)
    (hK : 0 ≤ K_cap) (hA_drop : 0 ≤ A_drop)
    (hdrop : ∀ v w : Phys,
      |symmetricSmearPair (Λ.supercell l hl) E.cell.green η
          (greenProjection (Λ.supercell l hl) v) -
        symmetricSmearPair (Λ.supercell l hl) E.cell.green η
          (greenProjection (Λ.supercell l hl) w)| ≤ A_drop * (‖v‖ ^ 2 + ‖w‖ ^ 2))
    (hw_nn : ∀ θ : Cell, 0 ≤ positiveShort (Λ.supercell l hl) η θ)
    (y₀ : Phys) {k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin (M.q * l ^ 3))
    (y z : SectorConfig k) (b_ext : SectorConfig m)
    (hyU : y ∈ chamberPositions (radialCoreBall (Λ.supercell l hl) y₀ t))
    (hb_out : b_ext ∈ chamberPositions (radialCoreBall (Λ.supercell l hl) y₀ t)ᶜ)
    (hz_in : ∀ i : Fin k, (z i).1 ∈ radialCoreBall (Λ.supercell l hl) y₀ (b / 8))
    (hz_short_pair : ∀ i j : Fin k, i ≠ j →
      positiveShort (Λ.supercell l hl) η ((z i).1 - (z j).1) ≤ 32 * (1 + (k : ℝ)) / b)
    (hk_le_K : (k : ℝ) ≤ K_cap) {V_split : SectorConfig (M.q * l ^ 3) → ℝ} {c_const : ℝ}
    (hV_split_eq : ∀ x : SectorConfig (M.q * l ^ 3),
      V_split x = coulomb M l hl (symmetricSmearPair (Λ.supercell l hl) E.cell.green η) x +
        coulomb M l hl (positiveShort (Λ.supercell l hl) η) x + c_const) :
    let S := Λ.supercell l hl
    let w := positiveShort S η
    let W_nuc := shortNuclearPotential M hl w
    let C_osc : ℝ := 4 * b * Real.sqrt (WardShell.smearMass η.profile)
    let F_y : ℝ := WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
      (smearChart S E.cell.green η (chargeList M hl (chamberJoin e (y, b_ext))) (toCoord S y₀))
    V_split (chamberJoin e (z, b_ext)) - V_split (chamberJoin e (y, b_ext)) ≤
      (∑ i : Fin k, W_nuc (y i).1) +
      ((32 / b) + 96 * A_drop * b ^ 2) * ((1 + K_cap) ^ 3) +
      (C_osc * K_cap) * Real.sqrt F_y := by
  classical
  let _ := M.fintypeSite
  intro S w W_nuc C_osc F_y
  have hWnuc_nn : ∀ θ, 0 ≤ W_nuc θ := (shortNuclearPotential_data M hl η hη).2
  rw [hV_split_eq (chamberJoin e (z, b_ext)), hV_split_eq (chamberJoin e (y, b_ext))]
  have hlong := coulomb_smearPair_move_le E.cell.green E.cell.green_eq η hη hb hrb ht2
    hA_drop hdrop y₀ e y z b_ext hyU hz_in
  have hw_even : ∀ θ : Cell, w (-θ) = w θ := positiveShort_neg S η
  have hshort_z := coulomb_chamberJoin_eq M l hl hw_even e z b_ext
  have hshort_y := coulomb_chamberJoin_eq M l hl hw_even e y b_ext
  have hz_pairs :
      (∑ i : Fin k, ∑ r ∈ Finset.Iio i, w ((z i).1 - (z r).1)) ≤
        (32 / b) * ((1 + (k : ℝ)) ^ 3) := by
    calc (∑ i : Fin k, ∑ r ∈ Finset.Iio i, w ((z i).1 - (z r).1))
        ≤ ∑ i : Fin k, ∑ r ∈ Finset.Iio i, (32 * (1 + (k : ℝ)) / b) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r hr =>
            hz_short_pair i r (Finset.mem_Iio.mp hr).ne'
      _ ≤ ∑ _i : Fin k, ∑ _r : Fin k, (32 * (1 + (k : ℝ)) / b) :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => by positivity
      _ = (k : ℝ) ^ 2 * (32 * (1 + (k : ℝ)) / b) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (1 + (k : ℝ)) ^ 2 * (32 * (1 + (k : ℝ)) / b) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) (by linarith) 2) (by positivity)
      _ = (32 / b) * ((1 + (k : ℝ)) ^ 3) := by ring
  have hz_pot_le :
      (∑ i : Fin k, BlobBudget.chamberPotential M hl w b_ext (z i).1) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    have hcross0 (s : Fin m) : w ((b_ext s).1 - (z i).1) = 0 :=
      positiveShort_cross_eq_zero_of_sep S η hη hrb hbt y₀ (hz_in i) (hb_out s)
    unfold BlobBudget.chamberPotential
    simp only [hcross0, Finset.sum_const_zero, zero_sub, neg_nonpos]
    exact hWnuc_nn (z i).1
  have hy_pairs_nn :
      0 ≤ ∑ i : Fin k, ∑ r ∈ Finset.Iio i, w ((y i).1 - (y r).1) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw_nn _
  have hy_pot_ge :
      -(∑ i : Fin k, W_nuc (y i).1) ≤
        ∑ i : Fin k, BlobBudget.chamberPotential M hl w b_ext (y i).1 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold BlobBudget.chamberPotential W_nuc shortNuclearPotential
    have hcr_nn : 0 ≤ ∑ s : Fin m, w ((b_ext s).1 - (y i).1) :=
      Finset.sum_nonneg fun _ _ => hw_nn _
    linarith
  have hshort_diff :
      coulomb M l hl w (chamberJoin e (z, b_ext)) -
        coulomb M l hl w (chamberJoin e (y, b_ext)) ≤
      (32 / b) * ((1 + (k : ℝ)) ^ 3) + ∑ i : Fin k, W_nuc (y i).1 := by
    rw [hshort_z, hshort_y]
    linarith
  have hk2_le : (k : ℝ) ^ 2 ≤ (1 + K_cap) ^ 3 := by
    have h1 : (k : ℝ) ^ 2 ≤ (1 + K_cap) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) (by linarith) 2
    have h2 : (1 + K_cap) ^ 2 ≤ (1 + K_cap) ^ 3 := by
      have : 1 ≤ 1 + K_cap := by linarith
      nlinarith [sq_nonneg (1 + K_cap)]
    exact h1.trans h2
  have hk3_le : (1 + (k : ℝ)) ^ 3 ≤ (1 + K_cap) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hF0 : 0 ≤ Real.sqrt F_y := Real.sqrt_nonneg _
  have hCosc_nn : 0 ≤ C_osc := by dsimp [C_osc]; positivity
  have hosc_k : (k : ℝ) * C_osc * Real.sqrt F_y ≤ (C_osc * K_cap) * Real.sqrt F_y := by
    have : (k : ℝ) * C_osc ≤ C_osc * K_cap := by nlinarith
    exact mul_le_mul_of_nonneg_right this hF0
  have hdrop_k : (96 * A_drop * b ^ 2) * (k : ℝ) ^ 2 ≤
      (96 * A_drop * b ^ 2) * ((1 + K_cap) ^ 3) :=
    mul_le_mul_of_nonneg_left hk2_le (by positivity)
  have hshort_k : (32 / b) * ((1 + (k : ℝ)) ^ 3) ≤ (32 / b) * ((1 + K_cap) ^ 3) :=
    mul_le_mul_of_nonneg_left hk3_le (by positivity)
  dsimp only [C_osc, F_y] at hosc_k ⊢
  linarith

private theorem chamber_subset_trial_le {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (η : NeutralSmear)
    {r_η b t ℓ K_cap C_bump A_drop : ℝ}
    (hη : GreenSmear r_η η.profile) (hb : 0 < b) (hrb : 4 * r_η ≤ b)
    (hbt : b ≤ t) (ht2 : t ≤ 2 * b) (hℓ : 0 < ℓ) (hK : 0 ≤ K_cap)
    (hC_bump : 0 ≤ C_bump) (hA_drop : 0 ≤ A_drop)
    (y₀ : Phys)
    (hbumps : ∀ k : ℕ, ∃ (f : Fin k → C(Cell, ℝ)) (df : Fin k → Fin 3 → C(Cell, ℝ)),
      (∀ (r : Fin k) (θ : Cell), θ ∉ radialCoreBall (Λ.supercell l hl) y₀ (b / 8) → f r θ = 0) ∧
      (∀ (r : Fin k) (d : Fin 3) (θ : Cell),
        θ ∉ radialCoreBall (Λ.supercell l hl) y₀ (b / 8) → df r d θ = 0) ∧
      (∀ (r : Fin k) (d : Fin 3) (θ : Cell) (τ₀ : ℝ),
        HasDerivAt (fun τ : ℝ => f r (toCell (toCoord (Λ.supercell l hl)
          (τ • EuclideanSpace.single d 1)) + θ))
          (df r d (toCell (toCoord (Λ.supercell l hl)
            (τ₀ • EuclideanSpace.single d 1)) + θ)) τ₀) ∧
      (∀ r r' : Fin k, (∫ θ, f r θ * f r' θ ∂cellMeasure (Λ.supercell l hl)) =
        if r = r' then 1 else 0) ∧
      ((∑ d : Fin 3, ∑ r : Fin k, ∫ θ, (df r d θ) ^ 2 ∂cellMeasure (Λ.supercell l hl)) ≤
        C_bump * ((1 + (k : ℝ)) ^ 3 / b ^ 2)) ∧
      (∀ x : Fin k → Cell, boxSlater (fun r => (f r : Cell → ℝ)) x ≠ 0 →
        (∀ i : Fin k, x i ∈ radialCoreBall (Λ.supercell l hl) y₀ (b / 8)) ∧
        (∀ i j : Fin k, i ≠ j →
          positiveShort (Λ.supercell l hl) η (x i - x j) ≤ 32 * (1 + (k : ℝ)) / b)))
    (hdrop : ∀ v w : Phys,
      |symmetricSmearPair (Λ.supercell l hl) E.cell.green η
          (greenProjection (Λ.supercell l hl) v) -
        symmetricSmearPair (Λ.supercell l hl) E.cell.green η
          (greenProjection (Λ.supercell l hl) w)| ≤ A_drop * (‖v‖ ^ 2 + ‖w‖ ^ 2))
    (hw_nn : ∀ θ : Cell, 0 ≤ positiveShort (Λ.supercell l hl) η θ)
    {n₀ : ℕ} (hE₀_min : ∀ m, E.cell.levels.energy n₀ ≤ E.cell.levels.energy m)
    (hE₀_eq : E.cell.levels.energy n₀ = E.groundEnergy)
    {V_split : SectorConfig (M.q * l ^ 3) → ℝ} {c_const : ℝ}
    (hV_split_meas : Measurable V_split)
    (hV_split_sym : ∀ (x : SectorConfig (M.q * l ^ 3)) (σ : Equiv.Perm (Fin (M.q * l ^ 3))),
      V_split (x ∘ σ) = V_split x)
    (hV_ae : coulomb M l hl E.cell.green =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)]
      V_split)
    (hV_split_eq : ∀ x : SectorConfig (M.q * l ^ 3),
      V_split x = coulomb M l hl (symmetricSmearPair (Λ.supercell l hl) E.cell.green η) x +
        coulomb M l hl (positiveShort (Λ.supercell l hl) η) x + c_const)
    (Φ : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3))
    (hΦF : Φ ∈ FermionSpace (Λ.supercell l hl) (M.q * l ^ 3))
    (hΦ1 : sectorMemH1 (Λ.supercell l hl) Φ)
    (hcollar : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3),
      ∀ (p : Fin (M.q * l ^ 3)) (pos : Phys),
        (Λ.supercell l hl).lift id pos = (x p).1 → |‖pos - y₀‖ - t| ≤ ℓ → Φ x = 0)
    (hcap : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3),
      Φ x ≠ 0 → taggedCount (radialCoreBall (Λ.supercell l hl) y₀ t) x ≤ K_cap)
    (hV_abs_int : Integrable (fun x => |V_split x| * ‖Φ x‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)))
    (hV_int : Integrable (fun x => V_split x * ‖Φ x‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)))
    (hWnuc_sum_int : Integrable
      (fun x => (∑ p : Fin (M.q * l ^ 3),
        (radialCoreBall (Λ.supercell l hl) y₀ t).indicator (fun _ => (1 : ℝ)) (x p).1 *
          shortNuclearPotential M hl (positiveShort (Λ.supercell l hl) η) (x p).1) * ‖Φ x‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)))
    (I : Finset (Fin (M.q * l ^ 3))) :
    let S := Λ.supercell l hl
    let N := M.q * l ^ 3
    let ρ := fermionConfigMeasure S N
    let U := radialCoreBall S y₀ t
    let W_nuc := shortNuclearPotential M hl (positiveShort S η)
    let F_loc : SectorConfig N → ℝ := fun x =>
      WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
        (smearChart S E.cell.green η (chargeList M hl x) (toCoord S y₀))
    let C_osc : ℝ := 4 * b * Real.sqrt (WardShell.smearMass η.profile)
    let B_const : ℝ := ((1 / 2 : ℝ) * (C_bump / b ^ 2) + (32 / b) + 96 * A_drop * b ^ 2) *
      ((1 + K_cap) ^ 3)
    E.groundEnergy * (∫ x, (labelChamber I U).indicator (fun x => ‖Φ x‖ ^ 2) x ∂ρ) ≤
      B_const * (∫ x, (labelChamber I U).indicator (fun x => ‖Φ x‖ ^ 2) x ∂ρ) +
      (1 / 2 : ℝ) * (∫ x, (labelChamber I U).indicator
        (fun x => ∑ p : Fin N, Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S Φ p d x‖ ^ 2) x ∂ρ) +
      (∫ x, (labelChamber I U).indicator (fun x => V_split x * ‖Φ x‖ ^ 2) x ∂ρ) +
      (∫ x, (labelChamber I U).indicator
        (fun x => (∑ p : Fin N, U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1) *
          ‖Φ x‖ ^ 2) x ∂ρ) +
      (C_osc * K_cap) * (∫ x, (labelChamber I U).indicator
        (fun x => Real.sqrt (F_loc x) * ‖Φ x‖ ^ 2) x ∂ρ) := by
  classical
  let _ := M.fintypeSite
  intro S N ρ U W_nuc F_loc C_osc B_const
  have hU : MeasurableSet U := measurableSet_radialCoreBall S y₀ t
  have hΦ_sq_int : Integrable (fun x => ‖Φ x‖ ^ 2) ρ := L2_integrable_norm_sq Φ
  have hgrad_sq_int (p : Fin N) (d : Fin 3) :
      Integrable (fun x => ‖hardySectorGradient S Φ p d x‖ ^ 2) ρ :=
    L2_integrable_norm_sq (hardySectorGradient S Φ p d)
  have hsqrtF_cont : Continuous (fun x => Real.sqrt (F_loc x)) :=
    Real.continuous_sqrt.comp
      (continuous_localFieldEnergy E η (isCompact_closedBall (0 : Phys) (4 * b)) (toCoord S y₀))
  obtain ⟨M_F, hM_F⟩ := isCompact_univ.exists_bound_of_continuousOn hsqrtF_cont.continuousOn
  have hsqrtF_int : Integrable (fun x => Real.sqrt (F_loc x) * ‖Φ x‖ ^ 2) ρ :=
    hΦ_sq_int.bdd_mul hsqrtF_cont.aestronglyMeasurable
      (ae_of_all _ fun x => hM_F x (mem_univ x))
  let k := innerCount I
  let m := outerCount I
  let e := maskChart I
  have he_labels : insideLabels e = I := insideLabels_maskChart I
  let μ_k := fermionConfigMeasure S k
  let ν_m := fermionConfigMeasure S m
  have mp_e := chamberJoin_preserving S e
  have hw_mult_pos : 0 < BlobBudget.windowMultiplicity e := BlobBudget.windowMultiplicity_pos e
  obtain ⟨f_row, df_row, hf_out, hdf_out, hdf_deriv, horth, hgrad_bump, hslater⟩ := hbumps k
  have hU_sub : radialCoreBall S y₀ (b / 8) ⊆ U :=
    radialCoreBall_mono S (by rw [dist_self]; linarith)
  have hf_suppU (r : Fin k) (θ : Cell) (hθ : θ ∉ U) : f_row r θ = 0 :=
    hf_out r θ fun h => hθ (hU_sub h)
  have hdf_suppU (r : Fin k) (d : Fin 3) (θ : Cell) (hθ : θ ∉ U) : df_row r d θ = 0 :=
    hdf_out r d θ fun h => hθ (hU_sub h)
  have hext_collar : ∀ᵐ y ∂μ_k, ∀ (i : Fin m), ∀ᵐ b_ext ∂ν_m, ∀ pos : Phys,
      S.lift id pos = (b_ext i).1 → |‖pos - y₀‖ - t| ≤ ℓ →
      exteriorSection S e Φ y b_ext = 0 := by
    have hpull := Measure.ae_ae_of_ae_prod (mp_e.quasiMeasurePreserving.ae hcollar)
    filter_upwards [exteriorSection_memLp_ae S e Φ, hpull] with y ⟨_, hrep, _⟩ hy
    intro i
    filter_upwards [hrep, hy] with b_ext hb_rep hcol pos hpos hc
    have hslot : (chamberJoin e (y, b_ext) (e (Sum.inr i))).1 = (b_ext i).1 :=
      congrArg Prod.fst (chamberJoin_inr e y b_ext i)
    exact hb_rep.trans (hcol (e (Sum.inr i)) pos (hpos.trans hslot.symm) hc)
  have hcol_deriv : ∀ᵐ y ∂μ_k, ∀ (i : Fin m) (d : Fin 3),
      HasDerivAt
        (fun r => sectorTranslate S (sectorAxis i d r)
          (preparedKet S (chamberColumn S e U Φ y)))
        (preparedKet S (chamberColumn S e U
          (hardySectorGradient S Φ (e (Sum.inr i)) d) y)) 0 := by
    have hcol_grad : ∀ᵐ y ∂μ_k, ∀ (i : Fin m) (d : Fin 3),
        preparedKet S (chamberColumn S e U (hardySectorGradient S Φ (e (Sum.inr i)) d) y) =
          if y ∈ chamberPositions U then
            weightMul S (exteriorCutWeight U) (measurable_exteriorCutWeight hU) 1
              (abs_exteriorCutWeight_le U)
              (exteriorSection S e (hardySectorGradient S Φ (e (Sum.inr i)) d) y)
          else 0 :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun d =>
        preparedKet_chamberColumn_eq_exteriorCutWeight S e U hU
          (hardySectorGradient S Φ (e (Sum.inr i)) d)
    filter_upwards [preparedKet_chamberColumn_eq_exteriorCutWeight S e U hU Φ,
      hcol_grad, exteriorSection_H1_data S e Φ hΦ1, hext_collar]
      with y hcol_u hcol_d ⟨_, hdata⟩ hcol_sec i d
    rw [hcol_u, hcol_d i d]
    by_cases hy : y ∈ chamberPositions U
    · simp only [hy, ↓reduceIte]
      refine hasDerivAt_translate_weight S
        (exteriorSection S e Φ y)
        (exteriorSection S e (hardySectorGradient S Φ (e (Sum.inr i)) d) y)
        i d ((hdata i d).2.2.2)
        (exteriorCutWeight U) (measurable_exteriorCutWeight hU) 1 (abs_exteriorCutWeight_le U) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hℓ] with r hr
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
      have pres := sectorDisplace_preserving (N := m) S (sectorAxis i d r)
      filter_upwards [pres.quasiMeasurePreserving.ae (hcol_sec i)] with b_ext hb_sec hne
      exact exteriorCutWeight_sectorDisplace_eq S y₀ t ℓ i d hr.le b_ext
        fun pos hpos hc => hne (hb_sec pos hpos hc)
    · simp only [hy, ↓reduceIte, map_zero]
      exact hasDerivAt_const (0 : ℝ) (0 : SpaceSpinL2 S m)
  have hgrad_col_ae : ∀ᵐ y ∂μ_k, ∀ (i : Fin m) (d : Fin 3),
      let D := hardySectorGradient S Φ (e (Sum.inr i)) d
      (∀ᵐ b_ext ∂ν_m,
        b_ext ∉ chamberPositions Uᶜ → preparedKet S (chamberColumn S e U D y) b_ext = 0) ∧
      ‖preparedKet S (chamberColumn S e U D y)‖ ^ 2 =
        ∫ b_ext, ‖chamberColumn S e U D y b_ext‖ ^ 2 ∂ν_m :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun d =>
      (preparedKet_chamberColumn_ae S e U hU
        (hardySectorGradient S Φ (e (Sum.inr i)) d)).mono
        fun _ ⟨_, _, hs, hn⟩ => ⟨hs, hn⟩
  have hV_prod_int : Integrable
      (fun q : SectorConfig k × SectorConfig m =>
        |V_split (chamberJoin e q)| * ‖chamberColumn S e U Φ q.1 q.2‖ ^ 2)
      (μ_k.prod ν_m) := by
    have hpull := mp_e.integrable_comp_of_integrable hV_abs_int
    refine hpull.mono'
      ((hV_split_meas.abs.comp (chamberJoin e).measurable).aestronglyMeasurable.mul
        ((measurable_chamberColumn S e U hU Φ).aestronglyMeasurable.norm.pow 2))
      (ae_of_all _ fun q => ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_nonneg (sq_nonneg ‖chamberColumn S e U Φ q.1 q.2‖)]
    by_cases hq : q ∈ chamberPositions U ×ˢ chamberPositions Uᶜ
    · simp only [chamberColumn, Prod.mk.eta, Set.indicator_of_mem hq, le_refl]
    · simp only [chamberColumn, Prod.mk.eta, Set.indicator_of_notMem hq, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hF_prod_int : Integrable
      (fun q : SectorConfig k × SectorConfig m =>
        Real.sqrt (F_loc (chamberJoin e q)) * ‖chamberColumn S e U Φ q.1 q.2‖ ^ 2)
      (μ_k.prod ν_m) := by
    have hpull := mp_e.integrable_comp_of_integrable hsqrtF_int
    refine hpull.mono'
      ((hsqrtF_cont.measurable.comp (chamberJoin e).measurable).aestronglyMeasurable.mul
        ((measurable_chamberColumn S e U hU Φ).aestronglyMeasurable.norm.pow 2))
      (ae_of_all _ fun q => ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (sq_nonneg ‖chamberColumn S e U Φ q.1 q.2‖)]
    by_cases hq : q ∈ chamberPositions U ×ˢ chamberPositions Uᶜ
    · simp only [chamberColumn, Prod.mk.eta, Set.indicator_of_mem hq, le_refl]
    · simp only [chamberColumn, Prod.mk.eta, Set.indicator_of_notMem hq, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hmem_iff (y : SectorConfig k) (b_ext : SectorConfig m) :
      chamberJoin e (y, b_ext) ∈ labelChamber I U ↔
        (y, b_ext) ∈ chamberPositions U ×ˢ chamberPositions Uᶜ := by
    have h := chamberJoin_mem_labelChamber e U (y, b_ext)
    rwa [he_labels] at h
  have hcap_prod : ∀ᵐ y ∂μ_k, ∀ᵐ b_ext ∂ν_m,
      chamberColumn S e U Φ y b_ext ≠ 0 → (k : ℝ) ≤ K_cap := by
    have hpull := Measure.ae_ae_of_ae_prod (mp_e.quasiMeasurePreserving.ae hcap)
    filter_upwards [hpull] with y hy
    filter_upwards [hy] with b_ext hb_cap hne
    have hmem : (y, b_ext) ∈ chamberPositions U ×ˢ chamberPositions Uᶜ := by
      by_contra hnot
      have hnot' : ¬(y ∈ chamberPositions U ∧ b_ext ∈ chamberPositions Uᶜ) := hnot
      exact hne (by simp [chamberColumn, hnot'])
    have hΦ_ne : Φ (chamberJoin e (y, b_ext)) ≠ 0 := by
      intro h0
      exact hne (by simp [chamberColumn, hmem.1, hmem.2, h0])
    have hlab : chamberJoin e (y, b_ext) ∈ labelChamber I U := (hmem_iff y b_ext).2 hmem
    have hcnt_eq : taggedCount U (chamberJoin e (y, b_ext)) = (k : ℝ) := by
      have hfilt : (Finset.univ.filter fun p : Fin N =>
          (chamberJoin e (y, b_ext) p).1 ∈ U) = I := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlab p
      change (((Finset.univ.filter fun p : Fin N =>
        (chamberJoin e (y, b_ext) p).1 ∈ U).card : ℕ) : ℝ) =
        (Fintype.card {p : Fin N // p ∈ I} : ℝ)
      rw [hfilt, Fintype.card_coe]
    rw [← hcnt_eq]
    exact hb_cap hΦ_ne
  let p_one : SectorConfig k → ℝ := fun _ => (1 : ℝ)
  let f_const : SectorConfig k → Fin k → C(Cell, ℝ) := fun _ => f_row
  have hww := weightedWindow_weighted S e U hU Φ hΦF p_one (fun _ => zero_le_one) f_const
    (fun _ _ r θ hθ => hf_suppU r θ hθ)
  have hwedge_sec := fixedSpinSlater_chamber_wedge_sectors S e U hU Φ hΦF
  have hslice_ineq : ∀ᵐ y ∂μ_k,
      E.groundEnergy * (∫ b_ext, ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) ≤
        B_const * (∫ b_ext, ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) +
        (1 / 2 : ℝ) * (∑ i : Fin m, ∑ d : Fin 3,
          ∫ b_ext, ‖chamberColumn S e U
            (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m) +
        (∫ b_ext, V_split (chamberJoin e (y, b_ext)) *
          ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) +
        (∫ b_ext, (if y ∈ chamberPositions U then ∑ i : Fin k, W_nuc (y i).1 else 0) *
          ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) +
        (C_osc * K_cap) * (∫ b_ext, Real.sqrt (F_loc (chamberJoin e (y, b_ext))) *
          ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) := by
    filter_upwards [preparedKet_chamberColumn_ae S e U hU Φ,
      preparedKet_chamberColumn_fermionic_ae S e U hU Φ hΦF,
      hgrad_col_ae, hcol_deriv, hww, hwedge_sec,
      hV_prod_int.prod_right_ae, hF_prod_int.prod_right_ae, hcap_prod]
      with y ⟨hcol_Lp, hcol_rep, hcol_supp, hcol_norm⟩ hcol_ferm hgrad_col hDext
        hww_y hwedge_y hV_b_int hF_b_int hcap_b
    by_cases hyU : y ∈ chamberPositions U
    swap
    · have hcol_zero (b_ext : SectorConfig m) : chamberColumn S e U Φ y b_ext = 0 := by
        simp [chamberColumn, hyU]
      simp only [hcol_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, integral_zero, add_zero, zero_add]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    let old := fun i : Fin k => (y i).2
    let φ_cont := fixedSpinSlater old f_row
    let φ : SpaceSpinL2 S k := continuousSectorLp S φ_cont
    let col : SpaceSpinL2 S m := preparedKet S (chamberColumn S e U Φ y)
    let W_y : SpaceSpinL2 S N := chamberWedge S (insideLabels e) (chamberTensor S e φ col)
    have hW_ferm : W_y ∈ FermionSpace S N := chamberWedge_fermionic S (insideLabels e) _
    have hW_sec : W_y ∈ E.cell.trace.space S := by rwa [E.unrestricted]
    have hW_eq_prep : preparedKet S (weightedWindowExtension S e U Φ p_one f_const y) = W_y := by
      have h := preparedKet_weightedWindowExtension_eq S e U Φ p_one f_const y hcol_rep
      simpa only [p_one, Real.sqrt_one, Complex.ofReal_one, one_smul, f_const] using h
    obtain ⟨w_alt, _, _, hw_alt_rep, hw_alt_norm, _⟩ := hwedge_y f_row horth hf_suppU
    have hww_ext_eq : weightedWindowExtension S e U Φ p_one f_const y =
        chamberWaveExtension S e U Φ y
          (fun z => (fixedSpinTrial (fun i => (y i).2) (boxSlater (fun i => f_row i)) z : ℂ)) := by
      funext x
      simp only [weightedWindowExtension, p_one, Real.sqrt_one, Complex.ofReal_one,
        one_mul, f_const]
    have hW_ae : ⇑W_y =ᵐ[ρ] weightedWindowExtension S e U Φ p_one f_const y := by
      have hprep_eq : W_y = w_alt := by
        rw [← hW_eq_prep]
        exact preparedKet_eq_of_ae S (hw_alt_rep.trans hww_ext_eq.symm.eventuallyEq)
      rw [hprep_eq]
      exact hw_alt_rep.trans hww_ext_eq.symm.eventuallyEq
    have hW_norm : ‖W_y‖ ^ 2 =
        BlobBudget.windowMultiplicity e * ∫ b_ext, ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m := by
      have hprep_eq : W_y = w_alt := by
        rw [← hW_eq_prep]
        exact preparedKet_eq_of_ae S (hw_alt_rep.trans hww_ext_eq.symm.eventuallyEq)
      rw [hprep_eq, hw_alt_norm]
      rfl
    let D_in : Fin k → Fin 3 → SpaceSpinL2 S k :=
      fun i d => continuousSectorLp S (fixedSpinSlaterGrad old f_row df_row i d)
    let D_ext : Fin m → Fin 3 → SpaceSpinL2 S m :=
      fun i d => preparedKet S (chamberColumn S e U
        (hardySectorGradient S Φ (e (Sum.inr i)) d) y)
    have hφ_supp : ∀ᵐ z' ∂μ_k, z' ∉ chamberPositions U → φ z' = 0 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ_k φ_cont] with z' hz' hout
      exact hz'.trans (fixedSpinSlater_eq_zero_outside old f_row hf_suppU hout)
    have hDin_supp (i : Fin k) (d : Fin 3) :
        ∀ᵐ z' ∂μ_k, z' ∉ chamberPositions U → D_in i d z' = 0 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ_k
        (fixedSpinSlaterGrad old f_row df_row i d)] with z' hz' hout
      exact hz'.trans (fixedSpinSlaterGrad_eq_zero_outside old f_row df_row i d
        hf_suppU (fun r θ hθ => hdf_suppU r d θ hθ) hout)
    have hDin_deriv : ∀ i d,
        HasDerivAt (fun τ => sectorTranslate S (sectorAxis i d τ) φ) (D_in i d) 0 :=
      fun i d => (hasDerivAt_sectorTranslate_fixedSpinSlater S old f_row df_row hdf_deriv).2 i d |>.2
    have hW_kinENN := sectorKinENN_chamberWedge_tensor S e U φ col D_in D_ext
      (fixedSpinSlater_mem_fermionSpace S old f_row) hcol_ferm
      hφ_supp hcol_supp hDin_deriv hDext hDin_supp (fun i d => (hgrad_col i d).1)
    have hW_H1 : sectorMemH1 S W_y :=
      sectorMemH1_of_kinENN W_y (by rw [hW_kinENN]; exact ENNReal.ofReal_ne_top)
    have hW_kin_re : (sectorKin S W_y W_y).re =
        BlobBudget.windowMultiplicity e *
          ((1 / 2 : ℝ) * (∫ b_ext, ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) *
            (∑ d : Fin 3, ∑ r : Fin k, ∫ θ, (df_row r d θ) ^ 2 ∂cellMeasure S) +
           (1 / 2 : ℝ) * ∑ i : Fin m, ∑ d : Fin 3,
            ∫ b_ext, ‖chamberColumn S e U
              (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m) := by
      rw [TraceForm.sectorKin_re_eq S W_y (by rw [hW_kinENN]; exact ENNReal.ofReal_ne_top),
        hW_kinENN]
      have hφ_norm : ‖φ‖ ^ 2 = 1 := norm_fixedSpinSlater_sq S old f_row horth
      have hDin_sum :
          (∑ i : Fin k, ∑ d : Fin 3, ‖D_in i d‖ ^ 2) =
            ∑ d : Fin 3, ∑ r : Fin k, ∫ θ, (df_row r d θ) ^ 2 ∂cellMeasure S := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ =>
          sum_norm_fixedSpinSlaterGrad_sq S old f_row df_row d horth
      have hDext_sum :
          (∑ i : Fin m, ∑ d : Fin 3, ‖D_ext i d‖ ^ 2) =
            ∑ i : Fin m, ∑ d : Fin 3,
              ∫ b_ext, ‖chamberColumn S e U
                (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => (hgrad_col i d).2
      have hnn_in : 0 ≤ (1 / 2 : ℝ) * (BlobBudget.windowMultiplicity e *
          (‖col‖ ^ 2 * (∑ i : Fin k, ∑ d : Fin 3, ‖D_in i d‖ ^ 2) +
           ‖φ‖ ^ 2 * (∑ i : Fin m, ∑ d : Fin 3, ‖D_ext i d‖ ^ 2))) := by
        have := hw_mult_pos.le
        have : 0 ≤ ∑ i : Fin k, ∑ d : Fin 3, ‖D_in i d‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have : 0 ≤ ∑ i : Fin m, ∑ d : Fin 3, ‖D_ext i d‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
      rw [ENNReal.toReal_ofReal hnn_in, hφ_norm, one_mul, hcol_norm, hDin_sum, hDext_sum]
      ring
    have hW_Vint := integrable_abs_coulomb_of_memH1 E W_y hW_H1
    have hmin_W := E.countFormEnergy_ge_minimum n₀ hE₀_min W_y hW_sec hW_H1 hW_Vint
    rw [hE₀_eq, GroundCell.countFormEnergy] at hmin_W
    have hV_W_eq :
        (∫ x, coulomb M l hl E.cell.green x * ‖W_y x‖ ^ 2 ∂ρ) =
          ∫ x, V_split x * ‖W_y x‖ ^ 2 ∂ρ :=
      integral_congr_ae (hV_ae.mono fun x hx => by dsimp only; rw [hx])
    have hW_Vsplit_abs : Integrable (fun x => |V_split x| * ‖W_y x‖ ^ 2) ρ :=
      hW_Vint.congr (hV_ae.mono fun x hx => by dsimp only; rw [hx])
    let V_pos : SectorConfig N → ℝ := fun x => max (V_split x) 0
    let V_neg : SectorConfig N → ℝ := fun x => max (-V_split x) 0
    have hVp_lt : (∫⁻ x, ENNReal.ofReal (V_pos x * ‖W_y x‖ ^ 2) ∂ρ) < ⊤ := by
      refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_).trans_lt
        ((ofReal_integral_eq_lintegral_ofReal hW_Vsplit_abs
          (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))) ▸ ENNReal.ofReal_lt_top)
      exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (sq_nonneg _)
    have hVn_lt : (∫⁻ x, ENNReal.ofReal (V_neg x * ‖W_y x‖ ^ 2) ∂ρ) < ⊤ := by
      refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_).trans_lt
        ((ofReal_integral_eq_lintegral_ofReal hW_Vsplit_abs
          (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))) ▸ ENNReal.ofReal_lt_top)
      exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (sq_nonneg _)
    have hparts_W := (TraceForm.integral_mul_of_parts V_split
      hV_split_meas.aestronglyMeasurable W_y hVp_lt.ne hVn_lt.ne).2
    have hww_pos := hww_y V_pos (hV_split_meas.max measurable_const)
      (fun _ => le_max_right _ _) (fun x σ => by simp [V_pos, hV_split_sym x σ])
    have hww_neg := hww_y V_neg (hV_split_meas.neg.max measurable_const)
      (fun _ => le_max_right _ _) (fun x σ => by simp [V_neg, hV_split_sym x σ])
    have hW_lin_eq (V₀ : SectorConfig N → ℝ) :
        (∫⁻ x, ENNReal.ofReal (V₀ x * ‖W_y x‖ ^ 2) ∂ρ) =
          ∫⁻ x, ENNReal.ofReal (V₀ x * ‖weightedWindowExtension S e U Φ p_one f_const y x‖ ^ 2) ∂ρ :=
      lintegral_congr_ae (hW_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [← hW_lin_eq V_pos] at hww_pos
    rw [← hW_lin_eq V_neg] at hww_neg
    simp only [p_one, ENNReal.ofReal_one, one_mul] at hww_pos hww_neg
    let wave_sq (z : SectorConfig k) : ℝ :=
      ‖(fixedSpinTrial old (boxSlater (fun i => f_row i)) z : ℂ)‖ ^ 2
    have hwave_int : Integrable wave_sq μ_k := fixedSpinSlater_sq_integrable S old f_row
    have hwave_mass : (∫ z, wave_sq z ∂μ_k) = 1 := by
      have hrep := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ_k φ_cont
      have h1 : (∫ z, ‖φ z‖ ^ 2 ∂μ_k) = ‖φ‖ ^ 2 := L2_integral_norm_sq φ
      rw [norm_fixedSpinSlater_sq S old f_row horth] at h1
      exact (integral_congr_ae (hrep.mono fun z hz => by
        dsimp only [wave_sq]; rw [hz]; rfl)).symm.trans h1
    have hwave_meas : Measurable wave_sq := (φ_cont.continuous.measurable).norm.pow_const 2
    let col_sq (b_ext : SectorConfig m) : ℝ := ‖chamberColumn S e U Φ y b_ext‖ ^ 2
    have hcol_sq_int : Integrable col_sq ν_m :=
      (memLp_two_iff_integrable_sq_norm hcol_Lp.aestronglyMeasurable).1 hcol_Lp
    have hcol_sq_meas : Measurable col_sq :=
      ((measurable_chamberColumn S e U hU Φ).comp
        (measurable_const.prodMk measurable_id)).norm.pow_const 2
    have hprod_lin (V₀ : SectorConfig N → ℝ) (hV₀m : Measurable V₀) :
        (∫⁻ z, ∫⁻ b_ext, ENNReal.ofReal (V₀ (chamberJoin e (z, b_ext)) *
            (wave_sq z * col_sq b_ext)) ∂ν_m ∂μ_k) =
          ∫⁻ q : SectorConfig k × SectorConfig m,
            ENNReal.ofReal (V₀ (chamberJoin e q) * (wave_sq q.1 * col_sq q.2)) ∂(μ_k.prod ν_m) :=
      (lintegral_prod _ (((hV₀m.comp (chamberJoin e).measurable).mul
        ((hwave_meas.comp measurable_fst).mul (hcol_sq_meas.comp measurable_snd))).ennreal_ofReal).aemeasurable).symm
    change (∫⁻ x, ENNReal.ofReal (V_pos x * ‖W_y x‖ ^ 2) ∂ρ) =
      ENNReal.ofReal (BlobBudget.windowMultiplicity e) *
        ∫⁻ z, ∫⁻ b_ext, ENNReal.ofReal (V_pos (chamberJoin e (z, b_ext)) *
          (wave_sq z * col_sq b_ext)) ∂ν_m ∂μ_k at hww_pos
    change (∫⁻ x, ENNReal.ofReal (V_neg x * ‖W_y x‖ ^ 2) ∂ρ) =
      ENNReal.ofReal (BlobBudget.windowMultiplicity e) *
        ∫⁻ z, ∫⁻ b_ext, ENNReal.ofReal (V_neg (chamberJoin e (z, b_ext)) *
          (wave_sq z * col_sq b_ext)) ∂ν_m ∂μ_k at hww_neg
    rw [hprod_lin V_pos (hV_split_meas.max measurable_const)] at hww_pos
    rw [hprod_lin V_neg (hV_split_meas.neg.max measurable_const)] at hww_neg
    have hmult_ne0 : ENNReal.ofReal (BlobBudget.windowMultiplicity e) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hw_mult_pos).ne'
    have hprod_Vp_lt :
        (∫⁻ q : SectorConfig k × SectorConfig m,
          ENNReal.ofReal (V_pos (chamberJoin e q) * (wave_sq q.1 * col_sq q.2))
            ∂(μ_k.prod ν_m)) < ⊤ := by
      by_contra hge
      rw [not_lt, top_le_iff] at hge
      rw [hge, ENNReal.mul_top hmult_ne0] at hww_pos
      exact hVp_lt.ne hww_pos
    have hprod_Vn_lt :
        (∫⁻ q : SectorConfig k × SectorConfig m,
          ENNReal.ofReal (V_neg (chamberJoin e q) * (wave_sq q.1 * col_sq q.2))
            ∂(μ_k.prod ν_m)) < ⊤ := by
      by_contra hge
      rw [not_lt, top_le_iff] at hge
      rw [hge, ENNReal.mul_top hmult_ne0] at hww_neg
      exact hVn_lt.ne hww_neg
    have hprod_aesm_V : AEStronglyMeasurable
        (fun q : SectorConfig k × SectorConfig m => V_split (chamberJoin e q))
        (μ_k.prod ν_m) :=
      (hV_split_meas.comp (chamberJoin e).measurable).aestronglyMeasurable
    have hprod_amp_aesm : AEStronglyMeasurable
        (fun q : SectorConfig k × SectorConfig m => wave_sq q.1 * col_sq q.2)
        (μ_k.prod ν_m) :=
      ((hwave_meas.comp measurable_fst).mul (hcol_sq_meas.comp measurable_snd)).aestronglyMeasurable
    have hVp_int_prod : Integrable
        (fun q : SectorConfig k × SectorConfig m =>
          V_pos (chamberJoin e q) * (wave_sq q.1 * col_sq q.2))
        (μ_k.prod ν_m) :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((hprod_aesm_V.sup aestronglyMeasurable_const).mul hprod_amp_aesm)
        (ae_of_all _ fun q => mul_nonneg (le_max_right _ _)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)))).1 hprod_Vp_lt.ne
    have hVn_int_prod : Integrable
        (fun q : SectorConfig k × SectorConfig m =>
          V_neg (chamberJoin e q) * (wave_sq q.1 * col_sq q.2))
        (μ_k.prod ν_m) :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((hprod_aesm_V.neg.sup aestronglyMeasurable_const).mul hprod_amp_aesm)
        (ae_of_all _ fun q => mul_nonneg (le_max_right _ _)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)))).1 hprod_Vn_lt.ne
    have hV_prod_eq :
        (∫ x, V_split x * ‖W_y x‖ ^ 2 ∂ρ) =
          BlobBudget.windowMultiplicity e *
            ∫ q : SectorConfig k × SectorConfig m,
              V_split (chamberJoin e q) * (wave_sq q.1 * col_sq q.2) ∂(μ_k.prod ν_m) := by
      rw [hparts_W]
      change (∫⁻ x, ENNReal.ofReal (V_pos x * ‖W_y x‖ ^ 2) ∂ρ).toReal -
          (∫⁻ x, ENNReal.ofReal (V_neg x * ‖W_y x‖ ^ 2) ∂ρ).toReal = _
      rw [hww_pos, hww_neg,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hw_mult_pos.le, ← mul_sub]
      refine congrArg (BlobBudget.windowMultiplicity e * ·) ?_
      rw [← integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun q => mul_nonneg (le_max_right _ _)
              (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
            hVp_int_prod.aestronglyMeasurable,
          ← integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun q => mul_nonneg (le_max_right _ _)
              (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
            hVn_int_prod.aestronglyMeasurable,
          ← integral_sub hVp_int_prod hVn_int_prod]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only [Pi.sub_apply, V_pos, V_neg]
      rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    have hV_int_prod_full : Integrable
        (fun q : SectorConfig k × SectorConfig m =>
          V_split (chamberJoin e q) * (wave_sq q.1 * col_sq q.2))
        (μ_k.prod ν_m) := by
      refine (hVp_int_prod.sub hVn_int_prod).congr (ae_of_all _ fun q => ?_)
      dsimp only [Pi.sub_apply, V_pos, V_neg]
      rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    let M_b (b_ext : SectorConfig m) : ℝ :=
      (V_split (chamberJoin e (y, b_ext)) +
        (∑ i : Fin k, W_nuc (y i).1) +
        ((32 / b) + 96 * A_drop * b ^ 2) * ((1 + K_cap) ^ 3) +
        (C_osc * K_cap) * Real.sqrt (F_loc (chamberJoin e (y, b_ext)))) * col_sq b_ext
    have hVy_b_int : Integrable
        (fun b_ext => V_split (chamberJoin e (y, b_ext)) * col_sq b_ext) ν_m := by
      refine hV_b_int.mono'
        (((hV_split_meas.comp ((chamberJoin e).measurable.comp
          (measurable_const.prodMk measurable_id))).mul hcol_sq_meas)).aestronglyMeasurable
        (ae_of_all _ fun b_ext => ?_)
      dsimp only [col_sq]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖chamberColumn S e U Φ y b_ext‖)]
    have hMb_int : Integrable M_b ν_m := by
      have h1 := hVy_b_int.add (hcol_sq_int.const_mul (∑ i : Fin k, W_nuc (y i).1))
      have h2 := h1.add (hcol_sq_int.const_mul (((32 / b) + 96 * A_drop * b ^ 2) * ((1 + K_cap) ^ 3)))
      have h3 := h2.add (hF_b_int.const_mul (C_osc * K_cap))
      refine h3.congr (ae_of_all _ fun b_ext => ?_)
      dsimp only [Pi.add_apply, M_b, col_sq]
      ring
    have hpt_majorant : ∀ᵐ q : SectorConfig k × SectorConfig m ∂(μ_k.prod ν_m),
        V_split (chamberJoin e q) * (wave_sq q.1 * col_sq q.2) ≤
          wave_sq q.1 * M_b q.2 := by
      have hcap_prod_y : ∀ᵐ q : SectorConfig k × SectorConfig m ∂(μ_k.prod ν_m),
          chamberColumn S e U Φ y q.2 ≠ 0 → (k : ℝ) ≤ K_cap :=
        (Measure.quasiMeasurePreserving_snd (μ := μ_k) (ν := ν_m)).ae hcap_b
      filter_upwards [hcap_prod_y] with ⟨z, b_ext⟩ hcap_zb
      dsimp only
      by_cases hw0 : wave_sq z = 0
      · simp [hw0]
      by_cases hc0 : chamberColumn S e U Φ y b_ext = 0
      · simp [M_b, col_sq, hc0]
      have hk_le_K : (k : ℝ) ≤ K_cap := hcap_zb hc0
      have hb_out : b_ext ∈ chamberPositions Uᶜ := by
        by_contra hnot
        exact hc0 (by simp [chamberColumn, hnot])
      have hslat_ne : boxSlater (fun r => (f_row r : Cell → ℝ)) (fun i => (z i).1) ≠ 0 := by
        intro h0
        apply hw0
        simp [wave_sq, fixedSpinTrial, h0]
      obtain ⟨hz_in, hz_short_pair⟩ := hslater (fun i => (z i).1) hslat_ne
      have hV_diff := move_potential_diff_le E η hη hb hrb hbt ht2 hK hA_drop hdrop hw_nn
        y₀ e y z b_ext hyU hb_out hz_in hz_short_pair hk_le_K hV_split_eq
      have hwc_nn : 0 ≤ wave_sq z * col_sq b_ext := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp hV_diff) hwc_nn
      calc V_split (chamberJoin e (z, b_ext)) * (wave_sq z * col_sq b_ext)
          ≤ (V_split (chamberJoin e (y, b_ext)) +
              ((∑ i : Fin k, W_nuc (y i).1) +
                ((32 / b) + 96 * A_drop * b ^ 2) * ((1 + K_cap) ^ 3) +
                (C_osc * K_cap) * Real.sqrt (F_loc (chamberJoin e (y, b_ext))))) *
              (wave_sq z * col_sq b_ext) := hmul
        _ = wave_sq z * M_b b_ext := by dsimp only [M_b]; ring
    have hV_upper :
        (∫ q : SectorConfig k × SectorConfig m,
            V_split (chamberJoin e q) * (wave_sq q.1 * col_sq q.2) ∂(μ_k.prod ν_m)) ≤
          ∫ b_ext, M_b b_ext ∂ν_m := by
      calc (∫ q : SectorConfig k × SectorConfig m,
            V_split (chamberJoin e q) * (wave_sq q.1 * col_sq q.2) ∂(μ_k.prod ν_m))
          ≤ ∫ q : SectorConfig k × SectorConfig m, wave_sq q.1 * M_b q.2 ∂(μ_k.prod ν_m) :=
            integral_mono_ae hV_int_prod_full (hwave_int.mul_prod hMb_int) hpt_majorant
        _ = (∫ z, wave_sq z ∂μ_k) * (∫ b_ext, M_b b_ext ∂ν_m) :=
            integral_prod_mul wave_sq M_b
        _ = ∫ b_ext, M_b b_ext ∂ν_m := by rw [hwave_mass, one_mul]
    have hbump_kin_le :
        (1 / 2 : ℝ) * (∫ b_ext, col_sq b_ext ∂ν_m) *
            (∑ d : Fin 3, ∑ r : Fin k, ∫ θ, (df_row r d θ) ^ 2 ∂cellMeasure S) ≤
          ((1 / 2 : ℝ) * (C_bump / b ^ 2) * ((1 + K_cap) ^ 3)) *
            (∫ b_ext, col_sq b_ext ∂ν_m) := by
      by_cases hcol_int0 : (∫ b_ext, col_sq b_ext ∂ν_m) = 0
      · simp [hcol_int0]
      · have hcol_nn : 0 ≤ ∫ b_ext, col_sq b_ext ∂ν_m := integral_nonneg fun _ => sq_nonneg _
        have hk_le_K : (k : ℝ) ≤ K_cap := by
          by_contra hgt
          push Not at hgt
          have hae0 : ∀ᵐ b_ext ∂ν_m, col_sq b_ext = 0 := by
            filter_upwards [hcap_b] with b_ext hb_cap
            by_contra hne
            have hc_ne : chamberColumn S e U Φ y b_ext ≠ 0 := by
              intro h0; exact hne (by simp [col_sq, h0])
            linarith [hb_cap hc_ne]
          exact hcol_int0 (integral_eq_zero_of_ae hae0)
        have hk3_le : (1 + (k : ℝ)) ^ 3 ≤ (1 + K_cap) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        have hgb : (∑ d : Fin 3, ∑ r : Fin k, ∫ θ, (df_row r d θ) ^ 2 ∂cellMeasure S) ≤
            (C_bump / b ^ 2) * ((1 + K_cap) ^ 3) := by
          refine hgrad_bump.trans ?_
          rw [show C_bump * ((1 + (k : ℝ)) ^ 3 / b ^ 2) =
            (C_bump / b ^ 2) * ((1 + (k : ℝ)) ^ 3) by ring]
          exact mul_le_mul_of_nonneg_left hk3_le (div_nonneg hC_bump (sq_nonneg b))
        calc (1 / 2 : ℝ) * (∫ b_ext, col_sq b_ext ∂ν_m) *
              (∑ d : Fin 3, ∑ r : Fin k, ∫ θ, (df_row r d θ) ^ 2 ∂cellMeasure S)
            ≤ (1 / 2 : ℝ) * (∫ b_ext, col_sq b_ext ∂ν_m) *
              ((C_bump / b ^ 2) * ((1 + K_cap) ^ 3)) :=
              mul_le_mul_of_nonneg_left hgb (by positivity)
          _ = ((1 / 2 : ℝ) * (C_bump / b ^ 2) * ((1 + K_cap) ^ 3)) *
              (∫ b_ext, col_sq b_ext ∂ν_m) := by ring
    rw [hW_norm, hW_kin_re, hV_W_eq, hV_prod_eq] at hmin_W
    have hdiv :
        E.groundEnergy * (∫ b_ext, col_sq b_ext ∂ν_m) ≤
          ((1 / 2 : ℝ) * (∫ b_ext, col_sq b_ext ∂ν_m) *
              (∑ d : Fin 3, ∑ r : Fin k, ∫ θ, (df_row r d θ) ^ 2 ∂cellMeasure S) +
            (1 / 2 : ℝ) * ∑ i : Fin m, ∑ d : Fin 3,
              ∫ b_ext, ‖chamberColumn S e U
                (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m) +
          ∫ b_ext, M_b b_ext ∂ν_m := by
      have h1 : BlobBudget.windowMultiplicity e *
          (E.groundEnergy * (∫ b_ext, col_sq b_ext ∂ν_m)) ≤
        BlobBudget.windowMultiplicity e *
          (((1 / 2 : ℝ) * (∫ b_ext, col_sq b_ext ∂ν_m) *
              (∑ d : Fin 3, ∑ r : Fin k, ∫ θ, (df_row r d θ) ^ 2 ∂cellMeasure S) +
            (1 / 2 : ℝ) * ∑ i : Fin m, ∑ d : Fin 3,
              ∫ b_ext, ‖chamberColumn S e U
                (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m) +
          ∫ q : SectorConfig k × SectorConfig m,
            V_split (chamberJoin e q) * (wave_sq q.1 * col_sq q.2) ∂(μ_k.prod ν_m)) := by
        linarith [hmin_W]
      exact (le_of_mul_le_mul_left h1 hw_mult_pos).trans (add_le_add le_rfl hV_upper)
    have hMb_expand :
        (∫ b_ext, M_b b_ext ∂ν_m) =
          (∫ b_ext, V_split (chamberJoin e (y, b_ext)) * col_sq b_ext ∂ν_m) +
          (∫ b_ext, (∑ i : Fin k, W_nuc (y i).1) * col_sq b_ext ∂ν_m) +
          (((32 / b) + 96 * A_drop * b ^ 2) * ((1 + K_cap) ^ 3)) *
            (∫ b_ext, col_sq b_ext ∂ν_m) +
          (C_osc * K_cap) *
            (∫ b_ext, Real.sqrt (F_loc (chamberJoin e (y, b_ext))) * col_sq b_ext ∂ν_m) := by
      have i1 : Integrable (fun b_ext => V_split (chamberJoin e (y, b_ext)) * col_sq b_ext) ν_m :=
        hVy_b_int
      have i2 : Integrable (fun b_ext => (∑ i : Fin k, W_nuc (y i).1) * col_sq b_ext) ν_m :=
        hcol_sq_int.const_mul (∑ i : Fin k, W_nuc (y i).1)
      have i3 : Integrable (fun b_ext => (((32 / b) + 96 * A_drop * b ^ 2) *
          ((1 + K_cap) ^ 3)) * col_sq b_ext) ν_m :=
        hcol_sq_int.const_mul (((32 / b) + 96 * A_drop * b ^ 2) * ((1 + K_cap) ^ 3))
      have i4 : Integrable (fun b_ext => (C_osc * K_cap) *
          (Real.sqrt (F_loc (chamberJoin e (y, b_ext))) * col_sq b_ext)) ν_m :=
        hF_b_int.const_mul (C_osc * K_cap)
      have i12 : Integrable (fun b_ext => V_split (chamberJoin e (y, b_ext)) * col_sq b_ext +
          (∑ i : Fin k, W_nuc (y i).1) * col_sq b_ext) ν_m := i1.add i2
      have i123 : Integrable (fun b_ext => (V_split (chamberJoin e (y, b_ext)) * col_sq b_ext +
          (∑ i : Fin k, W_nuc (y i).1) * col_sq b_ext) +
          (((32 / b) + 96 * A_drop * b ^ 2) * ((1 + K_cap) ^ 3)) * col_sq b_ext) ν_m := i12.add i3
      have heq_fn : M_b = fun b_ext =>
          ((V_split (chamberJoin e (y, b_ext)) * col_sq b_ext +
            (∑ i : Fin k, W_nuc (y i).1) * col_sq b_ext) +
            (((32 / b) + 96 * A_drop * b ^ 2) * ((1 + K_cap) ^ 3)) * col_sq b_ext) +
          (C_osc * K_cap) * (Real.sqrt (F_loc (chamberJoin e (y, b_ext))) * col_sq b_ext) := by
        funext b_ext; dsimp only [M_b]; ring
      rw [heq_fn, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
        integral_const_mul (((32 / b) + 96 * A_drop * b ^ 2) * ((1 + K_cap) ^ 3)),
        integral_const_mul (C_osc * K_cap)]
    simp only [hyU, ↓reduceIte]
    dsimp only [col_sq, B_const] at hdiv hMb_expand hbump_kin_le ⊢
    linarith
  have hfubini_obs (G_obs : SectorConfig N → ℝ) (hG_int : Integrable G_obs ρ)
      (g_prod : SectorConfig k → SectorConfig m → ℝ)
      (hg_eq : ∀ y b_ext,
        g_prod y b_ext = (labelChamber I U).indicator G_obs (chamberJoin e (y, b_ext))) :
      Integrable (fun y => ∫ b_ext, g_prod y b_ext ∂ν_m) μ_k ∧
      (∫ y, (∫ b_ext, g_prod y b_ext ∂ν_m) ∂μ_k) =
        ∫ x, (labelChamber I U).indicator G_obs x ∂ρ := by
    have hpull : Integrable
        (fun q : SectorConfig k × SectorConfig m =>
          (labelChamber I U).indicator G_obs (chamberJoin e q))
        (μ_k.prod ν_m) :=
      mp_e.integrable_comp_of_integrable (hG_int.indicator (measurableSet_labelChamber' I hU))
    have hpull' : Integrable (fun q : SectorConfig k × SectorConfig m => g_prod q.1 q.2)
        (μ_k.prod ν_m) :=
      hpull.congr (ae_of_all _ fun q => (hg_eq q.1 q.2).symm)
    refine ⟨hpull'.integral_prod_left, ?_⟩
    rw [← integral_prod _ hpull',
      show (fun q : SectorConfig k × SectorConfig m => g_prod q.1 q.2) =
        (fun q => (labelChamber I U).indicator G_obs (chamberJoin e q)) from
          funext fun q => hg_eq q.1 q.2,
      mp_e.integral_comp' ((labelChamber I U).indicator G_obs)]
  obtain ⟨hint_mass, heq_mass⟩ := hfubini_obs (fun x => ‖Φ x‖ ^ 2) hΦ_sq_int
    (fun y b_ext => ‖chamberColumn S e U Φ y b_ext‖ ^ 2)
    (fun y b_ext => by
      by_cases h : (y, b_ext) ∈ chamberPositions U ×ˢ chamberPositions Uᶜ
      · have h' := (hmem_iff y b_ext).2 h
        simp [chamberColumn, h.1, h.2, h']
      · have h' : chamberJoin e (y, b_ext) ∉ labelChamber I U :=
          fun hm => h ((hmem_iff y b_ext).1 hm)
        have hnot' : ¬(y ∈ chamberPositions U ∧ b_ext ∈ chamberPositions Uᶜ) := h
        simp [chamberColumn, Set.indicator, hnot', h'])
  obtain ⟨hint_V, heq_V⟩ := hfubini_obs (fun x => V_split x * ‖Φ x‖ ^ 2) hV_int
    (fun y b_ext => V_split (chamberJoin e (y, b_ext)) * ‖chamberColumn S e U Φ y b_ext‖ ^ 2)
    (fun y b_ext => by
      by_cases h : (y, b_ext) ∈ chamberPositions U ×ˢ chamberPositions Uᶜ
      · have h' := (hmem_iff y b_ext).2 h
        simp [chamberColumn, h.1, h.2, h']
      · have h' : chamberJoin e (y, b_ext) ∉ labelChamber I U :=
          fun hm => h ((hmem_iff y b_ext).1 hm)
        have hnot' : ¬(y ∈ chamberPositions U ∧ b_ext ∈ chamberPositions Uᶜ) := h
        simp [chamberColumn, Set.indicator, hnot', h'])
  obtain ⟨hint_F, heq_F⟩ := hfubini_obs (fun x => Real.sqrt (F_loc x) * ‖Φ x‖ ^ 2) hsqrtF_int
    (fun y b_ext => Real.sqrt (F_loc (chamberJoin e (y, b_ext))) *
      ‖chamberColumn S e U Φ y b_ext‖ ^ 2)
    (fun y b_ext => by
      by_cases h : (y, b_ext) ∈ chamberPositions U ×ˢ chamberPositions Uᶜ
      · have h' := (hmem_iff y b_ext).2 h
        simp [chamberColumn, h.1, h.2, h']
      · have h' : chamberJoin e (y, b_ext) ∉ labelChamber I U :=
          fun hm => h ((hmem_iff y b_ext).1 hm)
        have hnot' : ¬(y ∈ chamberPositions U ∧ b_ext ∈ chamberPositions Uᶜ) := h
        simp [chamberColumn, Set.indicator, hnot', h'])
  obtain ⟨hint_Wnuc, heq_Wnuc⟩ := hfubini_obs
    (fun x => (∑ p : Fin N, U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1) * ‖Φ x‖ ^ 2)
    hWnuc_sum_int
    (fun y b_ext => (if y ∈ chamberPositions U then ∑ i : Fin k, W_nuc (y i).1 else 0) *
      ‖chamberColumn S e U Φ y b_ext‖ ^ 2)
    (fun y b_ext => by
      by_cases h : (y, b_ext) ∈ chamberPositions U ×ˢ chamberPositions Uᶜ
      · have h' := (hmem_iff y b_ext).2 h
        simp only [Set.indicator_of_mem h', h.1, ↓reduceIte]
        have hcol_eq : ‖chamberColumn S e U Φ y b_ext‖ ^ 2 = ‖Φ (chamberJoin e (y, b_ext))‖ ^ 2 := by
          simp [chamberColumn, h.1, h.2]
        rw [hcol_eq]
        congr 1
        rw [← e.sum_comp (fun p => U.indicator (fun _ => (1 : ℝ))
          (chamberJoin e (y, b_ext) p).1 * W_nuc (chamberJoin e (y, b_ext) p).1),
          Fintype.sum_sum_type]
        have hinl : (∑ i : Fin k, U.indicator (fun _ => (1 : ℝ))
            (chamberJoin e (y, b_ext) (e (Sum.inl i))).1 *
              W_nuc (chamberJoin e (y, b_ext) (e (Sum.inl i))).1) =
            ∑ i : Fin k, W_nuc (y i).1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [chamberJoin_inl e y b_ext i, Set.indicator_of_mem (h.1 i), one_mul]
        have hinr : (∑ s : Fin m, U.indicator (fun _ => (1 : ℝ))
            (chamberJoin e (y, b_ext) (e (Sum.inr s))).1 *
              W_nuc (chamberJoin e (y, b_ext) (e (Sum.inr s))).1) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [chamberJoin_inr e y b_ext s, Set.indicator_of_notMem (h.2 s), zero_mul]
        rw [hinl, hinr, add_zero]
      · have h' : chamberJoin e (y, b_ext) ∉ labelChamber I U :=
          fun hm => h ((hmem_iff y b_ext).1 hm)
        have hnot' : ¬(y ∈ chamberPositions U ∧ b_ext ∈ chamberPositions Uᶜ) := h
        simp [chamberColumn, Set.indicator, hnot', h'])
  have hext_grad_each (i : Fin m) (d : Fin 3) :
      Integrable (fun y => ∫ b_ext, ‖chamberColumn S e U
        (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m) μ_k ∧
      (∫ y, (∫ b_ext, ‖chamberColumn S e U
        (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m) ∂μ_k) =
        ∫ x, (labelChamber I U).indicator
          (fun x => ‖hardySectorGradient S Φ (e (Sum.inr i)) d x‖ ^ 2) x ∂ρ :=
    hfubini_obs (fun x => ‖hardySectorGradient S Φ (e (Sum.inr i)) d x‖ ^ 2)
      (hgrad_sq_int (e (Sum.inr i)) d)
      (fun y b_ext => ‖chamberColumn S e U
        (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2)
      (fun y b_ext => by
        by_cases h : (y, b_ext) ∈ chamberPositions U ×ˢ chamberPositions Uᶜ
        · have h' := (hmem_iff y b_ext).2 h
          simp [chamberColumn, h.1, h.2, h']
        · have h' : chamberJoin e (y, b_ext) ∉ labelChamber I U :=
            fun hm => h ((hmem_iff y b_ext).1 hm)
          have hnot' : ¬(y ∈ chamberPositions U ∧ b_ext ∈ chamberPositions Uᶜ) := h
          simp [chamberColumn, Set.indicator, hnot', h'])
  have hint_ext : Integrable
      (fun y => ∑ i : Fin m, ∑ d : Fin 3, ∫ b_ext, ‖chamberColumn S e U
        (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m) μ_k :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun d _ => (hext_grad_each i d).1
  have heq_ext :
      (∫ y, (∑ i : Fin m, ∑ d : Fin 3, ∫ b_ext, ‖chamberColumn S e U
        (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m) ∂μ_k) =
      ∫ x, (labelChamber I U).indicator
        (fun x => ∑ p : Fin N, Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S Φ p d x‖ ^ 2) x ∂ρ := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun d _ => (hext_grad_each i d).1,
      Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun d _ => (hext_grad_each i d).1,
      Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun d _ => (hext_grad_each i d).2]
    have hint_ind (i : Fin m) (d : Fin 3) :
        Integrable (fun x => (labelChamber I U).indicator
          (fun x => ‖hardySectorGradient S Φ (e (Sum.inr i)) d x‖ ^ 2) x) ρ :=
      (hgrad_sq_int (e (Sum.inr i)) d).indicator (measurableSet_labelChamber' I hU)
    rw [← Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun d _ => hint_ind i d,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun d _ => hint_ind i d]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ labelChamber I U
    · simp only [Set.indicator_of_mem hx]
      rw [← e.sum_comp (fun p => Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 *
        ∑ d : Fin 3, ‖hardySectorGradient S Φ p d x‖ ^ 2), Fintype.sum_sum_type]
      have hinl0 : (∑ i : Fin k, Uᶜ.indicator (fun _ => (1 : ℝ)) (x (e (Sum.inl i))).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S Φ (e (Sum.inl i)) d x‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hmemI : e (Sum.inl i) ∈ I := by
          have hm : e (Sum.inl i) ∈ insideLabels e :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          rwa [he_labels] at hm
        have hinU : (x (e (Sum.inl i))).1 ∈ U := (hx (e (Sum.inl i))).2 hmemI
        rw [Set.indicator_of_notMem (show (x (e (Sum.inl i))).1 ∉ Uᶜ from not_not.mpr hinU),
          zero_mul]
      have hinr1 : (∑ i : Fin m, Uᶜ.indicator (fun _ => (1 : ℝ)) (x (e (Sum.inr i))).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S Φ (e (Sum.inr i)) d x‖ ^ 2) =
          ∑ i : Fin m, ∑ d : Fin 3, ‖hardySectorGradient S Φ (e (Sum.inr i)) d x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnotI : e (Sum.inr i) ∉ I := by
          have hnot' : e (Sum.inr i) ∉ insideLabels e := by
            intro hp
            obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hp
            cases e.injective heq
          rwa [he_labels] at hnot'
        have houtU : (x (e (Sum.inr i))).1 ∈ Uᶜ :=
          fun hin => hnotI ((hx (e (Sum.inr i))).1 hin)
        rw [Set.indicator_of_mem houtU, one_mul]
      rw [hinl0, zero_add, hinr1]
    · simp [Set.indicator_of_notMem hx]
  have hlhs_int : Integrable
      (fun y => E.groundEnergy * ∫ b_ext, ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) μ_k :=
    hint_mass.const_mul E.groundEnergy
  have j1 : Integrable
      (fun y => B_const * ∫ b_ext, ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) μ_k :=
    hint_mass.const_mul B_const
  have j2 : Integrable
      (fun y => (1 / 2 : ℝ) * ∑ i : Fin m, ∑ d : Fin 3,
        ∫ b_ext, ‖chamberColumn S e U
          (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m) μ_k :=
    hint_ext.const_mul (1 / 2)
  have j12 : Integrable (fun y =>
      B_const * (∫ b_ext, ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) +
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ d : Fin 3,
        ∫ b_ext, ‖chamberColumn S e U
          (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m)) μ_k := j1.add j2
  have j123 : Integrable (fun y =>
      (B_const * (∫ b_ext, ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) +
        (1 / 2 : ℝ) * (∑ i : Fin m, ∑ d : Fin 3,
          ∫ b_ext, ‖chamberColumn S e U
            (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m)) +
      (∫ b_ext, V_split (chamberJoin e (y, b_ext)) *
        ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m)) μ_k := j12.add hint_V
  have j1234 : Integrable (fun y =>
      ((B_const * (∫ b_ext, ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) +
        (1 / 2 : ℝ) * (∑ i : Fin m, ∑ d : Fin 3,
          ∫ b_ext, ‖chamberColumn S e U
            (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m)) +
        (∫ b_ext, V_split (chamberJoin e (y, b_ext)) *
          ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m)) +
      (∫ b_ext, (if y ∈ chamberPositions U then ∑ i : Fin k, W_nuc (y i).1 else 0) *
        ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m)) μ_k := j123.add hint_Wnuc
  have j5 : Integrable (fun y => (C_osc * K_cap) *
      (∫ b_ext, Real.sqrt (F_loc (chamberJoin e (y, b_ext))) *
        ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m)) μ_k :=
    hint_F.const_mul (C_osc * K_cap)
  have hrhs_int : Integrable (fun y =>
      (((B_const * (∫ b_ext, ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m) +
        (1 / 2 : ℝ) * (∑ i : Fin m, ∑ d : Fin 3,
          ∫ b_ext, ‖chamberColumn S e U
            (hardySectorGradient S Φ (e (Sum.inr i)) d) y b_ext‖ ^ 2 ∂ν_m)) +
        (∫ b_ext, V_split (chamberJoin e (y, b_ext)) *
          ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m)) +
        (∫ b_ext, (if y ∈ chamberPositions U then ∑ i : Fin k, W_nuc (y i).1 else 0) *
          ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m)) +
      (C_osc * K_cap) * (∫ b_ext, Real.sqrt (F_loc (chamberJoin e (y, b_ext))) *
        ‖chamberColumn S e U Φ y b_ext‖ ^ 2 ∂ν_m)) μ_k := j1234.add j5
  have hint_ineq := integral_mono_ae hlhs_int hrhs_int hslice_ineq
  rw [integral_const_mul, heq_mass] at hint_ineq
  rw [integral_add j1234 j5, integral_add j123 hint_Wnuc, integral_add j12 hint_V,
      integral_add j1 j2,
      integral_const_mul B_const, integral_const_mul (1 / 2 : ℝ),
      integral_const_mul (C_osc * K_cap),
      heq_mass, heq_ext, heq_V, heq_Wnuc, heq_F] at hint_ineq
  exact hint_ineq

/-- **All-subset disjoint-bump inside kinetic bound on `N`-electron kets.**
There exist uniform constants `C_trial ≥ 0` and `C_osc ≥ 0`, depending only on `(Λ, M, η, b)`,
such that for any fitting supercell `ChartFits S (8 * b)`, ground cell `E`, centre `y₀`, radius
`b ≤ t ≤ 2 * b`, collar half-width `0 < ℓ`, inside count cap `0 ≤ K_cap`, and antisymmetric `H¹`
ket `Φ` vanishing a.e. when any electron lifts `|‖pos - y₀‖ - t| ≤ ℓ` and satisfying
`taggedCount (radialCoreBall S y₀ t) x ≤ K_cap` a.e. where `Φ x ≠ 0`:
`(1 / 4)` of the localized inside gradient energy of `Φ` on `radialCoreBall S y₀ t` is bounded by
`E.countFormEnergy Φ - E.groundEnergy * ‖Φ‖ ^ 2 + C_trial * (1 + K_cap) ^ 3 * ‖Φ‖ ^ 2 +
C_osc * K_cap * ∫ √(fieldEnergy (closedBall 0 (4 * b))) ‖Φ‖ ^ 2`. -/
theorem ket_insideKinetic_le_excess {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {δ r_η b : ℝ} (hη : GreenSmear r_η η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2 * r_η ≤ δ) (hb : 0 < b) (hrb : 4 * r_η ≤ b) :
    ∃ (C_trial C_osc : ℝ), 0 ≤ C_trial ∧ 0 ≤ C_osc ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (y₀ : Phys)
        {t ℓ K_cap : ℝ} (_hbt : b ≤ t) (_ht2 : t ≤ 2 * b) (_hℓ : 0 < ℓ) (_hK : 0 ≤ K_cap)
        (_hfit : ChartFits (Λ.supercell l hl) (8 * b))
        (Φ : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3))
        (_hΦF : Φ ∈ FermionSpace (Λ.supercell l hl) (M.q * l ^ 3))
        (_hΦ1 : sectorMemH1 (Λ.supercell l hl) Φ)
        (_hcollar : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3),
          ∀ (p : Fin (M.q * l ^ 3)) (pos : Phys),
            (Λ.supercell l hl).lift id pos = (x p).1 → |‖pos - y₀‖ - t| ≤ ℓ → Φ x = 0)
        (_hcap : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3),
          Φ x ≠ 0 → taggedCount (radialCoreBall (Λ.supercell l hl) y₀ t) x ≤ K_cap),
        (1 / 4 : ℝ) * (∑ p : Fin (M.q * l ^ 3), ∑ d : Fin 3,
            ∫ x, (radialCoreBall (Λ.supercell l hl) y₀ t).indicator (fun _ => (1 : ℝ)) (x p).1 *
              ‖hardySectorGradient (Λ.supercell l hl) Φ p d x‖ ^ 2
              ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)) ≤
          (E.countFormEnergy Φ - E.groundEnergy * ‖Φ‖ ^ 2) +
            C_trial * ((1 + K_cap) ^ 3) * ‖Φ‖ ^ 2 +
            C_osc * K_cap *
              ∫ x, Real.sqrt (WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
                (smearChart (Λ.supercell l hl) E.cell.green η (chargeList M hl x)
                  (toCoord (Λ.supercell l hl) y₀))) * ‖Φ x‖ ^ 2
                ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3) := by
  classical
  let _ := M.fintypeSite
  obtain ⟨C_bump, hC_bump, hbumps⟩ := exists_disjointBumpRows
  obtain ⟨A_drop, hA_drop, hdrop⟩ := doubleSmear_pair_drop Λ η
  obtain ⟨ρ₀, hρ₀, hcharts⟩ := supercell_chart_radius Λ
  obtain ⟨m_poles, hm_poles, hcover_poles⟩ := nuclearPoleField_cover M (3 * b)
  let Z_tot : ℝ := ∑ s : M.Site, M.charge s
  have hZ_tot : 0 ≤ Z_tot := Finset.sum_nonneg fun s _ => (M.charge_pos s).le
  obtain ⟨C_hardy, hC_hardy, hhardy⟩ := shell_pole_hardy ρ₀ hρ₀ m_poles Z_tot hm_poles hZ_tot
  obtain ⟨_, _, hshort_data⟩ := short_kernel_uniform_data Λ η hη hδ hsep hrδ
    (show 4 * r_η < 4 * r_η + 1 by linarith) newtonEnclosedMassLaw euclidean_newton_poisson
    (green_off_pole_of_weyl harmonicWeylLaw euclidean_newton_poisson)
  have hsm_nn : 0 ≤ WardShell.smearMass η.profile := integral_nonneg fun _ => sq_nonneg _
  let C_trial : ℝ := (1 / 2 : ℝ) * (C_bump / b ^ 2) + (32 / b) + 96 * A_drop * b ^ 2 + C_hardy
  let C_osc : ℝ := 4 * b * Real.sqrt (WardShell.smearMass η.profile)
  refine ⟨C_trial, C_osc, by dsimp [C_trial]; positivity, by dsimp [C_osc]; positivity, ?_⟩
  intro l hl E y₀ t ℓ K_cap hbt ht2 hℓ hK hfit Φ hΦF hΦ1 hcollar hcap
  let S := Λ.supercell l hl
  let N := M.q * l ^ 3
  let ρ := fermionConfigMeasure S N
  let U := radialCoreBall S y₀ t
  have hU : MeasurableSet U := measurableSet_radialCoreBall S y₀ t
  have ht_pos : 0 < t := hb.trans_le hbt
  -- Decompose `E.cell.green =ᵐ[μcell] G_split` where `G_split θ = K θ + w θ - m_bg` is everywhere even
  let K := symmetricSmearPair S E.cell.green η
  let w := positiveShort S η
  let m_bg : ℝ := shortKernelMass η.profile / S.vol
  obtain ⟨_, hw_nn, hm_bg_nn, hG_ae⟩ := hshort_data l hl E.cell.green E.cell.green_eq
  let G_split : Cell → ℝ := fun θ => K θ + w θ - m_bg
  have hG_split_even (θ : Cell) : G_split (-θ) = G_split θ := by
    dsimp only [G_split, K, w]
    rw [symmetricSmearPair_neg S E.cell.green η θ, positiveShort_neg S η θ]
  have hG_split_meas : Measurable G_split :=
    (((symmetricSmearPair_continuous S E.cell.green_eq η).measurable).add
      (positiveShort_measurable S η hη)).sub measurable_const
  let V_split : SectorConfig N → ℝ := coulomb M l hl G_split
  have hV_split_meas : Measurable V_split := coulomb_measurable_of M l hl hG_split_meas
  have hV_split_sym (x : SectorConfig N) (σ : Equiv.Perm (Fin N)) :
      V_split (x ∘ σ) = V_split x :=
    coulomb_perm_of_even M l hl hG_split_even σ x
  have hV_ae : coulomb M l hl E.cell.green =ᵐ[ρ] V_split :=
    coulomb_congr_ae M l hl hG_ae
  -- Pointwise decomposition of `V_split x` into `coulomb K + coulomb w + c_const`
  let c_const : ℝ := -(-m_bg) * ((N : ℕ) : ℝ) * (((N : ℕ) : ℝ) + 1) / 2
  have hV_split_eq (x : SectorConfig N) :
      V_split x = coulomb M l hl K x + coulomb M l hl w x + c_const := by
    have h1 : G_split = ((K + w) + fun _ => -m_bg) := by
      funext θ; simp only [G_split, Pi.add_apply, sub_eq_add_neg]
    change coulomb M l hl G_split x = _
    rw [h1, coulomb_add, coulomb_add, coulomb_constant]
  -- Integrability of `‖Φ‖²`, gradients, `|V_split| * ‖Φ‖²`, and `√F * ‖Φ‖²` on `ρ`
  have hΦ_sq_int : Integrable (fun x => ‖Φ x‖ ^ 2) ρ := L2_integrable_norm_sq Φ
  have hΦ_norm_eq : ‖Φ‖ ^ 2 = ∫ x, ‖Φ x‖ ^ 2 ∂ρ := (L2_integral_norm_sq Φ).symm
  have hgrad_sq_int (p : Fin N) (d : Fin 3) :
      Integrable (fun x => ‖hardySectorGradient S Φ p d x‖ ^ 2) ρ :=
    L2_integrable_norm_sq (hardySectorGradient S Φ p d)
  have hV_abs_int : Integrable (fun x => |V_split x| * ‖Φ x‖ ^ 2) ρ :=
    (integrable_abs_coulomb_of_memH1 E Φ hΦ1).congr
      (hV_ae.mono fun x hx => by dsimp only; rw [hx])
  have hV_int : Integrable (fun x => V_split x * ‖Φ x‖ ^ 2) ρ := by
    refine hV_abs_int.mono'
      (hV_split_meas.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable Φ).norm.pow 2))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖Φ x‖)]
  let F_loc : SectorConfig N → ℝ := fun x =>
    WardShell.fieldEnergy (closedBall (0 : Phys) (4 * b))
      (smearChart S E.cell.green η (chargeList M hl x) (toCoord S y₀))
  have hF_cont : Continuous F_loc :=
    continuous_localFieldEnergy E η (isCompact_closedBall (0 : Phys) (4 * b)) (toCoord S y₀)
  have hsqrtF_cont : Continuous (fun x => Real.sqrt (F_loc x)) :=
    Real.continuous_sqrt.comp hF_cont
  obtain ⟨M_F, hM_F⟩ := isCompact_univ.exists_bound_of_continuousOn hsqrtF_cont.continuousOn
  have hsqrtF_int : Integrable (fun x => Real.sqrt (F_loc x) * ‖Φ x‖ ^ 2) ρ :=
    hΦ_sq_int.bdd_mul hsqrtF_cont.aestronglyMeasurable
      (ae_of_all _ fun x => hM_F x (mem_univ x))
  -- Apply `shell_pole_hardy` on `Φ` for each `p : Fin N` to bound AND get integrability of short nuclear term
  let W_nuc : Cell → ℝ := shortNuclearPotential M hl w
  have hWnuc_data := shortNuclearPotential_data M hl η hη
  have hWnuc_meas : Measurable W_nuc := hWnuc_data.1
  have hWnuc_nn : ∀ θ, 0 ≤ W_nuc θ := hWnuc_data.2
  obtain ⟨J_poles, hJ_card, hJ_cover⟩ :=
    hcover_poles l hl (2 * r_η) t (by linarith [hη.radius_pos]) (by linarith) y₀
  have hWnuc_each (p : Fin N) :
      Integrable (fun x => U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1 * ‖Φ x‖ ^ 2) ρ ∧
      (∫ x, U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1 * ‖Φ x‖ ^ 2 ∂ρ) ≤
        (1 / 4 : ℝ) * (∑ d : Fin 3, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x p).1 *
            ‖hardySectorGradient S Φ p d x‖ ^ 2 ∂ρ) +
          C_hardy * ∫ x, U.indicator (fun _ => (1 : ℝ)) (x p).1 * ‖Φ x‖ ^ 2 ∂ρ := by
    have hshell := outer_half_collar_shell_vanish S Φ hΦ1 y₀ hℓ hcollar p
    have hcharge_le : ∀ k ∈ J_poles, 0 ≤ M.charge k.1 ∧ M.charge k.1 ≤ Z_tot :=
      fun k _ => ⟨(M.charge_pos k.1).le,
        Finset.single_le_sum (fun s _ => (M.charge_pos s).le) (Finset.mem_univ k.1)⟩
    have hT_cover : ∀ y ∈ closedBall y₀ t,
        W_nuc (S.lift id y) ≤ ∑ k ∈ J_poles, M.charge k.1 / ‖y - crystalNucleus M k‖ :=
      fun y hy => (shortNuclearPotential_le_nuclearPoleField M hl η hη (S.lift id y)).trans
        (hJ_cover y hy)
    have hlin := hhardy S Φ hΦ1 p y₀ t (ℓ / 2) ht_pos (half_pos hℓ) (hcharts l hl)
      hshell J_poles (crystalNucleus M) (fun k => M.charge k.1) hJ_card hcharge_le W_nuc hT_cover
    have hfn_nn : ∀ x : SectorConfig N,
        0 ≤ U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1 * ‖Φ x‖ ^ 2 :=
      fun x => mul_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (hWnuc_nn _)) (sq_nonneg _)
    have hfn_aesm : AEStronglyMeasurable
        (fun x : SectorConfig N =>
          U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1 * ‖Φ x‖ ^ 2) ρ :=
      (((measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply p))).mul
        (hWnuc_meas.comp (measurable_fst.comp (measurable_pi_apply p)))).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable Φ).norm.pow 2)
    have hlin' : (∫⁻ x, ENNReal.ofReal
        (U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1 * ‖Φ x‖ ^ 2) ∂ρ) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) * (∑ d : Fin 3, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x p).1 *
            ‖hardySectorGradient S Φ p d x‖ ^ 2 ∂ρ) +
          C_hardy * ∫ x, U.indicator (fun _ => (1 : ℝ)) (x p).1 * ‖Φ x‖ ^ 2 ∂ρ) := by
      refine (lintegral_congr fun x => ?_).symm.le.trans hlin
      congr 1
      ring
    have hint : Integrable
        (fun x => U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1 * ‖Φ x‖ ^ 2) ρ :=
      (lintegral_ofReal_ne_top_iff_integrable hfn_aesm (ae_of_all _ hfn_nn)).1
        (hlin'.trans_lt ENNReal.ofReal_lt_top).ne
    have hrhs_nn : 0 ≤ (1 / 4 : ℝ) * (∑ d : Fin 3, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x p).1 *
          ‖hardySectorGradient S Φ p d x‖ ^ 2 ∂ρ) +
        C_hardy * ∫ x, U.indicator (fun _ => (1 : ℝ)) (x p).1 * ‖Φ x‖ ^ 2 ∂ρ :=
      add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (sq_nonneg _)))
        (mul_nonneg hC_hardy (integral_nonneg fun _ =>
          mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hfn_nn),
      ENNReal.ofReal_le_ofReal_iff hrhs_nn] at hlin'
    exact ⟨hint, hlin'⟩
  have hWnuc_sum_int : Integrable
      (fun x => (∑ p : Fin N, U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1) * ‖Φ x‖ ^ 2) ρ := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun p _ => (hWnuc_each p).1
  have hWnuc_sum_le :
      (∫ x, (∑ p : Fin N, U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1) * ‖Φ x‖ ^ 2 ∂ρ) ≤
        (1 / 4 : ℝ) * (∑ p : Fin N, ∑ d : Fin 3, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x p).1 *
            ‖hardySectorGradient S Φ p d x‖ ^ 2 ∂ρ) +
          C_hardy * K_cap * ‖Φ‖ ^ 2 := by
    have h1 : (∫ x, (∑ p : Fin N, U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1) *
        ‖Φ x‖ ^ 2 ∂ρ) =
        ∑ p : Fin N, ∫ x, U.indicator (fun _ => (1 : ℝ)) (x p).1 * W_nuc (x p).1 * ‖Φ x‖ ^ 2 ∂ρ := by
      simp_rw [Finset.sum_mul]
      exact integral_finsetSum _ fun p _ => (hWnuc_each p).1
    rw [h1]
    refine (Finset.sum_le_sum fun p _ => (hWnuc_each p).2).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add le_rfl ?_
    have hind_int (p : Fin N) :
        Integrable (fun x => U.indicator (fun _ => (1 : ℝ)) (x p).1 * ‖Φ x‖ ^ 2) ρ := by
      refine hΦ_sq_int.mono'
        (((measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply p))).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable Φ).norm.pow 2))
        (ae_of_all _ fun x => ?_)
      have hi0 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (x p).1 :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hi1 : U.indicator (fun _ => (1 : ℝ)) (x p).1 ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi0 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hi1
    rw [← integral_finsetSum _ fun p _ => hind_int p]
    have hcnt_le :
        (∫ x, (∑ p : Fin N, U.indicator (fun _ => (1 : ℝ)) (x p).1 * ‖Φ x‖ ^ 2) ∂ρ) ≤
          K_cap * ‖Φ‖ ^ 2 := by
      rw [hΦ_norm_eq, ← integral_const_mul]
      refine integral_mono_ae (integrable_finsetSum _ fun p _ => hind_int p)
        (hΦ_sq_int.const_mul K_cap) ?_
      filter_upwards [hcap] with x hx
      rw [← Finset.sum_mul, ← LocalBudget.taggedCount_eq_sum]
      by_cases h0 : Φ x = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_right (hx h0) (sq_nonneg _)
    calc C_hardy * (∫ x, (∑ p : Fin N, U.indicator (fun _ => (1 : ℝ)) (x p).1 * ‖Φ x‖ ^ 2) ∂ρ)
        ≤ C_hardy * (K_cap * ‖Φ‖ ^ 2) := mul_le_mul_of_nonneg_left hcnt_le hC_hardy
      _ = C_hardy * K_cap * ‖Φ‖ ^ 2 := by ring
  -- Ground minimum level witness
  obtain ⟨n₀, hn₀⟩ := E.exists_weighted
  have hE₀_min : ∀ m, E.cell.levels.energy n₀ ≤ E.cell.levels.energy m := E.ground n₀ hn₀
  have hE₀_eq : E.cell.levels.energy n₀ = E.groundEnergy := E.energy_eq_groundEnergy hn₀
  -- Per-subset `I : Finset (Fin N)` chamber comparison
  let B_const : ℝ := ((1 / 2 : ℝ) * (C_bump / b ^ 2) + (32 / b) + 96 * A_drop * b ^ 2) *
    ((1 + K_cap) ^ 3)
  have hchamber_each (I : Finset (Fin N)) :=
    chamber_subset_trial_le E η hη hb hrb hbt ht2 hℓ hK hC_bump hA_drop y₀
      (fun k => hbumps S hb hfit η hη hrb y₀ k)
      (hdrop l hl E.cell.green E.cell.green_eq) hw_nn hE₀_min hE₀_eq
      hV_split_meas hV_split_sym hV_ae hV_split_eq Φ hΦF hΦ1 hcollar hcap
      hV_abs_int hV_int hWnuc_sum_int I
  -- Sum `hchamber_each I` over all `I : Finset (Fin N)`!
  have hsum_all := Finset.sum_le_sum fun (I : Finset (Fin N)) (_ : I ∈ Finset.univ) =>
    hchamber_each I
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  have hsum_obs (G_obs : SectorConfig N → ℝ) (hG_int : Integrable G_obs ρ) :
      (∑ I : Finset (Fin N), ∫ x, (labelChamber I U).indicator G_obs x ∂ρ) =
        ∫ x, G_obs x ∂ρ := by
    rw [← integral_finsetSum _ fun I _ => hG_int.indicator (measurableSet_labelChamber' I hU)]
    exact integral_congr_ae (ae_of_all _ fun x => sum_indicator_labelChamber U G_obs x)
  have hext_all_int : Integrable
      (fun x => ∑ p : Fin N, Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 *
        ∑ d : Fin 3, ‖hardySectorGradient S Φ p d x‖ ^ 2) ρ := by
    refine integrable_finsetSum _ fun p _ => ?_
    have hs : Integrable (fun x => ∑ d : Fin 3, ‖hardySectorGradient S Φ p d x‖ ^ 2) ρ :=
      integrable_finsetSum _ fun d _ => hgrad_sq_int p d
    refine hs.mono'
      (((measurable_const.indicator hU.compl).comp
        (measurable_fst.comp (measurable_pi_apply p))).aestronglyMeasurable.mul hs.1)
      (ae_of_all _ fun x => ?_)
    have hi0 : 0 ≤ Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have hi1 : Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 ≤ 1 :=
      indicator_le_self' (fun _ _ => zero_le_one) _
    have hsnn : 0 ≤ ∑ d : Fin 3, ‖hardySectorGradient S Φ p d x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi0 hsnn)]
    exact mul_le_of_le_one_left hsnn hi1
  rw [hsum_obs _ hΦ_sq_int, hsum_obs _ hext_all_int, hsum_obs _ hV_int,
    hsum_obs _ hWnuc_sum_int, hsum_obs _ hsqrtF_int, ← hΦ_norm_eq] at hsum_all
  -- Split total kinetic energy of `Φ` into `U` + `Uᶜ`
  have hΦ_kin_eq : (sectorKin S Φ Φ).re =
      (1 / 2 : ℝ) * (∑ p : Fin N, ∑ d : Fin 3,
        ∫ x, U.indicator (fun _ => (1 : ℝ)) (x p).1 *
          ‖hardySectorGradient S Φ p d x‖ ^ 2 ∂ρ) +
      (1 / 2 : ℝ) * (∫ x, (∑ p : Fin N, Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 *
        ∑ d : Fin 3, ‖hardySectorGradient S Φ p d x‖ ^ 2) ∂ρ) := by
    have hkinENN := sectorKinENN_of_hasDerivAt S Φ (hardySectorGradient S Φ)
      (fun p d => hasDerivAt_sectorTranslate S Φ hΦ1 p d)
    rw [TraceForm.sectorKin_re_eq S Φ (by rw [hkinENN]; exact ENNReal.ofReal_ne_top),
      hkinENN, ENNReal.toReal_ofReal
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    have hindU_int (p : Fin N) (d : Fin 3) :
        Integrable (fun x => U.indicator (fun _ => (1 : ℝ)) (x p).1 *
          ‖hardySectorGradient S Φ p d x‖ ^ 2) ρ := by
      refine (hgrad_sq_int p d).mono'
        (((measurable_const.indicator hU).comp
          (measurable_fst.comp (measurable_pi_apply p))).aestronglyMeasurable.mul
          (hgrad_sq_int p d).1)
        (ae_of_all _ fun x => ?_)
      have hi0 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (x p).1 :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hi1 : U.indicator (fun _ => (1 : ℝ)) (x p).1 ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi0 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hi1
    have hindUc_int (p : Fin N) (d : Fin 3) :
        Integrable (fun x => Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 *
          ‖hardySectorGradient S Φ p d x‖ ^ 2) ρ := by
      refine (hgrad_sq_int p d).mono'
        (((measurable_const.indicator hU.compl).comp
          (measurable_fst.comp (measurable_pi_apply p))).aestronglyMeasurable.mul
          (hgrad_sq_int p d).1)
        (ae_of_all _ fun x => ?_)
      have hi0 : 0 ≤ Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hi1 : Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi0 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hi1
    have hext_expand :
        (∫ x, (∑ p : Fin N, Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S Φ p d x‖ ^ 2) ∂ρ) =
        ∑ p : Fin N, ∑ d : Fin 3, ∫ x, Uᶜ.indicator (fun _ => (1 : ℝ)) (x p).1 *
          ‖hardySectorGradient S Φ p d x‖ ^ 2 ∂ρ := by
      rw [integral_finsetSum _ fun p _ => by
        simp_rw [Finset.mul_sum]
        exact integrable_finsetSum _ fun d _ => hindUc_int p d]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.mul_sum]
      exact integral_finsetSum _ fun d _ => hindUc_int p d
    rw [hext_expand, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun p _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← L2_integral_norm_sq (hardySectorGradient S Φ p d),
      ← integral_add (hindU_int p d) (hindUc_int p d)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hx : (x p).1 ∈ U
    · simp [hx]
    · have hxc : (x p).1 ∈ Uᶜ := hx
      simp [hx, hxc]
  have hΦ_form_eq : E.countFormEnergy Φ =
      (sectorKin S Φ Φ).re + ∫ x, V_split x * ‖Φ x‖ ^ 2 ∂ρ := by
    rw [GroundCell.countFormEnergy]
    congr 1
    exact integral_congr_ae (hV_ae.mono fun x hx => by dsimp only; rw [hx])
  have hK1_le : K_cap ≤ (1 + K_cap) ^ 3 := by
    have h1 : 1 ≤ (1 + K_cap) ^ 2 := by nlinarith
    nlinarith [sq_nonneg K_cap]
  have hChardy_K : C_hardy * K_cap * ‖Φ‖ ^ 2 ≤ C_hardy * ((1 + K_cap) ^ 3) * ‖Φ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1_le hC_hardy) (sq_nonneg _)
  dsimp only [C_trial, B_const] at hsum_all ⊢
  linarith [hsum_all, hWnuc_sum_le, hΦ_kin_eq, hΦ_form_eq, hChardy_K]

end ThermalCrystals.Ground.FieldWeightedJets
