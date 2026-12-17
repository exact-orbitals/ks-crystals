import ThermalCrystals.Ground.HilbertHardyIntegral

/-!
# Representatives and linear operations on Hilbert-valued Sobolev jets

* `hilbertRep f x` is the limit of the averages of `f` over the balls `B(x, r)` as `r → 0⁺`.
  It depends only on the a.e. class of `f` (`hilbertRep_congr_ae`). On an open set where `f`
  agrees a.e. with a continuous function `g`, it equals `g` (`hilbertRep_eqOn_of_continuousOn`);
  globally, a continuous version of `f` is `hilbertRep f` (`hilbertRep_eq_of_continuous`).
* `hilbertJetNormSq J p` is the sum over `k ≤ p` of the ordered seminorms
  `hardyJetIntegral J k []`.
* A bounded real-linear map carries a jet to a jet, and the seminorms grow at most by the square
  of the operator norm (`jet_map_clm`). Jets add and scale (`jet_add_smul`). The representative
  commutes with bounded real-linear maps when it is a continuous version (`hilbertRep_map_clm`).
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-! ## Definitions -/

section Defs

variable {n : ℕ}

section Rep
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The pointwise representative of a function on `ℝⁿ`: the limit of its averages over balls
`B(x, r)` as `r → 0⁺`, where that limit exists. It depends only on the a.e. class of `f`. When `f`
agrees a.e. with a continuous function, it is that function (statement
`hilbertRep_eq_of_continuous_statement`). -/
def hilbertRep (f : Euc n → H) (x : Euc n) : H :=
  limUnder (𝓝[>] (0 : ℝ)) fun r => ⨍ y in Metric.ball x r, f y ∂(volume : Measure (Euc n))

end Rep

section L2
variable {H : Type*} [NormedAddCommGroup H]

/-- The full squared Sobolev norm of a jet through order `p`: the sum over `k ≤ p` of the ordered
Cartesian seminorms `hardyJetIntegral J k []` of the jet owner. -/
def hilbertJetNormSq (J : List (Fin n) → Euc n → H) (p : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (p + 1), hardyJetIntegral J k []

end L2

end Defs

/-! ## The representative -/

section Representative

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The representative depends only on the a.e. class of the function. -/
theorem hilbertRep_congr_ae {f g : Euc n → H} (h : f =ᵐ[(volume : Measure (Euc n))] g) :
    hilbertRep f = hilbertRep g := by
  funext x
  simp only [hilbertRep]
  congr 1
  funext r
  exact setAverage_congr_fun measurableSet_ball (h.mono fun _ hy _ => hy)

variable [CompleteSpace H]

/-- Ball averages at `x` of a function that agrees a.e. on an open set `U ∋ x` with a function
continuous on `U` converge to the value of that function at `x`. -/
private theorem tendsto_ballAverage {f g : Euc n → H} {U : Set (Euc n)} (hU : IsOpen U)
    (hg : ContinuousOn g U) (hfg : ∀ᵐ y ∂(volume : Measure (Euc n)), y ∈ U → f y = g y)
    {x : Euc n} (hx : x ∈ U) :
    Tendsto (fun r => ⨍ y in Metric.ball x r, f y ∂(volume : Measure (Euc n))) (𝓝[>] 0)
      (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hU'⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨δ₂, hδ₂, hc⟩ :=
    Metric.continuousAt_iff.1 (hg.continuousAt (hU.mem_nhds hx)) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with r hr
  have hsub : Metric.closedBall x r ⊆ U :=
    (Metric.closedBall_subset_ball (hr.2.trans_le (min_le_left _ _))).trans hU'
  rw [setAverage_congr_fun measurableSet_ball
    (hfg.mono fun y hy hyb => hy (hsub (Metric.ball_subset_closedBall hyb)))]
  have hmem : (⨍ y in Metric.ball x r, g y ∂(volume : Measure (Euc n))) ∈
      Metric.closedBall (g x) (ε / 2) := by
    refine (convex_closedBall _ _).set_average_mem Metric.isClosed_closedBall
      (Metric.measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
      (((hg.mono hsub).integrableOn_compact (isCompact_closedBall x r)).mono_set
        Metric.ball_subset_closedBall)
    exact Metric.mem_closedBall.2
      (hc ((Metric.mem_ball.1 hy).trans (hr.2.trans_le (min_le_right _ _)))).le
  exact (Metric.mem_closedBall.1 hmem).trans_lt (half_lt_self hε)

/-- Local form of R1: on an open set `U` where `f` agrees a.e. with a function `g` continuous on
`U`, the representative of `f` is `g`. -/
theorem hilbertRep_eqOn_of_continuousOn {f g : Euc n → H} {U : Set (Euc n)} (hU : IsOpen U)
    (hg : ContinuousOn g U) (hfg : ∀ᵐ y ∂(volume : Measure (Euc n)), y ∈ U → f y = g y) :
    Set.EqOn (hilbertRep f) g U :=
  fun _ hx => (tendsto_ballAverage hU hg hfg hx).limUnder_eq

end Representative

/-- R1. A continuous function a.e. equal to `f` is `hilbertRep f`. -/
theorem hilbertRep_eq_of_continuous {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (f g : Euc n → H) (hg : Continuous g)
    (hfg : f =ᵐ[(volume : Measure (Euc n))] g) : hilbertRep f = g :=
  funext fun x => hilbertRep_eqOn_of_continuousOn isOpen_univ hg.continuousOn
    (hfg.mono fun _ h _ => h) (Set.mem_univ x)

/-- C3. The representative commutes with a bounded real-linear map whenever the representative
of `f` is a continuous version of `f`. -/
theorem hilbertRep_map_clm {n : ℕ} {H : Type*} {H' : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [NormedSpace ℝ H']
    [CompleteSpace H'] (T : H →L[ℝ] H') (f : Euc n → H) (hc : Continuous (hilbertRep f))
    (hf : hilbertRep f =ᵐ[(volume : Measure (Euc n))] f) :
    hilbertRep (fun x => T (f x)) = fun x => T (hilbertRep f x) :=
  hilbertRep_eq_of_continuous _ _ (T.continuous.comp hc) (hf.symm.fun_comp T)

/-! ## Weak gradients under linear operations -/

section WeakGradient

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A real multiple of a weak gradient identity. No integrability is needed. -/
theorem HasHilbertWeakGradientN.smul {f : Euc n → H} {g : Fin n → Euc n → H}
    (hw : HasHilbertWeakGradientN f g) (c : ℝ) :
    HasHilbertWeakGradientN (fun x => c • f x) (fun j x => c • g j x) := by
  intro φ hφ hc v
  calc ∫ x, fderiv ℝ φ x v • c • f x = ∫ x, c • (fderiv ℝ φ x v • f x) := by
        congr 1
        funext x
        exact smul_comm _ _ _
    _ = c • -∫ x, φ x • ∑ j, v j • g j x := by rw [integral_smul, hw φ hφ hc v]
    _ = -∫ x, c • (φ x • ∑ j, v j • g j x) := by rw [integral_smul, smul_neg]
    _ = -∫ x, φ x • ∑ j, v j • c • g j x := by
        congr 2
        funext x
        rw [smul_comm c (φ x), Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => (smul_comm _ _ _).symm

/-- The sum of two weak gradient identities, for locally integrable functions and gradients. -/
theorem HasHilbertWeakGradientN.add {f f' : Euc n → H} {g g' : Fin n → Euc n → H}
    (hw : HasHilbertWeakGradientN f g) (hw' : HasHilbertWeakGradientN f' g')
    (hf : LocallyIntegrable f (volume : Measure (Euc n)))
    (hf' : LocallyIntegrable f' (volume : Measure (Euc n)))
    (hg : ∀ j, LocallyIntegrable (g j) (volume : Measure (Euc n)))
    (hg' : ∀ j, LocallyIntegrable (g' j) (volume : Measure (Euc n))) :
    HasHilbertWeakGradientN (fun x => f x + f' x) (fun j x => g j x + g' j x) := by
  intro φ hφ hc v
  have hA (u : Euc n → H) (hu : LocallyIntegrable u (volume : Measure (Euc n))) :
      Integrable (fun x => fderiv ℝ φ x v • u x) (volume : Measure (Euc n)) :=
    hu.integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
  have hB (G : Fin n → Euc n → H) (hG : ∀ j, LocallyIntegrable (G j) (volume : Measure (Euc n))) :
      Integrable (fun x => φ x • ∑ j, v j • G j x) (volume : Measure (Euc n)) :=
    LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (locallyIntegrable_finsetSum _ fun j _ => (hG j).smul (v j)) hφ.continuous hc
  simp only [smul_add, Finset.sum_add_distrib, integral_add (hA f hf) (hA f' hf'),
    integral_add (hB g hg) (hB g' hg'), hw φ hφ hc v, hw' φ hφ hc v, neg_add]

/-- A bounded real-linear map carries a weak gradient identity of locally integrable functions
to the identity of the images. -/
theorem HasHilbertWeakGradientN.map_clm [CompleteSpace H] {H' : Type*} [NormedAddCommGroup H']
    [NormedSpace ℝ H'] [CompleteSpace H'] {f : Euc n → H} {g : Fin n → Euc n → H}
    (hw : HasHilbertWeakGradientN f g) (hf : LocallyIntegrable f (volume : Measure (Euc n)))
    (hg : ∀ j, LocallyIntegrable (g j) (volume : Measure (Euc n))) (T : H →L[ℝ] H') :
    HasHilbertWeakGradientN (fun x => T (f x)) (fun j x => T (g j x)) := by
  intro φ hφ hc v
  have hA : Integrable (fun x => fderiv ℝ φ x v • f x) (volume : Measure (Euc n)) :=
    hf.integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
  have hB : Integrable (fun x => φ x • ∑ j, v j • g j x) (volume : Measure (Euc n)) :=
    LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (locallyIntegrable_finsetSum _ fun j _ => (hg j).smul (v j)) hφ.continuous hc
  have e1 : ∫ x, fderiv ℝ φ x v • T (f x) = T (∫ x, fderiv ℝ φ x v • f x) := by
    rw [← T.integral_comp_comm hA]
    simp only [map_smul]
  have e2 : ∫ x, φ x • ∑ j, v j • T (g j x) = T (∫ x, φ x • ∑ j, v j • g j x) := by
    rw [← T.integral_comp_comm hB]
    simp only [map_smul, map_sum]
  rw [e1, e2, hw φ hφ hc v, map_neg]

end WeakGradient

/-! ## Jets under linear operations -/

section Jets

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem IsHilbertSobolevJet.locInt {J : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) {w : List (Fin n)} (hw : w.length ≤ p) :
    LocallyIntegrable (J w) (volume : Measure (Euc n)) :=
  (hJ.memLp w hw).locallyIntegrable (by norm_num)

private theorem IsHilbertSobolevJet.locInt_cons {J : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) {w : List (Fin n)} (hw : w.length < p) (j : Fin n) :
    LocallyIntegrable (J (j :: w)) (volume : Measure (Euc n)) :=
  hJ.locInt (by simp only [List.length_cons]; omega)

/-- A real multiple of a jet is a jet. -/
theorem IsHilbertSobolevJet.smul {J : List (Fin n) → Euc n → H} (hJ : IsHilbertSobolevJet p J)
    (c : ℝ) : IsHilbertSobolevJet p (fun w x => c • J w x) where
  memLp w hw := (hJ.memLp w hw).const_smul c
  weak w hw := (hJ.weak w hw).smul c

/-- The sum of two jets is a jet. -/
theorem IsHilbertSobolevJet.add {J J' : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) (hJ' : IsHilbertSobolevJet p J') :
    IsHilbertSobolevJet p (fun w x => J w x + J' w x) where
  memLp w hw := (hJ.memLp w hw).add (hJ'.memLp w hw)
  weak w hw := (hJ.weak w hw).add (hJ'.weak w hw) (hJ.locInt hw.le) (hJ'.locInt hw.le)
    (hJ.locInt_cons hw) (hJ'.locInt_cons hw)

/-- The negative of a jet is a jet. -/
theorem IsHilbertSobolevJet.neg {J : List (Fin n) → Euc n → H} (hJ : IsHilbertSobolevJet p J) :
    IsHilbertSobolevJet p (fun w x => -J w x) := by
  simpa only [neg_one_smul] using hJ.smul (-1)

/-- The difference of two jets is a jet. -/
theorem IsHilbertSobolevJet.sub {J J' : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) (hJ' : IsHilbertSobolevJet p J') :
    IsHilbertSobolevJet p (fun w x => J w x - J' w x) := by
  simpa only [sub_eq_add_neg] using hJ.add hJ'.neg

/-- C2. Jets form a real vector space (used for `Δ_X` traces and for linear combinations of
levels). -/
theorem jet_add_smul {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (J J' : List (Fin n) → Euc n → H) (c : ℝ)
    (hJ : IsHilbertSobolevJet p J) (hJ' : IsHilbertSobolevJet p J') :
    IsHilbertSobolevJet p (fun w x => J w x + J' w x) ∧
      IsHilbertSobolevJet p (fun w x => c • J w x) :=
  ⟨hJ.add hJ', hJ.smul c⟩

/-- The ordered seminorms of the image of a jet under a bounded real-linear map, at every level
inside the order of the jet. -/
theorem hardyJetIntegral_map_clm_le {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H']
    {J : List (Fin n) → Euc n → H} (hJ : IsHilbertSobolevJet p J) (T : H →L[ℝ] H') :
    ∀ (k : ℕ) (w : List (Fin n)), k + w.length ≤ p →
      hardyJetIntegral (fun w x => T (J w x)) k w ≤ ‖T‖ ^ 2 * hardyJetIntegral J k w
  | 0, w, h => by
    simp only [hardyJetIntegral]
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      (((hJ.memLp w (by omega)).integrable_norm_pow (by norm_num)).const_mul _)
      (ae_of_all _ fun x => ?_)
    change ‖T (J w x)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖J w x‖ ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  | k + 1, w, h => by
    simp only [hardyJetIntegral, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      hardyJetIntegral_map_clm_le hJ T k (j :: w) (by simp only [List.length_cons]; omega)

variable [CompleteSpace H] {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  [CompleteSpace H']

/-- A bounded real-linear map carries a jet to a jet. -/
theorem IsHilbertSobolevJet.map_clm {J : List (Fin n) → Euc n → H} (hJ : IsHilbertSobolevJet p J)
    (T : H →L[ℝ] H') : IsHilbertSobolevJet p (fun w x => T (J w x)) where
  memLp w hw := T.comp_memLp' (hJ.memLp w hw)
  weak w hw := (hJ.weak w hw).map_clm (hJ.locInt hw.le) (hJ.locInt_cons hw) T

end Jets

/-- C1. A bounded real-linear map carries jets to jets, with the energy bound. Complex-linear
maps enter through `ContinuousLinearMap.restrictScalars ℝ`. -/
theorem jet_map_clm {n p : ℕ} {H : Type*} {H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] (T : H →L[ℝ] H') (J : List (Fin n) → Euc n → H)
    (hJ : IsHilbertSobolevJet p J) :
    IsHilbertSobolevJet p (fun w x => T (J w x)) ∧
      ∀ k ≤ p, hardyJetIntegral (fun w x => T (J w x)) k [] ≤ ‖T‖ ^ 2 * hardyJetIntegral J k [] :=
  ⟨hJ.map_clm T, fun k hk => hardyJetIntegral_map_clm_le hJ T k [] (by simpa using hk)⟩

/-! ## The full norm -/

section NormSq

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H]

/-- The full norm is nonnegative. -/
theorem hilbertJetNormSq_nonneg (J : List (Fin n) → Euc n → H) (p : ℕ) :
    0 ≤ hilbertJetNormSq J p :=
  Finset.sum_nonneg fun k _ => hardyJetIntegral_nonneg J k []

/-- Each seminorm through order `p` is bounded by the full norm. -/
theorem hardyJetIntegral_le_hilbertJetNormSq (J : List (Fin n) → Euc n → H) {k : ℕ}
    (hk : k ≤ p) : hardyJetIntegral J k [] ≤ hilbertJetNormSq J p :=
  Finset.single_le_sum (fun i _ => hardyJetIntegral_nonneg J i [])
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- The full norm of the image of a jet under a bounded real-linear map. -/
theorem hilbertJetNormSq_map_clm_le [InnerProductSpace ℝ H] {H' : Type*} [NormedAddCommGroup H']
    [NormedSpace ℝ H'] {J : List (Fin n) → Euc n → H} (hJ : IsHilbertSobolevJet p J)
    (T : H →L[ℝ] H') :
    hilbertJetNormSq (fun w x => T (J w x)) p ≤ ‖T‖ ^ 2 * hilbertJetNormSq J p := by
  rw [hilbertJetNormSq, hilbertJetNormSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk =>
    hardyJetIntegral_map_clm_le hJ T k [] (by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 hk)

end NormSq

/-! ## Checks -/

section Checks

variable {n : ℕ}

/-- The zero jet satisfies every jet hypothesis. -/
theorem isHilbertSobolevJet_zero (p : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsHilbertSobolevJet p (fun _ _ => (0 : H) : List (Fin n) → Euc n → H) where
  memLp _ _ := MemLp.zero'
  weak _ _ := fun _ _ _ _ => by simp

end Checks

end ThermalCrystals.Ground
