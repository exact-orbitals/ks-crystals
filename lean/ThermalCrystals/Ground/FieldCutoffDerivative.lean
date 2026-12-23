module

public import ThermalCrystals.Ground.CutoffTrialDensity
public import ThermalCrystals.Ground.OneHoleEvenMomentFieldDerivativeMoment
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of the field cutoff

The field energy as a compact integral of a smooth integrand, and its derivative in one spectator
position. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport FieldWeightedJets SmoothMultiplier SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- A Cartesian component of the restored field in physical coordinates. Only the electronic
summands depend on the spectator configuration. -/
def restoredFieldComponent (E : GroundCell M l hl) (η : NeutralSmear) (c : Phys)
    (d : Fin 3) (x : Fin n → Phys) (y : Phys) : ℝ :=
  -partialDeriv d (smearChart S E.cell.green η (clampedCharges M l hl) 0) (c + y) -
    partialDeriv d (smearChart S E.cell.green η [((-1 : ℝ), reducePosition S c)] 0) (c + y) +
      ∑ i, partialDeriv d (smearChart S E.cell.green η [(1, 0)] 0) (c + y - x i)

theorem restoredFieldComponent_smooth (E : GroundCell M l hl) (η : NeutralSmear)
    (c : Phys) (d : Fin 3) :
    ContDiff ℝ ∞ (fun p : (Fin n → Phys) × Phys => restoredFieldComponent E η c d p.1 p.2) := by
  have hobs : ContDiff ℝ ∞ (fun p : (Fin n → Phys) × Phys => c + p.2) :=
    contDiff_const.add contDiff_snd
  unfold restoredFieldComponent
  refine (((partialDeriv_contDiff d (smearChart_contDiff S E.cell.green_eq η _ 0)).comp hobs).neg.sub
    ((partialDeriv_contDiff d (smearChart_contDiff S E.cell.green_eq η _ 0)).comp hobs)).add ?_
  refine ContDiff.sum fun i _ => ?_
  exact (partialDeriv_contDiff d (smearChart_contDiff S E.cell.green_eq η _ 0)).comp
    (hobs.sub ((contDiff_apply ℝ _ i).comp contDiff_fst))

set_option maxHeartbeats 800000 in
private theorem restoredFieldComponent_eq (E : GroundCell M l hl) (η : NeutralSmear)
    (c y : Phys) (d : Fin 3) (x : Fin n → Phys) (q : SectorConfig n)
    (hx : ∀ i, reducePosition S (x i) = (q i).1) :
    restoredFieldComponent E η c d x y =
      neutralField S E.cell.green η
        (chargeList M hl (tagJoin (particles_succ M hl) ((reducePosition S c, 0), q)))
        (reducePosition S (c + y)) d := by
  rw [neutralField_chargeList_tagJoin M η hl E.cell.green_eq]
  have hfixed (X : List (ℝ × Cell)) :
      partialDeriv d (smearChart S E.cell.green η X 0) (c + y) =
        -neutralField S E.cell.green η X (reducePosition S (c + y)) d := by
    have hgrad := smeared_chart_gradient S E.cell.green_eq η X 0 (c + y)
    change gradient (smearChart S E.cell.green η X 0) (c + y) =
      -neutralField S E.cell.green η X (toCell (0 + toCoord S (c + y))) at hgrad
    rw [zero_add] at hgrad
    have hco := congrArg (fun v : Phys => v d) hgrad
    rw [← gradient_apply_eq_partialDeriv]
    exact hco
  have hElectronic :
      (∑ i, partialDeriv d (smearChart S E.cell.green η [(1, 0)] 0) (c + y - x i)) =
        neutralField S E.cell.green η (electronCharges q) (reducePosition S (c + y)) d := by
    rw [neutralField_electronCharges_eq_sum S E.cell.green_eq η q (c + y) d]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := singleElectronFieldLift_eq_neg_neutralField S E.cell.green_eq η (c + y) (x i) d
    change partialDeriv d (smearChart S E.cell.green η [(1, 0)] 0) (c + y - x i) = _ at he
    rwa [hx i] at he
  unfold restoredFieldComponent
  rw [hfixed, hfixed, hElectronic]
  simp only [neg_neg, sub_neg_eq_add, PiLp.add_apply]

/-- The squared restored field, as a function of the spectator positions and the observation
point. -/
def restoredFieldIntegrand (E : GroundCell M l hl) (η : NeutralSmear) (c : Phys)
    (x : Fin n → Phys) (y : Phys) : ℝ :=
  ∑ d : Fin 3, restoredFieldComponent E η c d x y ^ 2

private theorem restoredFieldIntegrand_smooth (E : GroundCell M l hl)
    (η : NeutralSmear) (c : Phys) :
    ContDiff ℝ ∞ (Function.uncurry (restoredFieldIntegrand E η c)) := by
  change ContDiff ℝ ∞ (fun p : (Fin n → Phys) × Phys =>
    ∑ d : Fin 3, restoredFieldComponent E η c d p.1 p.2 ^ 2)
  exact ContDiff.sum (s := Finset.univ) fun d _ => (restoredFieldComponent_smooth E η c d).pow 2

theorem restoredFieldEnergy_eq_integral (E : GroundCell M l hl)
    (η : NeutralSmear) (a D : ℝ) (c : Phys) (x : Fin n → Phys) (q : SectorConfig n)
    (hx : ∀ i, reducePosition S (x i) = (q i).1) :
    restoredFieldEnergy E η a D c q =
      ∫ y in closedBall (0 : Phys) (2 * D + a), restoredFieldIntegrand E η c x y := by
  let X := chargeList M hl (tagJoin (particles_succ M hl) ((reducePosition S c, 0), q))
  unfold restoredFieldEnergy CubePartition.fieldEnergy
  refine setIntegral_congr_fun measurableSet_closedBall fun y _ => ?_
  change ‖gradient (fun r => smearedPotential S E.cell.green η X
    (toCell (toCoord S c + toCoord S r))) y‖ ^ 2 = _
  rw [smeared_chart_gradient S E.cell.green_eq η X (toCoord S c) y, norm_neg]
  have hcoord : toCoord S (c + y) = toCoord S c + toCoord S y := Matrix.mulVec_add _ _ _
  rw [← hcoord, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun d _ => congrArg (fun v : ℝ => v ^ 2)
    (restoredFieldComponent_eq E η c y d x q hx).symm

/-- The cutoff of the restored field energy as a function of the spectator positions. -/
def fieldCutoffSymbol (E : GroundCell M l hl) (η : NeutralSmear)
    (a D : ℝ) (c : Phys) (χ : ℝ → ℝ) (T : ℝ) (q : Fin n → Cell) : ℝ :=
  χ (restoredFieldEnergy E η a D c (fun i => (q i, 0)) / T)

private theorem fieldCutoff_lift_eq_integral (E : GroundCell M l hl)
    (η : NeutralSmear) (a D : ℝ) (c : Phys) (χ : ℝ → ℝ) (T : ℝ) :
    lift S (fieldCutoffSymbol E η a D c χ T) =
      fun x => χ ((∫ y in closedBall (0 : Phys) (2 * D + a),
        restoredFieldIntegrand E η c x y) / T) := by
  funext x
  unfold lift fieldCutoffSymbol
  rw [restoredFieldEnergy_eq_integral E η a D c x _ (fun _ => rfl)]

theorem fieldCutoff_symbol_contDiff (E : GroundCell M l hl) (η : NeutralSmear)
    (a D : ℝ) (c : Phys) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (T : ℝ) :
    ContDiff ℝ 1 (lift S (fieldCutoffSymbol E η a D c χ T)) := by
  have hEnergy : ContDiff ℝ 1 (fun x => ∫ y in closedBall (0 : Phys) (2 * D + a),
      restoredFieldIntegrand E η c x y) := by
    rw [← contDiffOn_univ]
    refine ContDiffOn.parametric_integral isOpen_univ (isCompact_closedBall _ _) Subset.rfl ?_
      ((isCompact_closedBall (0 : Phys) (2 * D + a)).measure_lt_top.ne)
    exact ((restoredFieldIntegrand_smooth E η c).of_le (by simp)).contDiffOn
  rw [fieldCutoff_lift_eq_integral E η a D c χ T]
  exact hχ.comp (hEnergy.div_const T)

/-- The periodic symbol represents the cutoff, which does not depend on the spins. -/
theorem fieldCutoff_rep_eq (E : GroundCell M l hl) (η : NeutralSmear)
    (a D : ℝ) (c : Phys) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (T : ℝ) (q : SectorConfig n) :
    rep S _ (fieldCutoff_symbol_contDiff E η a D c χ hχ T) q =
      χ (restoredFieldEnergy E η a D c q / T) := by
  let x (i : Fin n) := chartPoint S c (q i).1
  have hx (i : Fin n) : reducePosition S (x i) = (q i).1 := reducePosition_chartPoint S c (q i).1
  change χ (restoredFieldEnergy E η a D c (fun i => ((q i).1, 0)) / T) = _
  let q₀ : SectorConfig n := fun i => ((q i).1, 0)
  exact congrArg (fun u : ℝ => χ (u / T))
    ((restoredFieldEnergy_eq_integral E η a D c x q₀ hx).trans
      (restoredFieldEnergy_eq_integral E η a D c x q hx).symm)

private theorem compact_cutoff_integral_fderiv (f : Phys → Phys → ℝ) (O : Set Phys)
    (hO : IsCompact O) (hF : ContDiff ℝ 1 (Function.uncurry f))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (T : ℝ) (x e : Phys) :
    fderiv ℝ (fun v => χ ((∫ y in O, f v y) / T)) x e =
      (deriv χ ((∫ y in O, f x y) / T) / T) *
        ∫ y in O, fderiv ℝ (fun v => f v y) x e := by
  let F : Phys → ℝ := fun v => ∫ y in O, f v y
  let L : Phys →L[ℝ] ℝ := ∫ y in O, fderiv ℝ (fun v => f v y) x
  have hDeriv : HasFDerivAt F L x :=
    hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := f)
      (x₀ := x) (u := univ) univ_mem hO hO.measure_lt_top.ne Subset.rfl hF.contDiffOn
  have hSlice (y : Phys) :
      fderiv ℝ (fun v => f v y) x =
        (fderiv ℝ (Function.uncurry f) (x, y)).comp (ContinuousLinearMap.inl ℝ Phys Phys) :=
    (((hF.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x
      (hasFDerivAt_prodMk_left x y)).fderiv
  have hCont : Continuous (fun y => fderiv ℝ (fun v => f v y) x) := by
    simp only [hSlice]
    exact ((hF.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hDiv : HasFDerivAt (fun v => F v / T) (T⁻¹ • L) x := by
    have he : (T⁻¹ • F) = fun v => F v / T := by
      funext v
      exact (div_eq_inv_mul _ _).symm
    rw [← he]
    exact hDeriv.const_smul T⁻¹
  have hχDiff : HasDerivAt χ (deriv χ (F x / T)) (F x / T) :=
    (hχ.differentiable (by simp) (F x / T)).hasDerivAt
  have hChain : HasFDerivAt (fun v => χ (F v / T))
      (deriv χ (F x / T) • (T⁻¹ • L)) x := hχDiff.comp_hasFDerivAt x hDiv
  have hEval : L e = ∫ y in O, fderiv ℝ (fun v => f v y) x e :=
    ContinuousLinearMap.integral_apply (hCont.continuousOn.integrableOn_compact hO) e
  change fderiv ℝ (fun v => χ (F v / T)) x e =
    deriv χ (F x / T) / T * ∫ y in O, fderiv ℝ (fun v => f v y) x e
  rw [hChain.fderiv, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, hEval]
  ring

/-- The derivative of a periodic symbol in one spectator position, when its lift is a scalar cutoff
of a compact integral. -/
private theorem periodic_cutoff_coordinate_fderiv {L : Lattice} {m : ℕ}
    (g : (Fin m → Cell) → ℝ) (hg : ContDiff ℝ 1 (lift L g))
    (q : SectorConfig m) (x : Fin m → Phys) (i : Fin m) (j : Fin 3)
    (hx : ∀ k, greenProjection L (x k) = (q k).1)
    (f : Phys → Phys → ℝ) (O : Set Phys) (hO : IsCompact O)
    (hF : ContDiff ℝ 1 (Function.uncurry f)) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (T : ℝ)
    (hEq : (fun v => lift L g (Function.update x i v)) =
      fun v => χ ((∫ y in O, f v y) / T)) (fieldValue : ℝ)
    (hVal : (∫ y in O, f (x i) y) = fieldValue) :
    let e : Phys := EuclideanSpace.single j (1 : ℝ);
    (@SpectatorSymbol.first L m g hg).d i j q =
      (deriv χ (fieldValue / T) / T) * ∫ y in O, fderiv ℝ (fun v => f v y) (x i) e := by
  intro e
  have hSlot : (@SpectatorSymbol.first L m g hg).d i j q =
      fderiv ℝ (fun v => lift L g (Function.update x i v)) (x i) e :=
    @SpectatorSymbol.first_eq_index L m g hg i j q x hx
  have hInt := compact_cutoff_integral_fderiv f O hO hF χ hχ T (x i) e
  rw [hVal] at hInt
  rw [hSlot, hEq]
  exact hInt

private theorem contDiff_observation_after_coordinate_update {m : ℕ}
    (F : (Fin m → Phys) × Phys → ℝ) (hF : ContDiff ℝ 1 F)
    (x : Fin m → Phys) (i : Fin m) :
    ContDiff ℝ 1 (fun p : Phys × Phys => F (Function.update x i p.1, p.2)) := by
  let updateSlot : Phys → Fin m → Phys := Function.update x i
  have hUpdateSlot : ContDiff ℝ 1 updateSlot := contDiff_update (𝕜 := ℝ) 1 x i
  have hFirst : ContDiff ℝ 1 (Prod.fst : Phys × Phys → Phys) := contDiff_fst
  have hSecond : ContDiff ℝ 1 (Prod.snd : Phys × Phys → Phys) := contDiff_snd
  have hConfig : ContDiff ℝ 1 (fun p : Phys × Phys => updateSlot p.1) :=
    hUpdateSlot.comp hFirst
  let input : Phys × Phys → (Fin m → Phys) × Phys := fun p => (updateSlot p.1, p.2)
  have hInput : ContDiff ℝ 1 input := hConfig.prodMk hSecond
  exact hF.comp hInput

private theorem fieldCutoff_first_eq_integral_at (E : GroundCell M l hl) (η : NeutralSmear)
    (a D : ℝ) (c : Phys) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (T : ℝ)
    (q : SectorConfig n) (x : Fin n → Phys) (i : Fin n) (j : Fin 3)
    (hx : ∀ k, reducePosition S (x k) = (q k).1) :
    let e : Phys := EuclideanSpace.single j (1 : ℝ);
    (@SpectatorSymbol.first S n (fieldCutoffSymbol E η a D c χ T)
      (fieldCutoff_symbol_contDiff E η a D c χ hχ T)).d i j q =
      (deriv χ (restoredFieldEnergy E η a D c q / T) / T) *
        ∫ y in closedBall (0 : Phys) (2 * D + a),
          fderiv ℝ (fun v => restoredFieldIntegrand E η c (Function.update x i v) y) (x i) e := by
  classical
  let g : (Fin n → Cell) → ℝ := fieldCutoffSymbol E η a D c χ T
  let O : Set Phys := closedBall (0 : Phys) (2 * D + a)
  let f : Phys → Phys → ℝ := fun v y => restoredFieldIntegrand E η c (Function.update x i v) y
  have hg : ContDiff ℝ 1 (lift S g) := fieldCutoff_symbol_contDiff E η a D c χ hχ T
  have hEq : (fun v => lift S g (Function.update x i v)) =
      fun v => χ ((∫ y in O, f v y) / T) :=
    congrArg (fun G : (Fin n → Phys) → ℝ => G ∘ Function.update x i)
      (fieldCutoff_lift_eq_integral E η a D c χ T)
  have hVal : (∫ y in O, f (x i) y) = restoredFieldEnergy E η a D c q := by
    have hRead := restoredFieldEnergy_eq_integral E η a D c x q hx
    simpa only [O, f, Function.update_eq_self] using hRead.symm
  let integrand : (Fin n → Phys) × Phys → ℝ :=
    fun p => restoredFieldIntegrand E η c p.1 p.2
  have hIntegrand : ContDiff ℝ 1 integrand :=
    (restoredFieldIntegrand_smooth E η c).of_le (by simp)
  have hSlotSmooth : ContDiff ℝ 1 (Function.uncurry f) :=
    contDiff_observation_after_coordinate_update integrand hIntegrand x i
  exact @periodic_cutoff_coordinate_fderiv S n g hg q x i j hx f O
    (isCompact_closedBall (0 : Phys) (2 * D + a))
    hSlotSmooth χ hχ T hEq
    (restoredFieldEnergy E η a D c q) hVal

/-- The derivative of the cutoff in one spectator position, in the chart of that spectator. -/
theorem fieldCutoff_first_eq_integral (E : GroundCell M l hl) (η : NeutralSmear)
    (a D : ℝ) (c : Phys) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (T : ℝ)
    (q : SectorConfig n) (i : Fin n) (j : Fin 3) :
    let x : Fin n → Phys := fun k => chartPoint S c (q k).1;
    let e : Phys := EuclideanSpace.single j (1 : ℝ);
    (@SpectatorSymbol.first S n (fieldCutoffSymbol E η a D c χ T)
      (fieldCutoff_symbol_contDiff E η a D c χ hχ T)).d i j q =
      (deriv χ (restoredFieldEnergy E η a D c q / T) / T) *
        ∫ y in closedBall (0 : Phys) (2 * D + a),
          fderiv ℝ (fun v => restoredFieldIntegrand E η c (Function.update x i v) y) (x i) e := by
  exact fieldCutoff_first_eq_integral_at E η a D c χ hχ T q
    (fun k => chartPoint S c (q k).1) i j (fun k => reducePosition_chartPoint S c (q k).1)

/-- The derivative in one spectator position differentiates only the summand of that spectator. -/
theorem restoredFieldComponent_partial (E : GroundCell M l hl) (η : NeutralSmear)
    (c y : Phys) (x : Fin n → Phys) (i : Fin n) (j d : Fin 3) :
    fderiv ℝ (fun v => restoredFieldComponent E η c d (Function.update x i v) y)
      (x i) (EuclideanSpace.single j 1) =
        -partialDeriv j (partialDeriv d (smearChart S E.cell.green η [(1, 0)] 0)) (c + y - x i) := by
  classical
  let P := partialDeriv d (smearChart S E.cell.green η [(1, 0)] 0)
  have h (v : Phys) : (∑ k, P (c + y - Function.update x i v k)) =
      P (c + y - v) + ∑ k ∈ Finset.univ.erase i, P (c + y - x k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg (P (c + y - v) + ·) (Finset.sum_congr rfl fun k hk =>
      congrArg (fun u => P (c + y - u)) (Function.update_of_ne (Finset.ne_of_mem_erase hk) v x))
  have hFun : (fun v => restoredFieldComponent E η c d (Function.update x i v) y) =
      fun v => (-partialDeriv d (smearChart S E.cell.green η (clampedCharges M l hl) 0) (c + y) -
        partialDeriv d (smearChart S E.cell.green η [((-1 : ℝ), reducePosition S c)] 0) (c + y)) +
        (P (c + y - v) + ∑ k ∈ Finset.univ.erase i, P (c + y - x k)) := by
    funext v
    unfold restoredFieldComponent
    exact congrArg (_ + ·) (h v)
  rw [hFun, fderiv_const_add, fderiv_add_const]
  exact partialDeriv_comp_sub_left (c + y) P j (x i)

/-- The derivative of the integrand is twice the field component times the derivative of the
component of the moving electron. -/
theorem restoredFieldIntegrand_partial (E : GroundCell M l hl) (η : NeutralSmear)
    (c y : Phys) (x : Fin n → Phys) (i : Fin n) (j : Fin 3) :
    fderiv ℝ (fun v => restoredFieldIntegrand E η c (Function.update x i v) y)
      (x i) (EuclideanSpace.single j 1) =
      2 * ∑ d : Fin 3, restoredFieldComponent E η c d x y *
        (-partialDeriv j (partialDeriv d (smearChart S E.cell.green η [(1, 0)] 0)) (c + y - x i)) := by
  classical
  have hDiff (d : Fin 3) : DifferentiableAt ℝ
      (fun v => restoredFieldComponent E η c d (Function.update x i v) y) (x i) :=
    (((restoredFieldComponent_smooth E η c d).differentiable (by simp)).comp
      (((contDiff_update 1 x i).differentiable (by simp)).prodMk (differentiable_const y))) _
  unfold restoredFieldIntegrand
  have hSum := fderiv_fun_sum
    (u := (Finset.univ : Finset (Fin 3)))
    (A := fun d v => restoredFieldComponent E η c d (Function.update x i v) y ^ 2)
    (x := x i) (fun d _ => (hDiff d).pow 2)
  rw [hSum, sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  change fderiv ℝ ((fun v => restoredFieldComponent E η c d (Function.update x i v) y) ^ (2 : ℕ))
    (x i) (EuclideanSpace.single j 1) = _
  rw [fderiv_pow 2 (hDiff d), smul_apply, smul_eq_mul,
    Function.update_eq_self, restoredFieldComponent_partial]
  ring

end ThermalCrystals.Ground.AveragedRotation
