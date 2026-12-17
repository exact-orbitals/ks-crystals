import ThermalCrystals.SharedWardMultiplierTrace
import ThermalCrystals.SharedWardGibbsStressSum

/-! A primitive L² multiplier acting on every tagged physical eigenket
defines a bounded map into the Hilbert direct sum of the canonical columns. -/

noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl
local notation "H" => SpaceSpinL2 S N
local notation "C₂" => lp (fun _ : ℕ × Fin N => H) 2
local notation "P₂" => Lp ℂ 2 μcell

private def weight (B : GibbsCell M β l hl) (t : ℕ) : ℝ :=
  ((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t

private theorem weight_nonneg (B : GibbsCell M β l hl) (t : ℕ) : 0 ≤ weight B t :=
  mul_nonneg (by positivity) (canonicalGibbs_pos _ _).le

private theorem column_norm (B : GibbsCell M β l hl) (v : H) (t : ℕ) :
    ‖Real.sqrt (weight B t) • v‖^2 = weight B t * ‖v‖^2 := by
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (weight_nonneg B t)]

private theorem joint_columns (B : GibbsCell M β l hl) (v : ℕ → Fin N → H)
    {e : ℝ} (hs : HasSum (fun t => weight B t * ∑ i, ‖v t i‖^2) e) :
    HasSum (fun a : ℕ × Fin N => ‖Real.sqrt (weight B a.1) • v a.1 a.2‖^2) e := by
  let c (a : ℕ × Fin N) := ‖Real.sqrt (weight B a.1) • v a.1 a.2‖^2
  have row (t : ℕ) : (∑' i, c (t,i)) = weight B t * ∑ i, ‖v t i‖^2 := by
    simp only [tsum_fintype,c,column_norm,Finset.mul_sum]
  have all : Summable c := (summable_prod_of_nonneg (f:=c) (fun a => sq_nonneg _)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, by simpa only [row] using hs.summable⟩
  exact all.hasSum_iff.mpr ((all.tsum_prod' fun _ => (hasSum_fintype _).summable).trans <| by
    simp only [row,hs.tsum_eq])

private def columns (B : GibbsCell M β l hl) (v : ℕ → Fin N → H) {e : ℝ}
    (hs : HasSum (fun t => weight B t * ∑ i, ‖v t i‖^2) e) : C₂ :=
  ⟨fun a => Real.sqrt (weight B a.1) • v a.1 a.2,
    (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
      (by simpa using (joint_columns B v hs).summable)⟩

private theorem columns_norm (B : GibbsCell M β l hl) (v : ℕ → Fin N → H) {e : ℝ}
    (hs : HasSum (fun t => weight B t * ∑ i, ‖v t i‖^2) e) :
    ‖columns B v hs‖^2 = e := by
  have h : ‖columns B v hs‖^2 = ∑' a, ‖columns B v hs a‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (columns B v hs)
  exact h.trans (joint_columns B v hs).tsum_eq

private theorem multiplier_energy (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) (f : P₂) :
    HasSum (fun t => weight B t * ∑ i, ‖B.foldedTestColumn cap (Lp.memLp f) t i‖^2)
      (∫ y, ‖f y‖^2 ∂B.primitiveMeasure) := by
  simpa only [weight,mul_assoc] using B.folded_test_column_energy cap (Lp.memLp f)

private theorem multiplier_energy_bound (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) (f : P₂) :
    (∫ y, ‖f y‖^2 ∂B.primitiveMeasure) ≤ ((ENNReal.ofReal U).toReal * L.vol)*‖f‖^2 := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have z := integral_mono_measure (B.primitiveMeasure_le_of_ceiling cap)
    (.of_forall fun y => sq_nonneg ‖f y‖) ((h.smul_measure (c:=ENNReal.ofReal L.vol)
    ENNReal.ofReal_ne_top).smul_measure (c:=ENNReal.ofReal U) ENNReal.ofReal_ne_top)
  have n : (∫ y, ‖f y‖^2 ∂μcell) = ‖f‖^2 := calc
    _ = ∫ y, (inner ℂ (f y) (f y)).re ∂μcell :=
      integral_congr_ae (.of_forall fun _ => (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm)
    _ = (inner ℂ f f).re := integral_re (L2.integrable_inner (𝕜:=ℂ) f f)
    _ = _ := inner_self_eq_norm_sq (𝕜:=ℂ) f
  simpa only [cellMeasure,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (vol_pos L).le,n,mul_assoc] using z

/-- The same signed ensemble used for the Ward current. Each tagged column
is weighted by the square root of its physical occupation per primitive cell. -/
def GibbsCell.foldedCurrentColumns (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) : P₂ →L[ℂ] C₂ := by
  let T : P₂ →ₗ[ℂ] C₂ := {
    toFun := fun f => columns B _ (multiplier_energy B cap f)
    map_add' := fun f g => by
      apply lp.ext
      funext a
      change Real.sqrt (weight B a.1) • B.foldedTestColumn cap (Lp.memLp (f+g)) a.1 a.2 =
        Real.sqrt (weight B a.1) • B.foldedTestColumn cap (Lp.memLp f) a.1 a.2 +
        Real.sqrt (weight B a.1) • B.foldedTestColumn cap (Lp.memLp g) a.1 a.2
      rw [← smul_add]
      apply congrArg (fun u : H => Real.sqrt (weight B a.1) • u)
      apply Lp.ext
      have q := (tag_fold_qmp (hl:=hl) a.2).ae (Lp.coeFn_add f g)
      filter_upwards [q,B.foldedTestColumn_ae cap (Lp.memLp (f+g)) a.1 a.2,
        B.foldedTestColumn_ae cap (Lp.memLp f) a.1 a.2,B.foldedTestColumn_ae cap (Lp.memLp g) a.1 a.2,
        Lp.coeFn_add (B.foldedTestColumn cap (Lp.memLp f) a.1 a.2) (B.foldedTestColumn cap (Lp.memLp g) a.1 a.2)] with x h h1 h2 h3 h4
      simp only [Pi.add_apply] at *
      rw [h1,h4,h,h2,h3,add_mul]
    map_smul' := fun c f => by
      apply lp.ext
      funext a
      change Real.sqrt (weight B a.1) • B.foldedTestColumn cap (Lp.memLp (c • f)) a.1 a.2 =
        c • (Real.sqrt (weight B a.1) • B.foldedTestColumn cap (Lp.memLp f) a.1 a.2)
      rw [smul_comm c]
      apply congrArg (fun u : H => Real.sqrt (weight B a.1) • u)
      apply Lp.ext
      have q := (tag_fold_qmp (hl:=hl) a.2).ae (Lp.coeFn_smul c f)
      filter_upwards [q,B.foldedTestColumn_ae cap (Lp.memLp (c • f)) a.1 a.2,
        B.foldedTestColumn_ae cap (Lp.memLp f) a.1 a.2,Lp.coeFn_smul c (B.foldedTestColumn cap (Lp.memLp f) a.1 a.2)] with x h h1 h2 h3
      simp only [Pi.smul_apply,smul_eq_mul] at *
      rw [h1,h3,h,h2,mul_assoc] }
  apply T.mkContinuous (Real.sqrt ((ENNReal.ofReal U).toReal*L.vol))
  intro f
  have eqn := columns_norm B _ (multiplier_energy B cap f)
  apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (vol_pos L).le)]
  exact eqn.le.trans (multiplier_energy_bound B cap f)

private theorem derivative_energy (B : GibbsCell M β l hl) (j : Fin 3)
    (ek : Summable (fun t => canonicalGibbs B.levels t * (sectorKin S (B.ψ t) (B.ψ t)).re)) :
    Summable (fun t => weight B t * ∑ i, ‖WardPilot.first S (B.ψ t) i j‖^2) := by
  apply Summable.of_nonneg_of_le (fun t => mul_nonneg (weight_nonneg B t)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _ (ek.mul_left (2*((l:ℝ)^3)⁻¹))
  intro t
  have h : (∑ i, ‖WardPilot.first S (B.ψ t) i j‖^2) ≤
      ∑ i : Fin N, ∑ k : Fin 3, ‖WardPilot.first S (B.ψ t) i k‖^2 := by
    exact Finset.sum_le_sum (fun i _ => Finset.single_le_sum
      (fun k _ => sq_nonneg ‖WardPilot.first S (B.ψ t) i k‖) (Finset.mem_univ j))
  rw [SharedWard.first_trace S _ (B.graph t)] at h
  exact (mul_le_mul_of_nonneg_left h (weight_nonneg B t)).trans_eq (by unfold weight; ring)

/-- The Riesz representative of the first, unsymmetrized diagonal derivative.
Both sides of each matrix element are physical columns of the same ensemble. -/
theorem GibbsCell.exists_folded_current_representer (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) (j : Fin 3)
    (ek : Summable (fun t => canonicalGibbs B.levels t * (sectorKin S (B.ψ t) (B.ψ t)).re)) :
    ∃ z : P₂, ∀ f : P₂,
      HasSum (fun t => ((((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t : ℝ):ℂ) *
        ∑ i, inner ℂ (WardPilot.first S (B.ψ t) i j) (B.foldedTestColumn cap (Lp.memLp f) t i))
        (inner ℂ z f) := by
  let D t i := WardPilot.first S (B.ψ t) i j
  let dd : C₂ := columns B D (derivative_energy B j ek).hasSum
  let T := B.foldedCurrentColumns cap
  let F := (innerSL ℂ dd).comp T
  refine ⟨(InnerProductSpace.toDual ℂ P₂).symm F,?_⟩
  intro f
  rw [InnerProductSpace.toDual_symm_apply]
  change HasSum _ (inner ℂ dd (T f))
  have innerSum : HasSum (fun a : ℕ × Fin N => inner ℂ (dd a) (T f a)) (inner ℂ dd (T f)) :=
    lp.hasSum_inner dd (T f)
  have both := innerSum.prod_fiberwise (fun t => hasSum_fintype (fun i : Fin N => inner ℂ (dd (t,i)) (T f (t,i))))
  apply both.congr_fun
  intro t
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let a := Real.sqrt (weight B t)
  have sq : ((a:ℂ)*(a:ℂ)) = (weight B t:ℂ) := by
    rw [←Complex.ofReal_mul, ←sq,Real.sq_sqrt (weight_nonneg B t)]
  symm
  change inner ℂ (a • D t i) (a • B.foldedTestColumn cap (Lp.memLp f) t i) = _
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_left,inner_smul_right]
  change conj (a:ℂ) * ((a:ℂ) * _) = (weight B t:ℂ) * _
  rw [Complex.conj_ofReal,←mul_assoc,sq]

end ThermalCrystals.PhysicalBoundary
