import ThermalCrystals.FlowEuclidean
import Mathlib.MeasureTheory.Function.Jacobian

/-! Descent of a smooth periodic coordinate flow and its Jacobian to the cell. -/

open Set Function Filter Topology ContinuousLinearMap MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace ThermalCrystals.Flow

abbrev Reduced := Fin 3 → ℝ

def intShift (m : Fin 3 → ℤ) : Reduced := fun i => m i

theorem toCell_add_int (x : Reduced) (m : Fin 3 → ℤ) :
    toCell (x + intShift m) = toCell x := by
  funext i
  have h : ((m i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m i, by simp⟩
  change ((x i + (m i : ℝ) : ℝ) : UnitAddCircle) = _
  rw [AddCircle.coe_add, h, add_zero]
  rfl

theorem exists_intShift_of_toCell_eq {x y : Reduced} (h : toCell x = toCell y) :
    ∃ m : Fin 3 → ℤ, x = y + intShift m := by
  have hh (i : Fin 3) : ∃ n : ℤ, (n : ℝ) = x i - y i := by
    have he : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun h i
    have hz : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, he, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    exact ⟨n, by simpa using hn⟩
  choose m hm using hh
  refine ⟨m, ?_⟩
  funext i
  change x i = y i + (m i : ℝ)
  rw [hm]
  ring

theorem quotient_toCell : IsOpenQuotientMap toCell := by
  change IsOpenQuotientMap (Pi.map fun _ : Fin 3 => ((↑) : ℝ → UnitAddCircle))
  apply IsOpenQuotientMap.piMap
  intro _
  exact ⟨Quotient.mk_surjective, AddCircle.continuous_mk' 1, QuotientAddGroup.isOpenMap_coe⟩

private def chooseReal (q : Cell) : Reduced := (quotient_toCell.surjective q).choose

private theorem toCell_chooseReal (q : Cell) : toCell (chooseReal q) = q :=
  (quotient_toCell.surjective q).choose_spec

private def descend {A : Type*} (f : Reduced → A) (q : Cell) : A := f (chooseReal q)

private theorem descend_apply {A : Type*} {f : Reduced → A}
    (hf : ∀ x m, f (x + intShift m) = f x) (x : Reduced) :
    descend f (toCell x) = f x := by
  obtain ⟨m, hm⟩ := exists_intShift_of_toCell_eq (toCell_chooseReal (toCell x))
  exact (congrArg f hm).trans (hf x m)

private theorem descend_continuous {A : Type*} [TopologicalSpace A] {f : Reduced → A}
    (hf : ∀ x m, f (x + intShift m) = f x) (hc : Continuous f) : Continuous (descend f) := by
  apply quotient_toCell.isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def, descend_apply hf] using hc

/-- Descent is built from an integer-periodic reduced field.
Conjugating by the constant lattice basis gives the corresponding physical flow. -/
structure PeriodicFlow where
  field : Reduced → Reduced
  lipschitz : ∃ K, LipschitzWith K field
  periodic : ∀ (x : Reduced) (m : Fin 3 → ℤ), field (x + intShift m) = field x
  evol : EuclideanFlow field

theorem PeriodicFlow.shift (F : PeriodicFlow) (t : ℝ) (x : Reduced) (m : Fin 3 → ℤ) :
    F.evol.map t (x + intShift m) = F.evol.map t x + intShift m := by
  obtain ⟨K, hK⟩ := F.lipschitz
  exact F.evol.shift hK _ (fun y => F.periodic y m) t x

theorem PeriodicFlow.add (F : PeriodicFlow) (t s : ℝ) (x : Reduced) :
    F.evol.map (t+s) x = F.evol.map t (F.evol.map s x) := by
  obtain ⟨K, hK⟩ := F.lipschitz
  exact F.evol.add hK t s x

/-- The descended map acts on reduced coordinates of the physical cell. -/
def PeriodicFlow.cellMap (F : PeriodicFlow) (t : ℝ) : Cell → Cell :=
  descend (toCell ∘ F.evol.map t)

theorem PeriodicFlow.cellMap_apply (F : PeriodicFlow) (t : ℝ) (x : Reduced) :
    F.cellMap t (toCell x) = toCell (F.evol.map t x) :=
  descend_apply (fun y m => by simp only [Function.comp_def, F.shift, toCell_add_int]) x

theorem PeriodicFlow.cellMap_continuous (F : PeriodicFlow) (t : ℝ) : Continuous (F.cellMap t) :=
  descend_continuous (fun x m => by simp only [Function.comp_def, F.shift, toCell_add_int])
    (quotient_toCell.continuous.comp (F.evol.smooth_at_time t).continuous)

theorem PeriodicFlow.fderiv_intShift (F : PeriodicFlow) (t : ℝ) (x : Reduced) (m : Fin 3 → ℤ) :
    fderiv ℝ (F.evol.map t) (x + intShift m) = fderiv ℝ (F.evol.map t) x := by
  rw [← fderiv_comp_add_right (intShift m)]
  simp only [F.shift, fderiv_add_const]

/-- Determinant of the spatial derivative in reduced coordinates. A
constant change of basis to physical coordinates preserves this determinant. -/
def PeriodicFlow.jac (F : PeriodicFlow) (t : ℝ) (x : Reduced) : ℝ :=
  LinearMap.det (fderiv ℝ (F.evol.map t) x).toLinearMap

theorem PeriodicFlow.spatialDeriv_smooth (F : PeriodicFlow) :
    ContDiff ℝ ∞ (fun p : ℝ × Reduced => fderiv ℝ (F.evol.map p.1) p.2) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Reduced
  have h (p : ℝ × Reduced) :
      fderiv ℝ (F.evol.map p.1) p.2 =
        (fderiv ℝ (fun q : ℝ × Reduced => F.evol.map q.1 q.2) p).comp L := by
    have hpair : HasFDerivAt (fun x : Reduced => (p.1,x)) L p.2 := by
      exact (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have he := (F.evol.smooth.differentiable (by simp) p).hasFDerivAt.comp p.2 hpair
    exact he.fderiv
  simp_rw [h]
  exact (F.evol.smooth.fderiv_right (by simp)).clm_comp contDiff_const

private theorem smooth_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : X → Reduced →L[ℝ] Reduced} (hD : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ (fun p => LinearMap.det (D p).toLinearMap) := by
  simp only [← LinearMap.det_toMatrix', Matrix.det_apply, LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.const_smul
  have hs (j : Fin 3) : ContDiff ℝ ∞ (fun p => D p (Pi.single j 1) (σ j)) :=
    (contDiff_pi.mp (hD.clm_apply (contDiff_const (c := Pi.single j 1)))) (σ j)
  simp only [Fin.prod_univ_three]
  exact ((hs 0).mul (hs 1)).mul (hs 2)

theorem PeriodicFlow.jac_smooth (F : PeriodicFlow) :
    ContDiff ℝ ∞ (fun p : ℝ × Reduced => F.jac p.1 p.2) :=
  smooth_det F.spatialDeriv_smooth

theorem PeriodicFlow.jac_zero (F : PeriodicFlow) (x : Reduced) : F.jac 0 x = 1 := by
  have h : F.evol.map 0 = id := funext F.evol.zero
  simp [jac, h, fderiv_id, LinearMap.det_id]

theorem PeriodicFlow.jac_add (F : PeriodicFlow) (t s : ℝ) (x : Reduced) :
    F.jac (t+s) x = F.jac t (F.evol.map s x) * F.jac s x := by
  have he : F.evol.map (t+s) = F.evol.map t ∘ F.evol.map s := funext (F.add t s)
  unfold jac
  rw [he, fderiv_comp x ((F.evol.smooth_at_time t).differentiable (by simp) _)
    ((F.evol.smooth_at_time s).differentiable (by simp) _)]
  exact LinearMap.det_comp _ _

theorem PeriodicFlow.jac_pos (F : PeriodicFlow) (t : ℝ) (x : Reduced) : 0 < F.jac t x := by
  have hnz (r : ℝ) : F.jac r x ≠ 0 := by
    intro h
    have h' := F.jac_add (-r) r x
    rw [neg_add_cancel, F.jac_zero, h, mul_zero] at h'
    exact one_ne_zero h'
  by_contra! h
  have hc : Continuous (fun r => F.jac r x) :=
    F.jac_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hn : (0 : ℝ) ∈ range (fun r => F.jac r x) :=
    intermediate_value_univ t 0 hc ⟨h, by rw [F.jac_zero]; exact zero_le_one⟩
  obtain ⟨r, hr⟩ := hn
  exact hnz r hr

/-- The positive Jacobian evaluated at a cell point. -/
def PeriodicFlow.cellJac (F : PeriodicFlow) (t : ℝ) : Cell → ℝ := descend (F.jac t)

theorem PeriodicFlow.cellJac_apply (F : PeriodicFlow) (t : ℝ) (x : Reduced) :
    F.cellJac t (toCell x) = F.jac t x :=
  descend_apply (fun y m => by simp only [jac, F.fderiv_intShift]) x

theorem PeriodicFlow.cellJac_pos (F : PeriodicFlow) (t : ℝ) (q : Cell) : 0 < F.cellJac t q := by
  obtain ⟨x, rfl⟩ := quotient_toCell.surjective q
  rw [F.cellJac_apply]
  exact F.jac_pos _ _

theorem PeriodicFlow.cellJac_continuous (F : PeriodicFlow) (t : ℝ) :
    Continuous (F.cellJac t) :=
  descend_continuous (fun y m => by simp only [jac, F.fderiv_intShift])
    (F.jac_smooth.continuous.comp (continuous_const.prodMk continuous_id))

theorem exists_cube_translate (x : Reduced) :
    ∃ (y : Reduced) (m : Fin 3 → ℤ), (∀ i, y i ∈ Icc (0 : ℝ) 1) ∧ x = y + intShift m := by
  let hp : (0 : ℝ) < 1 := by norm_num
  refine ⟨fun i => toIcoMod hp 0 (x i), fun i => toIcoDiv hp 0 (x i), ?_, ?_⟩
  · exact fun i => Ico_subset_Icc_self (toIcoMod_mem_Ico' hp (x i))
  · funext i
    change x i = toIcoMod hp 0 (x i) + (toIcoDiv hp 0 (x i) : ℝ)
    symm
    simpa using toIcoMod_add_toIcoDiv_zsmul hp 0 (x i)

private theorem periodic_bound {Y : Type*} [NormedAddCommGroup Y] {f : ℝ × Reduced → Y}
    (hf : Continuous f) (hp : ∀ t x m, f (t,x + intShift m) = f (t,x)) (T : ℝ) :
    ∃ C > 0, ∀ t, |t| ≤ T → ∀ x, ‖f (t,x)‖ ≤ C := by
  let K := Icc (-T) T ×ˢ (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨C, hC, hb⟩ := (hK.image hf).isBounded.exists_pos_norm_le
  refine ⟨C, hC, fun t ht x => ?_⟩
  obtain ⟨y, m, hy, rfl⟩ := exists_cube_translate x
  rw [hp]
  exact hb _ ⟨(t,y), ⟨abs_le.mp ht, mem_univ_pi.mpr hy⟩, rfl⟩

private theorem fderiv_periodic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Reduced → Y} (hp : ∀ x m, b (x + intShift m) = b x) (x : Reduced) (m : Fin 3 → ℤ) :
    fderiv ℝ b (x + intShift m) = fderiv ℝ b x := by
  rw [← fderiv_comp_add_right (intShift m)]
  simp only [hp]

/-- A smooth periodic field is globally Lipschitz because its derivative
is periodic and bounded on a closed fundamental cube. -/
theorem periodic_field_lipschitz {b : Reduced → Reduced} (hb : ContDiff ℝ ∞ b)
    (hp : ∀ x m, b (x + intShift m) = b x) : ∃ K, LipschitzWith K b := by
  have hc : Continuous (fun p : ℝ × Reduced => fderiv ℝ b p.2) :=
    (hb.continuous_fderiv (by simp)).comp continuous_snd
  obtain ⟨C, hC, h⟩ := periodic_bound hc (fun _ => fderiv_periodic hp) 0
  refine ⟨⟨C,hC.le⟩, lipschitzWith_of_nnNorm_fderiv_le (hb.differentiable (by simp)) ?_⟩
  exact fun x => h 0 (by simp) x

/-- Construct the periodic flow from the Euclidean smooth ODE input. -/
def PeriodicFlow.ofField (h : GlobalSmoothEuclideanODE)
    (b : Reduced → Reduced) (hb : ContDiff ℝ ∞ b)
    (hp : ∀ x m, b (x + intShift m) = b x) : PeriodicFlow where
  field := b
  lipschitz := periodic_field_lipschitz hb hp
  periodic := hp
  evol := EuclideanFlow.ofODE h hb (periodic_field_lipschitz hb hp)

/-- A constant reduced field gives a rigid translation of the cell. -/
def PeriodicFlow.translation (p : Reduced) : PeriodicFlow where
  field := fun _ => p
  lipschitz := ⟨0, LipschitzWith.const p⟩
  periodic := fun _ _ => rfl
  evol := EuclideanFlow.translation p

theorem PeriodicFlow.cellMap_translation_probe (p x : Reduced) (t : ℝ) :
    (PeriodicFlow.translation p).cellMap t (toCell x) = toCell (x + t • p) :=
  (PeriodicFlow.translation p).cellMap_apply t x

end ThermalCrystals.Flow
