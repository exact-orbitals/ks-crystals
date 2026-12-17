import ThermalCrystals.FlowTransportBasic

/-! Smooth periodic representatives for the physical sector flow. -/

open MeasureTheory Set Function Filter Topology ContinuousLinearMap
open scoped ContDiff ENNReal BigOperators

noncomputable section

namespace ThermalCrystals

open ThermalCrystals.Flow

variable {N : ℕ}

abbrev ReducedConfig (N : ℕ) := Fin N → Reduced

/-- Lift the spatial coordinates, keeping the spin string fixed. -/
def flowPack (s : SectorSpin N) (x : ReducedConfig N) : SectorConfig N :=
  fun i => (toCell (x i), s i)

/-- Classical smoothness of a periodic spin component in the reduced coordinates. -/
def FlowSmoothRepresentative (u : SectorConfig N → ℂ) : Prop :=
  ∀ s : SectorSpin N, ContDiff ℝ ∞ (fun x : ReducedConfig N => u (flowPack s x))

theorem flowPack_surj (q : SectorConfig N) :
    ∃ (s : SectorSpin N) (x : ReducedConfig N), flowPack s x = q := by
  choose x hx using fun i => quotient_toCell.surjective (q i).1
  refine ⟨fun i => (q i).2, x, ?_⟩
  funext i
  exact Prod.ext (hx i) rfl

private def spatialQuotient (x : ReducedConfig N) : Fin N → Cell := fun i => toCell (x i)

private theorem spatialQuotient_open : IsOpenQuotientMap (spatialQuotient (N := N)) :=
  IsOpenQuotientMap.piMap (fun _ => quotient_toCell)

def configShifts (m : Fin N → Fin 3 → ℤ) : ReducedConfig N :=
  fun i => intShift (m i)

private theorem spatialQuotient_shift (x : ReducedConfig N) (m : Fin N → Fin 3 → ℤ) :
    spatialQuotient (x + configShifts m) = spatialQuotient x := by
  funext i
  exact toCell_add_int (x i) (m i)

private theorem spatialQuotient_eq_shift {x y : ReducedConfig N}
    (h : spatialQuotient x = spatialQuotient y) : ∃ m, x = y + configShifts m := by
  choose m hm using fun i => exists_intShift_of_toCell_eq (congrFun h i)
  exact ⟨m, funext hm⟩

private def spinString (q : SectorConfig N) : SectorSpin N := fun i => (q i).2
private def spatialString (q : SectorConfig N) : Fin N → Cell := fun i => (q i).1
private theorem spinString_continuous : Continuous (spinString (N := N)) :=
  continuous_pi fun i => (continuous_apply i).snd
private theorem spatialString_continuous : Continuous (spatialString (N := N)) :=
  continuous_pi fun i => (continuous_apply i).fst

private def descendSpatial {Y : Type*} (f : ReducedConfig N → Y) (r : Fin N → Cell) : Y :=
  f (spatialQuotient_open.surjective r).choose

private theorem descendSpatial_eval {Y : Type*} {f : ReducedConfig N → Y}
    (h : ∀ x m, f (x + configShifts m) = f x) (x : ReducedConfig N) :
    descendSpatial f (spatialQuotient x) = f x := by
  obtain ⟨m,hm⟩ := spatialQuotient_eq_shift
    (spatialQuotient_open.surjective (spatialQuotient x)).choose_spec
  exact (congrArg f hm).trans (h _ _)

private theorem descendSpatial_continuous {Y : Type*} [TopologicalSpace Y] {f : ReducedConfig N → Y}
    (h : ∀ x m, f (x + configShifts m) = f x) (hf : Continuous f) :
    Continuous (descendSpatial f) := by
  apply spatialQuotient_open.isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def, descendSpatial_eval h] using hf

private theorem continuous_spinwise {Y : Type*} [TopologicalSpace Y]
    {f : SectorSpin N → (Fin N → Cell) → Y} (hf : ∀ s, Continuous (f s)) :
    Continuous (fun q => f (spinString q) (spatialString q)) := by
  rw [continuous_iff_continuousAt]
  intro q
  have he : ∀ᶠ p in 𝓝 q, spinString p = spinString q :=
    spinString_continuous.continuousAt.tendsto.eventually
      ((isOpen_discrete {spinString q}).mem_nhds (mem_singleton _))
  exact ((hf (spinString q)).comp spatialString_continuous).continuousAt.congr
    (he.mono fun p hp => by simp only [Function.comp_def, hp])

def physicalDirection (S : Lattice) (i : Fin N) (j : Fin 3) : ReducedConfig N :=
  Pi.single i (toCoord S (EuclideanSpace.single j 1))

private theorem flowPack_axis (S : Lattice) (s : SectorSpin N) (x : ReducedConfig N)
    (i : Fin N) (j : Fin 3) (t : ℝ) :
    sectorDisplace S (sectorAxis i j t) (flowPack s x) =
      flowPack s (x + t • physicalDirection S i j) := by
  funext k
  refine Prod.ext (funext fun a => ?_) rfl
  change ((toCoord S (sectorAxis i j t k) a : ℝ) : UnitAddCircle) + (x k a : UnitAddCircle) =
    ((x k a + t * physicalDirection S i j k a : ℝ) : UnitAddCircle)
  rw [AddCircle.coe_add, add_comm]
  congr 1
  classical
  by_cases h : k = i
  · subst k
    simp only [sectorAxis, physicalDirection, Pi.single_eq_same, toCoord]
    change (S.A⁻¹.mulVec (t • fun l => (EuclideanSpace.single j (1 : ℝ)) l) a : UnitAddCircle) =
      (t * S.A⁻¹.mulVec (fun l => (EuclideanSpace.single j (1 : ℝ)) l) a : ℝ)
    rw [Matrix.mulVec_smul]
    rfl
  · have hz : toCoord S (0 : Phys) = 0 := by
      ext l
      simp [toCoord, Matrix.mulVec, dotProduct]
    simp [sectorAxis, physicalDirection, Pi.single_eq_of_ne h, hz]

private theorem coreDeriv_periodic (u : SectorConfig N → ℂ) (s : SectorSpin N)
    (x : ReducedConfig N) (m : Fin N → Fin 3 → ℤ) :
    fderiv ℝ (fun y => u (flowPack s y)) (x + configShifts m) =
      fderiv ℝ (fun y => u (flowPack s y)) x := by
  rw [← fderiv_comp_add_right (configShifts m)]
  congr 1
  funext z
  congr 1
  funext i
  exact Prod.ext (congrFun (spatialQuotient_shift z m) i) rfl

/-- The continuous classical physical partial derivative of any smooth representative. -/
def flowCoreGradient (S : Lattice) (u : C(SectorConfig N, ℂ)) (hu : FlowSmoothRepresentative u)
    (i : Fin N) (j : Fin 3) : C(SectorConfig N, ℂ) where
  toFun q := descendSpatial
    (fun x => fderiv ℝ (fun y => u (flowPack (spinString q) y)) x (physicalDirection S i j))
    (spatialString q)
  continuous_toFun := continuous_spinwise fun s =>
    descendSpatial_continuous (fun x m => by rw [coreDeriv_periodic])
      (((hu s).continuous_fderiv (by simp)).clm_apply continuous_const)

theorem flowCoreGradient_apply (S : Lattice) (u : C(SectorConfig N, ℂ)) (hu : FlowSmoothRepresentative u)
    (i : Fin N) (j : Fin 3) (s : SectorSpin N) (x : ReducedConfig N) :
    flowCoreGradient S u hu i j (flowPack s x) =
      fderiv ℝ (fun y => u (flowPack s y)) x (physicalDirection S i j) :=
  descendSpatial_eval
    (f := fun y => fderiv ℝ (fun z => u (flowPack s z)) y (physicalDirection S i j))
    (fun y m => by rw [coreDeriv_periodic]) x

theorem flowCoreGradient_correct (S : Lattice) (u : C(SectorConfig N, ℂ)) (hu : FlowSmoothRepresentative u) :
    HasSectorPhysicalGradient S u (flowCoreGradient S u hu) := by
  intro i j q t
  obtain ⟨s,x,rfl⟩ := flowPack_surj q
  simp_rw [flowPack_axis, flowCoreGradient_apply]
  have hline : HasDerivAt (fun r : ℝ => x + r • physicalDirection S i j)
      (physicalDirection S i j) t := by
    simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const (physicalDirection S i j)).const_add x
  exact ((hu s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline

/-- A translation is a unit-Jacobian flow. -/
theorem flowWeight_translation_probe (p : Reduced) (t : ℝ) (q : SectorConfig N) :
    flowWeight (PeriodicFlow.translation p) t q = 1 := by
  have hj (r : ℝ) (v : Reduced) : (PeriodicFlow.translation p).jac r v = 1 := by
    change LinearMap.det (fderiv ℝ (fun x : Reduced => x + r • p) v).toLinearMap = 1
    rw [fderiv_add_const]
    simp [LinearMap.det_id]
  have hq (i : Fin N) : (PeriodicFlow.translation p).cellJac (-t) (q i).1 = 1 := by
    obtain ⟨x, hx⟩ := quotient_toCell.surjective (q i).1
    rw [← hx, PeriodicFlow.cellJac_apply, hj]
  simp [flowWeight, configJac, hq]

end ThermalCrystals
