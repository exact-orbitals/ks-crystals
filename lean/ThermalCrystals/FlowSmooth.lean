module

public import ThermalCrystals.FlowTransportBasic
public import ThermalCrystals.CellCoordinates

/-! Smooth periodic functions of `N` electrons with spin, and their Cartesian partial derivatives.
-/

open MeasureTheory Set Function Filter Topology ContinuousLinearMap
open scoped ContDiff ENNReal BigOperators

@[expose] public noncomputable section

namespace ThermalCrystals

open ThermalCrystals.Flow

variable {N : ℕ}

/-- The reduced coordinates of `N` electrons, before passing to the torus. -/
abbrev ReducedConfig (N : ℕ) := Fin N → CoordVector

/-- The configuration with reduced positions `x` and spins `s`. -/
def flowPack (s : SectorSpin N) (x : ReducedConfig N) : SectorConfig N :=
  fun i => (toCell (x i), s i)

/-- Every spin component of `u` is a smooth function of the reduced coordinates. -/
def FlowSmoothRepresentative (u : SectorConfig N → ℂ) : Prop :=
  ∀ s : SectorSpin N, ContDiff ℝ ∞ (fun x : ReducedConfig N => u (flowPack s x))

theorem flowPack_surj (q : SectorConfig N) :
    ∃ (s : SectorSpin N) (x : ReducedConfig N), flowPack s x = q := by
  choose x hx using fun i => isOpenQuotientMap_toCell.surjective (q i).1
  refine ⟨fun i => (q i).2, x, ?_⟩
  funext i
  exact Prod.ext (hx i) rfl

/-- The projection of all positions to the cell. -/
def spatialQuotient (x : ReducedConfig N) : Fin N → Cell := fun i => toCell (x i)

private theorem spatialQuotient_open : IsOpenQuotientMap (spatialQuotient (N := N)) :=
  IsOpenQuotientMap.piMap (fun _ => isOpenQuotientMap_toCell)

/-- The shift of every electron by an integer vector. -/
def configShifts (m : Fin N → Fin 3 → ℤ) : ReducedConfig N :=
  fun i => intVector (m i)

private theorem spatialQuotient_shift (x : ReducedConfig N) (m : Fin N → Fin 3 → ℤ) :
    spatialQuotient (x + configShifts m) = spatialQuotient x := by
  funext i
  exact toCell_add_int (x i) (m i)

private theorem spatialQuotient_eq_shift {x y : ReducedConfig N}
    (h : spatialQuotient x = spatialQuotient y) : ∃ m, x = y + configShifts m := by
  choose m hm using fun i => exists_intShift_of_toCell_eq (congrFun h i)
  exact ⟨m, funext hm⟩

/-- The spins of a configuration. -/
def spinString (q : SectorConfig N) : SectorSpin N := fun i => (q i).2
/-- The positions of a configuration. -/
def spatialString (q : SectorConfig N) : Fin N → Cell := fun i => (q i).1
private theorem spinString_continuous : Continuous (spinString (N := N)) :=
  continuous_pi fun i => (continuous_apply i).snd
private theorem spatialString_continuous : Continuous (spatialString (N := N)) :=
  continuous_pi fun i => (continuous_apply i).fst

/-- The value of `f` at a choice of representatives of the positions. -/
def descendSpatial {Y : Type*} (f : ReducedConfig N → Y) (r : Fin N → Cell) : Y :=
  f (show ∃ x, spatialQuotient x = r by exact spatialQuotient_open.surjective r).choose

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

/-- The motion of electron `i` along the Cartesian axis `j`, in reduced coordinates. -/
def cartesianDirection (S : Lattice) (i : Fin N) (j : Fin 3) : ReducedConfig N :=
  Pi.single i (toCoord S (EuclideanSpace.single j 1))

theorem flowPack_axis (S : Lattice) (s : SectorSpin N) (x : ReducedConfig N)
    (i : Fin N) (j : Fin 3) (t : ℝ) :
    sectorDisplace S (sectorAxis i j t) (flowPack s x) =
      flowPack s (x + t • cartesianDirection S i j) := by
  funext k
  refine Prod.ext (funext fun a => ?_) rfl
  change ((toCoord S (sectorAxis i j t k) a : ℝ) : UnitAddCircle) + (x k a : UnitAddCircle) =
    ((x k a + t * cartesianDirection S i j k a : ℝ) : UnitAddCircle)
  rw [AddCircle.coe_add, add_comm]
  congr 1
  classical
  by_cases h : k = i
  · subst k
    simp only [sectorAxis, cartesianDirection, Pi.single_eq_same, toCoord]
    change (S.A⁻¹.mulVec (t • fun l => (EuclideanSpace.single j (1 : ℝ)) l) a : UnitAddCircle) =
      (t * S.A⁻¹.mulVec (fun l => (EuclideanSpace.single j (1 : ℝ)) l) a : ℝ)
    rw [Matrix.mulVec_smul]
    rfl
  · have hz : toCoord S (0 : Phys) = 0 := by
      ext l
      simp [toCoord, Matrix.mulVec, dotProduct]
    simp [sectorAxis, cartesianDirection, Pi.single_eq_of_ne h, hz]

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

/-- The partial derivative of a smooth `u` in the Cartesian coordinate `j` of electron `i`. -/
def flowCoreGradient (S : Lattice) (u : C(SectorConfig N, ℂ)) (hu : FlowSmoothRepresentative u)
    (i : Fin N) (j : Fin 3) : C(SectorConfig N, ℂ) where
  toFun q := descendSpatial
    (fun x => fderiv ℝ (fun y => u (flowPack (spinString q) y)) x (cartesianDirection S i j))
    (spatialString q)
  continuous_toFun := by
    exact continuous_spinwise fun s => descendSpatial_continuous (fun x m => by rw [coreDeriv_periodic])
      (((hu s).continuous_fderiv (by simp)).clm_apply continuous_const)

theorem flowCoreGradient_apply (S : Lattice) (u : C(SectorConfig N, ℂ)) (hu : FlowSmoothRepresentative u)
    (i : Fin N) (j : Fin 3) (s : SectorSpin N) (x : ReducedConfig N) :
    flowCoreGradient S u hu i j (flowPack s x) =
      fderiv ℝ (fun y => u (flowPack s y)) x (cartesianDirection S i j) :=
  descendSpatial_eval
    (f := fun y => fderiv ℝ (fun z => u (flowPack s z)) y (cartesianDirection S i j))
    (fun y m => by rw [coreDeriv_periodic]) x

/-- The classical partial derivatives are the weak gradient of `u`. -/
theorem flowCoreGradient_correct (S : Lattice) (u : C(SectorConfig N, ℂ)) (hu : FlowSmoothRepresentative u) :
    HasSectorGradient S u (flowCoreGradient S u hu) := by
  intro i j q t
  obtain ⟨s,x,rfl⟩ := flowPack_surj q
  simp_rw [flowPack_axis, flowCoreGradient_apply]
  have hline : HasDerivAt (fun r : ℝ => x + r • cartesianDirection S i j)
      (cartesianDirection S i j) t := by
    simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const (cartesianDirection S i j)).const_add x
  exact ((hu s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline

end ThermalCrystals
