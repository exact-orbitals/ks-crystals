module

public import ThermalCrystals.Ground.TwoTagChartGradient
public import ThermalCrystals.Ground.LiftWeakMatrixTests

/-! Smooth compact joint tests have the Cartesian weak gradients required by the kinetic equation on
both slices. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground.ColumnRegularity

open LiftRegularity

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local instance jointSmoothReal : InnerProductSpace ℝ K :=
  InnerProductSpace.rclikeToReal ℂ K

local notation "vol3" => (volume : Measure Phys)
local notation "volP" => (volume : Measure (Phys × Phys))

/-- The x row is differentiated in the first tag, keeping y fixed. -/
def jointSmoothDX (w : Phys × Phys → K) (j : Fin 3) (z : Phys × Phys) : K :=
  fderiv ℝ w z (EuclideanSpace.single j 1, 0)

/-- The y row is differentiated in the second tag, keeping x fixed. -/
def jointSmoothDY (w : Phys × Phys → K) (j : Fin 3) (z : Phys × Phys) : K :=
  fderiv ℝ w z (0, EuclideanSpace.single j 1)

omit [CompleteSpace K] in
private theorem compactSmoothWeak3 {v : Phys → K} (sv : ContDiff ℝ ∞ v) (cv : HasCompactSupport v) :
    MemLp v 2 vol3 ∧
      (∀ j : Fin 3, MemLp (fun x => fderiv ℝ v x (EuclideanSpace.single j 1)) 2 vol3) ∧
      HasHilbertWeakGradient v (fun j x => fderiv ℝ v x (EuclideanSpace.single j 1)) := by
  have cg (j : Fin 3) : Continuous (fun x => fderiv ℝ v x (EuclideanSpace.single j 1)) :=
    (sv.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨sv.continuous.memLp_of_hasCompactSupport cv,
    fun j => (cg j).memLp_of_hasCompactSupport (cv.fderiv_apply ℝ (EuclideanSpace.single j 1)), ?_⟩
  exact weak_of_coordinate_lines sv.continuous cg
    (fun j x => ((sv.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (EuclideanSpace.single j 1)))

set_option maxHeartbeats 2000000 in
omit [CompleteSpace K] in
/-- Smooth joint tests have the L² and sectional weak-gradient properties
needed by the Green identities, without requiring a factorization. -/
theorem jointSmooth_test {w : Phys × Phys → K} (sw : ContDiff ℝ ∞ w) (cw : HasCompactSupport w) :
    MemLp w 2 volP ∧ (∀ j : Fin 3, MemLp (jointSmoothDX w j) 2 volP) ∧
    (∀ j : Fin 3, MemLp (jointSmoothDY w j) 2 volP) ∧
    (∀ y : Phys, HasCompactSupport (fun x => w (x, y)) ∧
      MemLp (fun x => w (x, y)) 2 vol3 ∧
      (∀ j : Fin 3, MemLp (fun x => jointSmoothDX w j (x, y)) 2 vol3) ∧
      HasHilbertWeakGradient (fun x => w (x, y)) (fun j x => jointSmoothDX w j (x, y))) ∧
    (∀ x : Phys, HasCompactSupport (fun y => w (x, y)) ∧
      MemLp (fun y => w (x, y)) 2 vol3 ∧
      (∀ j : Fin 3, MemLp (fun y => jointSmoothDY w j (x, y)) 2 vol3) ∧
      HasHilbertWeakGradient (fun y => w (x, y)) (fun j y => jointSmoothDY w j (x, y))) := by
  have mdir (v : Phys × Phys) : MemLp (fun z => fderiv ℝ w z v) 2 volP :=
    ((sw.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (cw.fderiv_apply ℝ v)
  refine ⟨sw.continuous.memLp_of_hasCompactSupport cw, fun j => mdir (EuclideanSpace.single j 1, 0),
    fun j => mdir (0, EuclideanSpace.single j 1), ?_, ?_⟩
  · intro y
    let v : Phys → K := fun x => w (x, y)
    have sv : ContDiff ℝ ∞ v := sw.comp (contDiff_id.prodMk contDiff_const)
    have cv : HasCompactSupport v := by
      apply (cw.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (cw.image continuous_fst).isClosed
      exact fun x hx => ⟨(x, y), subset_tsupport _ hx, rfl⟩
    have d (j : Fin 3) (x : Phys) :
        fderiv ℝ v x (EuclideanSpace.single j 1) = jointSmoothDX w j (x, y) := by
      have h := (sw.differentiable (by simp) (x, y)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
      exact congrArg (fun L : Phys →L[ℝ] K => L (EuclideanSpace.single j 1)) h.fderiv
    exact ⟨cv, by simpa only [d] using compactSmoothWeak3 sv cv⟩
  · intro x
    let v : Phys → K := fun y => w (x, y)
    have sv : ContDiff ℝ ∞ v := sw.comp (contDiff_const.prodMk contDiff_id)
    have cv : HasCompactSupport v := by
      apply (cw.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (cw.image continuous_snd).isClosed
      exact fun y hy => ⟨(x, y), subset_tsupport _ hy, rfl⟩
    have d (j : Fin 3) (y : Phys) :
        fderiv ℝ v y (EuclideanSpace.single j 1) = jointSmoothDY w j (x, y) := by
      have h := (sw.differentiable (by simp) (x, y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
      exact congrArg (fun L : Phys →L[ℝ] K => L (EuclideanSpace.single j 1)) h.fderiv
    exact ⟨cv, by simpa only [d] using compactSmoothWeak3 sv cv⟩

end ThermalCrystals.Ground.ColumnRegularity
