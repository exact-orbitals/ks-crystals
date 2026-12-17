import ThermalCrystals.Ground.LiftJointRepresentative
import ThermalCrystals.Ground.LiftWeakMatrixTests
import ThermalCrystals.Ground.MixedJetSlice

/-! # Passing between a joint function and its L² columns

The forward map takes X derivatives into the column space. The converse
tests a column derivative against any smooth joint test, one coordinate
at a time. Neither direction uses an equation or a physical cell.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace ENNReal
universe v
namespace ThermalCrystals.Ground.LiftRegularity

section
variable {n m : ℕ} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Outer coordinate first. -/
def topZeroSlices (f : Space n × Space m → H) : Column n (Column m H) :=
  jetColumn (mixedSlice f)

theorem topZeroSlices_ae {f : Space n × Space m → H} (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂(volume : Measure (Space n)), ⇑(topZeroSlices f x) =ᵐ[volume] fun y => f (x,y) := by
  filter_upwards [jetColumn_ae (memLp_mixedSlice hf), ae_memLp_mixedSlice hf] with x eq hx
  change topZeroSlices f x = mixedSlice f x at eq
  rw [eq]
  exact coeFn_mixedSlice hx

/-- Uncurrying preserves the norm used to bound each derivative. -/
theorem SliceRecovery.realizeWithNorm (c : Column n (Column m H)) :
    ∃ f : Space n × Space m → H, MemLp f 2 volume ∧ topZeroSlices f = c ∧
      (eLpNorm f 2 volume).toReal = ‖c‖ := by
  let μ : Measure (Space n) := volume
  let ν : Measure (Space m) := volume
  obtain ⟨f, sm, mf, rep⟩ := JointRepresentative.uncurry_exists (μ := μ) (ν := ν) c
  have mem : MemLp f 2 volume := mf
  refine ⟨f, mem, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [topZeroSlices_ae mem, rep] with x hx eq
    exact Lp.ext (hx.trans eq.symm)
  · have val : eLpNorm f 2 (μ.prod ν) = ‖c‖ₑ := JointRepresentative.Wit.eLpNorm_eq ⟨sm, rep⟩
    change (eLpNorm f 2 (μ.prod ν)).toReal = _
    rw [val, toReal_eNorm]

end

variable {m n : ℕ} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Take the first weak derivative in the outer variable. -/
theorem SliceTransport.gradient {f : Space m × Space n → H} {g : Fin m → Space m × Space n → H}
    (mf : MemLp f 2 volume) (mg : ∀ i, MemLp (g i) 2 volume) (weak : HasMixedWeakGradientX f g) :
    HasHilbertWeakGradientN (topZeroSlices f) (fun i => topZeroSlices (g i)) :=
  weakGradient_congr_ae (weak.hasHilbertWeakGradientN_mixedSlice mf mg)
    (jetColumn_ae (memLp_mixedSlice mf)).symm
    (fun i => (jetColumn_ae (memLp_mixedSlice (mg i))).symm)

local notation "Z" => Space n × Phys

private theorem adjoint_joint_pair {f : Z → H} (mf : MemLp f 2 volume)
    {φ : Z → ℝ} (c : Continuous φ) (k : HasCompactSupport φ) (θ : H) :
    inner ℝ (topZeroSlices f) (topZeroSlices (fun z => φ z • θ)) =
      inner ℝ (∫ z, φ z • f z) θ := by
  have mt : MemLp (fun z => φ z • θ) 2 volume :=
    (c.smul continuous_const).memLp_of_hasCompactSupport k.smul_right
  have hi := (mf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport c k
  conv_lhs => rw [L2.inner_def]
  have integrated : (∫ z : Z, inner ℝ (φ z • f z) θ) =
      inner ℝ (∫ z : Z, φ z • f z) θ := (innerSLFlip ℝ θ).integral_comp_comm hi
  rw [← integrated]
  have m : Integrable (fun z : Z => inner ℝ (φ z • f z) θ)
      ((volume : Measure (Space n)).prod (volume : Measure Phys)) :=
    (innerSLFlip ℝ θ).integrable_comp hi
  rw [Measure.volume_eq_prod (Space n) Phys,integral_prod _ m]
  apply integral_congr_ae
  filter_upwards [topZeroSlices_ae mf,topZeroSlices_ae mt] with x a b
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a,b] with y u v
  rw [u,v,real_inner_smul_right,real_inner_smul_left]

/-- Read one X coordinate on a joint test. -/
theorem SliceTransport.joint_coordinate {f : Z → H} {g : Fin n → Z → H}
    (mf : MemLp f 2 volume) (mg : ∀ i, MemLp (g i) 2 volume)
    (hw : HasHilbertWeakGradientN (topZeroSlices f) (fun i => topZeroSlices (g i)))
    {φ : Z → ℝ} (s : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) (i : Fin n) :
    (∫ z, fderiv ℝ φ z (EuclideanSpace.single i (1:ℝ),0) • f z) =
      -∫ z, φ z • g i z := by
  apply ext_inner_right ℝ
  intro θ
  let e := fun j : Fin n => EuclideanSpace.single j (1:ℝ)
  let a := fun z => φ z • θ
  let b := fun (j : Fin n) (z : Z) => fderiv ℝ φ z (e j,0) • θ
  have cont (j) : Continuous (fun z => fderiv ℝ φ z (e j,0)) :=
    (s.continuous_fderiv (by simp)).clm_apply continuous_const
  have ma : MemLp a 2 volume := (s.continuous.smul continuous_const).memLp_of_hasCompactSupport c.smul_right
  have mb (j) : MemLp (b j) 2 volume :=
    ((cont j).smul continuous_const).memLp_of_hasCompactSupport (c.fderiv_apply ℝ (e j,0)).smul_right
  have wt : HasMixedWeakGradientX a b := by
    refine @mixedWeakGradientX_of_slices_holds.{v} n 3 H _ _ a b
      (ma.locallyIntegrable (by norm_num)) (fun j => (mb j).locallyIntegrable (by norm_num)) ?_
    refine ae_of_all _ fun y => ?_
    refine weak_of_coordinate_lines ((s.continuous.comp (continuous_id.prodMk continuous_const)).smul
      continuous_const) (fun j => ((cont j).comp (continuous_id.prodMk continuous_const)).smul
      continuous_const) ?_
    intro j x
    have d := (s.differentiable (by simp) (x,y)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    exact (d.hasLineDerivAt (e j)).smul_const θ
  have eq := weak_rows_pair (topZeroSlices f) (topZeroSlices a)
    (fun j => topZeroSlices (g j)) (fun j => topZeroSlices (b j)) hw (SliceTransport.gradient ma mb wt) i
  have lhs : inner ℝ (topZeroSlices (g i)) (topZeroSlices a) = inner ℝ (∫ z, φ z • g i z) θ :=
    adjoint_joint_pair (mg i) s.continuous c θ
  have rhs : inner ℝ (topZeroSlices f) (topZeroSlices (b i)) =
      inner ℝ (∫ z, fderiv ℝ φ z (e i,0) • f z) θ :=
    adjoint_joint_pair mf (cont i) (c.fderiv_apply ℝ (e i,0)) θ
  rw [lhs,rhs] at eq
  rw [inner_neg_left,eq,neg_neg]

end ThermalCrystals.Ground.LiftRegularity
