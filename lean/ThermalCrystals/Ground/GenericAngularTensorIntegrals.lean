import ThermalCrystals.Ground.GenericAngularJointKinetic
import ThermalCrystals.Ground.GenericAngularTestGradient

/-! # Physical two-tag tensor tests and their separate Cartesian derivatives -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.ColumnEngine
open private tensor_gradient from ThermalCrystals.Ground.GenericAngularTestGradient
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure P)

omit [CompleteSpace K] in
theorem jointTensor_memLp {φ : Phys → ℂ} {v : Phys → K} (mφ : MemLp φ 2 μ) (mv : MemLp v 2 μ) :
    MemLp (fun z : P => φ z.1 • v z.2) 2 ν := by
  have sm := (mφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).smul
    (mv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  apply (memLp_two_iff_integrable_sq_norm sm).mpr
  have m₁ := (memLp_two_iff_integrable_sq_norm mφ.aestronglyMeasurable).mp mφ
  have m₂ := (memLp_two_iff_integrable_sq_norm mv.aestronglyMeasurable).mp mv
  change Integrable (fun z : P => ‖φ z.1 • v z.2‖^2) ((volume : Measure Phys).prod volume)
  simpa only [norm_smul,mul_pow] using m₁.mul_prod m₂

omit [CompleteSpace K] in
theorem jointPair_integrable {v u : P → K} (mv : MemLp v 2 ν) (mu : MemLp u 2 ν) :
    Integrable (fun z => ⟪v z,u z⟫_ℂ) ν := by
  apply (L2.integrable_inner (𝕜:=ℂ) (mv.toLp v) (mu.toLp u)).congr
  filter_upwards [mv.coeFn_toLp,mu.coeFn_toLp] with z ev eu
  rw [ev,eu]

/-- An ordinary scalar test in x times a compactly supported transverse H¹
column is a true weak test in both coordinates. All six joint derivatives
are in L², including at either chart centre. -/
theorem jointTensor_test {φ : Phys → ℂ} (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    {v : Phys → K} {dv : Fin 3 → Phys → K} (mv : MemLp v 2 μ) (mdv : ∀ j, MemLp (dv j) 2 μ)
    (wv : HasHilbertWeakGradient v dv) :
    let f := fun z : P => φ z.1 • v z.2
    let dx := fun (i : Fin 3) (z : P) => fderiv ℝ φ z.1 (EuclideanSpace.single i 1) • v z.2
    let dy := fun (i : Fin 3) (z : P) => φ z.1 • dv i z.2
    MemLp f 2 ν ∧ (∀ i, MemLp (dx i) 2 ν) ∧ (∀ i, MemLp (dy i) 2 ν) ∧
    (∀ y, MemLp (fun x => f (x,y)) 2 μ ∧ (∀ i, MemLp (fun x => dx i (x,y)) 2 μ) ∧
      HasHilbertWeakGradient (fun x => f (x,y)) (fun i x => dx i (x,y))) ∧
    ∀ x, MemLp (fun y => f (x,y)) 2 μ ∧ (∀ i, MemLp (fun y => dy i (x,y)) 2 μ) ∧
      HasHilbertWeakGradient (fun y => f (x,y)) (fun i y => dy i (x,y)) := by
  intro f dx dy
  have mφ : MemLp φ 2 μ := sφ.continuous.memLp_of_hasCompactSupport cφ
  have mφ' (i : Fin 3) : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 μ :=
    ((sφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (cφ.fderiv_apply ℝ (EuclideanSpace.single i 1))
  refine ⟨jointTensor_memLp mφ mv,fun i => jointTensor_memLp (mφ' i) mv,fun i => jointTensor_memLp mφ (mdv i),?_,?_⟩
  · intro y
    let A := (ContinuousLinearMap.id ℂ ℂ).smulRight (v y)
    exact ⟨A.comp_memLp' mφ,fun i => A.comp_memLp' (mφ' i),tensor_gradient sφ (v y)⟩
  · intro x
    change MemLp (fun y => φ x • v y) 2 μ ∧
      (∀ i, MemLp (fun y => φ x • dv i y) 2 μ) ∧ _
    exact ⟨mv.const_smul (φ x),fun i => (mdv i).const_smul (φ x),chartWeak_map (φ x • ContinuousLinearMap.id ℂ K) mv mdv wv⟩

end ThermalCrystals.Ground.ColumnEngine
