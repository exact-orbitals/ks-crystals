import ThermalCrystals.FermionSector
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Single-tag donor projection in physical configuration space

Inserting one normalized space-spin wavefunction into a specified tag is an
isometry from the remaining physical configuration space. Its adjoint removes
that mode and its range projection is the one-tag orbital-occupation operator.
These operators are on labelled configurations before imposing antisymmetry.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.PhysicalSpectator

section Product

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [SFinite μ] [SFinite ν] in
private theorem separated_mem (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    MemLp (fun z : X × Y => u z.1 * v z.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((Lp.aestronglyMeasurable u).comp_fst.mul (Lp.aestronglyMeasurable v).comp_snd)).2
  have hi := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)).mul_prod
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v))
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using hi

private def separatedKet (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (separated_mem u v).toLp _

omit [SFinite μ] [SFinite ν] in
private theorem separatedKet_ae (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    ⇑(separatedKet u v) =ᵐ[μ.prod ν] fun z => u z.1 * v z.2 :=
  (separated_mem u v).coeFn_toLp

private theorem separated_inner (u t : Lp ℂ 2 μ) (v w : Lp ℂ 2 ν) :
    inner ℂ (separatedKet u v) (separatedKet t w) = inner ℂ u t * inner ℂ v w := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [separatedKet_ae u v, separatedKet_ae t w] with z hv hw
  rw [hv, hw]
  simp only [RCLike.inner_apply, map_mul]
  ring

private theorem separated_norm (u : Lp ℂ 2 μ) (hu : ‖u‖ = 1) (v : Lp ℂ 2 ν) :
    ‖separatedKet u v‖ = ‖v‖ := by
  have one : inner ℂ u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (separatedKet u v), separated_inner, one, one_mul]
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) v).symm

/-- Tensor with a normalized tag wavefunction, in the unsymmetrized product. -/
def productInsertion (u : Lp ℂ 2 μ) (hu : ‖u‖ = 1) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toFun := separatedKet u
  map_add' v w := by
    apply Lp.ext
    filter_upwards [separatedKet_ae u (v+w), separatedKet_ae u v, separatedKet_ae u w,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_add v w),
      Lp.coeFn_add (separatedKet u v) (separatedKet u w)] with z h₁ h₂ h₃ h₄ h₅
    change (v+w) z.2 = v z.2 + w z.2 at h₄
    change (separatedKet u v + separatedKet u w) z = separatedKet u v z + separatedKet u w z at h₅
    rw [h₁,h₅,h₂,h₃,h₄,mul_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [separatedKet_ae u (c • v), separatedKet_ae u v,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_smul c v),
      Lp.coeFn_smul c (separatedKet u v)] with z h₁ h₂ h₃ h₄
    change (c • v) z.2 = c * v z.2 at h₃
    change (c • separatedKet u v) z = c * separatedKet u v z at h₄
    change separatedKet u (c • v) z = (c • separatedKet u v) z
    rw [h₁,h₄,h₂,h₃]
    ring
  norm_map' := separated_norm u hu

end Product

/-- Insert the mode into one chosen tag using the actual physical product measures. -/
def tagInsertion (S : Lattice) {n : ℕ} (i : Fin (n+1))
    (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) :
    SpaceSpinL2 S n →ₗᵢ[ℂ] SpaceSpinL2 S (n+1) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) i)).comp
      (productInsertion u hu)


/-- The physical tagged insertion has the separated representative. -/
theorem tagInsertion_ae (S : Lattice) {n : ℕ} (i : Fin (n+1))
    (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) (v : SpaceSpinL2 S n) :
    ⇑(tagInsertion S i u hu v) =ᵐ[fermionConfigMeasure S (n+1)]
      fun q => u (q i) * v (q ∘ i.succAbove) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cell × Fin 2) i
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) i
  change ⇑(Lp.compMeasurePreserving e he (separatedKet u v)) =ᵐ[_] _
  have h := he.quasiMeasurePreserving.ae_eq_comp (separatedKet_ae u v)
  filter_upwards [Lp.coeFn_compMeasurePreserving (separatedKet u v) he, h] with q hq hf
  calc
    _ = separatedKet u v (e q) := hq
    _ = u (e q).1 * v (e q).2 := hf
    _ = _ := rfl

/-- The tagged rank-one projection leaves all other coordinates available. -/
def tagModeProjection (S : Lattice) {n : ℕ} (i : Fin (n+1))
    (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) :
    SpaceSpinL2 S (n+1) →L[ℂ] SpaceSpinL2 S (n+1) :=
  let V := (tagInsertion S i u hu).toContinuousLinearMap
  V.comp V.adjoint


end ThermalCrystals.PhysicalSpectator
