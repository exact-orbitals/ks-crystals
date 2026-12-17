import ThermalCrystals.Ground.TheoremJBSourcePair
import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.TheoremJSecondTraceMask

/-! The physical normalized source multiplier is affine in a scalar receiver profile. -/

noncomputable section
open Set
namespace ThermalCrystals.Ground
open GateKinetic PhysicalBoundary Transport SpectatorSymbol

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

end GroundCell
end ThermalCrystals.Ground


/-! # One receiver weak row for a scalar selected pair and fixed operators -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground
open DyadicAssembly

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

local notation "sgrad" => fun (v : Phys) (g : Fin 3 → Phys → H) (y : Phys) => ∑ j, v j • g j y

private theorem g1_test_mul_contDiff {U : Set Phys} (hU : IsOpen U)
    {φ χ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiffOn ℝ ∞ χ U)
    (hs : tsupport φ ⊆ U) : ContDiff ℝ ∞ (fun y => φ y * χ y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ U
  · exact hφ.contDiffAt.mul (hχ.contDiffAt (hU.mem_nhds hy))
  · have hz : (fun y => φ y * χ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun H => hy (hs H))] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hz

private theorem g1_receiver_fixed_weak {U : Set Phys} (hU : IsOpen U)
    {u : Phys → H} {g : Fin 3 → Phys → H}
    (hu : MemLp u 2 (volume.restrict U)) (hg : ∀ i, MemLp (g i) 2 (volume.restrict U))
    (hw : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∀ v : Phys,
      (∫ y, fderiv ℝ φ y v • u y) = -∫ y, φ y • sgrad v g y)
    (A : H →L[ℝ] H) (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (v : Phys) :
    (∫ y, fderiv ℝ φ y v • A (u y)) = -∫ y, φ y • A (sgrad v g y) := by
  have hf := DyadicAssembly.integrable_test_smul hU.measurableSet hu
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have hsum : MemLp (sgrad v g) 2 (volume.restrict U) :=
    memLp_finsetSum Finset.univ fun i _ => (hg i).const_smul (v i)
  have hg' := DyadicAssembly.integrable_test_smul hU.measurableSet hsum hφ.continuous hc hs
  have H := congrArg A (hw φ hφ hc hs v)
  rw [← A.integral_comp_comm hf, map_neg, ← A.integral_comp_comm hg'] at H
  simpa only [map_smul] using H

/-- The exact receiver product for a source of the form A + χ(y) B. The
directional derivative of the scalar is taken only on the chart. No local
regularity assumption on an operator-space-valued function is involved. -/
private theorem g1_receiver_affine_weak {U : Set Phys} (hU : IsOpen U)
    {u : Phys → H} {g : Fin 3 → Phys → H}
    (hu : MemLp u 2 (volume.restrict U)) (hg : ∀ i, MemLp (g i) 2 (volume.restrict U))
    (hw : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∀ v : Phys,
      (∫ y, fderiv ℝ φ y v • u y) = -∫ y, φ y • sgrad v g y)
    (A B : H →L[ℝ] H) (χ : Phys → ℝ) (hχ : ContDiffOn ℝ ∞ χ U)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (v : Phys) :
    (∫ y, fderiv ℝ φ y v • (A (u y) + χ y • B (u y))) =
      -∫ y, φ y • (A (sgrad v g y) + χ y • B (sgrad v g y) +
        fderiv ℝ χ y v • B (u y)) := by
  let ψ : Phys → ℝ := fun y => φ y * χ y
  let d (f : Phys → ℝ) (y : Phys) := fderiv ℝ f y v
  let L₁ : Phys → ℝ := fun y => d φ y * χ y
  let L₂ : Phys → ℝ := fun y => φ y * d χ y
  have hψ : ContDiff ℝ ∞ ψ := g1_test_mul_contDiff hU hφ hχ hs
  have hD (y : Phys) : d ψ y = L₁ y + L₂ y := by
    by_cases hy : y ∈ U
    · have hχ' := (hχ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      change fderiv ℝ (fun y => φ y * χ y) y v = _
      rw [fderiv_fun_mul (hφ.differentiable (by simp) y) hχ']
      simp only [add_apply, smul_apply, smul_eq_mul, L₁, L₂, d]
      ring
    · have hz : φ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun H => hy (hs H))] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hψz : ψ =ᶠ[𝓝 y] fun _ => 0 := hz.mono fun z hz => by simp [ψ, hz]
      simp only [L₁, L₂, d, hψz.fderiv_eq, hz.fderiv_eq, fderiv_const_apply, zero_apply,
        zero_mul, hz.eq_of_nhds, add_zero]
  have hds : tsupport (d φ) ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hdφ : ContDiff ℝ ∞ (d φ) :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hL₁ : Continuous L₁ := (g1_test_mul_contDiff hU hdφ hχ hds).continuous
  have hL₂ : Continuous L₂ := by
    have he : L₂ = fun y => d ψ y - L₁ y := funext fun y => by rw [hD]; ring
    rw [he]
    exact ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).sub hL₁
  have hsum : MemLp (sgrad v g) 2 (volume.restrict U) :=
    memLp_finsetSum Finset.univ fun i _ => (hg i).const_smul (v i)
  have i₁ : Integrable (fun y => L₁ y • B (u y)) := DyadicAssembly.integrable_test_smul hU.measurableSet (B.comp_memLp' hu) hL₁
    (hc.fderiv_apply ℝ v).mul_right (tsupport_mul_subset_left.trans hds)
  have i₂ : Integrable (fun y => L₂ y • B (u y)) := DyadicAssembly.integrable_test_smul hU.measurableSet (B.comp_memLp' hu) hL₂
    hc.mul_right (tsupport_mul_subset_left.trans hs)
  have i₃ : Integrable (fun y => d φ y • A (u y)) := DyadicAssembly.integrable_test_smul hU.measurableSet (A.comp_memLp' hu) hdφ.continuous
    (hc.fderiv_apply ℝ v) hds
  have j₁ : Integrable (fun y => φ y • A (sgrad v g y)) := DyadicAssembly.integrable_test_smul hU.measurableSet (A.comp_memLp' hsum) hφ.continuous hc hs
  have j₂ : Integrable (fun y => ψ y • B (sgrad v g y)) := DyadicAssembly.integrable_test_smul hU.measurableSet (B.comp_memLp' hsum) hψ.continuous
    hc.mul_right (tsupport_mul_subset_left.trans hs)
  have eq₁ := g1_receiver_fixed_weak hU hu hg hw A φ hφ hc hs v
  have eq₂ := g1_receiver_fixed_weak hU hu hg hw B ψ hψ hc.mul_right
    (tsupport_mul_subset_left.trans hs) v
  change (∫ y, d ψ y • B (u y)) = -∫ y, ψ y • B (sgrad v g y) at eq₂
  simp_rw [hD, add_smul] at eq₂
  rw [integral_add i₁ i₂] at eq₂
  have eL (y : Phys) : d φ y • (A (u y) + χ y • B (u y)) =
      d φ y • A (u y) + L₁ y • B (u y) := by simp only [smul_add, smul_smul, L₁]
  have eR (y : Phys) :
      φ y • (A (sgrad v g y) + χ y • B (sgrad v g y) + d χ y • B (u y)) =
      (φ y • A (sgrad v g y) + ψ y • B (sgrad v g y)) + L₂ y • B (u y) := by
    simp only [smul_add, smul_smul, ψ, L₂]
  change (∫ y, d φ y • (A (u y) + χ y • B (u y))) =
    -∫ y, φ y • (A (sgrad v g y) + χ y • B (sgrad v g y) + d χ y • B (u y))
  simp_rw [eL, eR]
  have j₁₂ : Integrable (fun y => φ y • A (sgrad v g y) + ψ y • B (sgrad v g y)) :=
    j₁.add j₂
  rw [integral_add i₃ i₁, integral_add j₁₂ i₂, integral_add j₁ j₂]
  change (∫ y, d φ y • A (u y)) = _ at eq₁
  rw [eq₁, ← add_eq_zero_iff_eq_neg]
  rw [← add_eq_zero_iff_eq_neg] at eq₂
  abel_nf at eq₂ ⊢
  exact eq₂

end ThermalCrystals.Ground


namespace ThermalCrystals.Ground.GroundCell
open MeasureTheory Set Metric
open GateKinetic PhysicalBoundary Transport SpectatorSymbol
open scoped ContDiff Topology

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

end ThermalCrystals.Ground.GroundCell
