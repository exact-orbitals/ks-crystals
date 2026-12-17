import ThermalCrystals.Ground.G1RungTwoFirstMixedShellStatements
import ThermalCrystals.Ground.G1MixedShellSuccessor
import ThermalCrystals.Ground.TheoremJBSourcePair

/-! # Two paid slots, one actual first mixed successor -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine

open private g1_T2_slice_memLp_local g1_l2_add_mass
  from ThermalCrystals.Ground.G1MixedShellSuccessor
open private g1_conormal_sub_local from ThermalCrystals.Ground.G1PhysicalT2Band

private theorem g1_paid_add_shell {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {O Y : Set Phys} (hO : MeasurableSet O) (V : ConormalGenerator)
    {f g f' g' : Phys × Phys → H}
    (hf : MemLp f 2 (volume.restrict (O ×ˢ Y))) (hg : MemLp g 2 (volume.restrict (O ×ˢ Y)))
    (hf' : MemLp f' 2 (volume.restrict (O ×ˢ Y))) (hg' : MemLp g' 2 (volume.restrict (O ×ˢ Y)))
    (hw : ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      V.WeakDerivativeOn O (fun x => f (x,y)) (fun x => f' (x,y)))
    (hw' : ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      V.WeakDerivativeOn O (fun x => g (x,y)) (fun x => g' (x,y))) :
    ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      V.WeakDerivativeOn O (fun x => f (x,y) + g (x,y)) (fun x => f' (x,y) + g' (x,y)) := by
  filter_upwards [hw, hw', g1_T2_slice_memLp_local O Y f hf, g1_T2_slice_memLp_local O Y g hg,
    g1_T2_slice_memLp_local O Y f' hf', g1_T2_slice_memLp_local O Y g' hg']
      with y wy wy' hyf hyg hyf' hyg'
  have hneg : V.WeakDerivativeOn O (fun x => -g (x,y)) (fun x => -g' (x,y)) := by
    intro φ hφ hc hs
    simp only [smul_neg, integral_neg, neg_neg]
    rw [wy' φ hφ hc hs, neg_neg]
  have h := g1_conormal_sub_local hO Subset.rfl wy hneg hyf hyg.neg hyf' hyg'.neg
  simpa only [sub_neg_eq_add] using h

private theorem g1_paid_add_mass {H : Type*} [NormedAddCommGroup H] {μ : Measure (Phys × Phys)}
    {f g : Phys × Phys → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {t L : ℝ} (ht : 0 < t)
    (h₁ : t ^ (-(3 : ℝ)) * (∫ z, ‖f z‖ ^ 2 ∂μ) ≤ L ^ 2)
    (h₂ : t ^ (-(3 : ℝ)) * (∫ z, ‖g z‖ ^ 2 ∂μ) ≤ L ^ 2) :
    MemLp (fun z => f z + g z) 2 μ ∧
      t ^ (-(3 : ℝ)) * (∫ z, ‖f z + g z‖ ^ 2 ∂μ) ≤ (2 * L) ^ 2 := by
  refine ⟨hf.add hg, ?_⟩
  calc
    _ ≤ t ^ (-(3 : ℝ)) * (2 * ((∫ z, ‖f z‖ ^ 2 ∂μ) + ∫ z, ‖g z‖ ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left (g1_l2_add_mass hf hg) (Real.rpow_nonneg ht.le _)
    _ = 2 * ((t ^ (-(3 : ℝ)) * ∫ z, ‖f z‖ ^ 2 ∂μ) +
      t ^ (-(3 : ℝ)) * ∫ z, ‖g z‖ ^ 2 ∂μ) := by ring
    _ ≤ 2 * (L ^ 2 + L ^ 2) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
    _ = _ := by ring

namespace GroundCell
open Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

end GroundCell
end ThermalCrystals.Ground
