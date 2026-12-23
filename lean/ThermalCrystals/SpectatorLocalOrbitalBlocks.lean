module

public import ThermalCrystals.GibbsPrimitiveTranslation
public import ThermalCrystals.SpectatorLocalOrbitalKinetic

/-!
# Invariance of the Gibbs state under primitive translations

The proof compares sums over whole eigenspaces of the Hamiltonian, so degenerate levels are
allowed. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} {β : ℝ}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

theorem translated_scalar_block (B : GibbsCell M β l hl) (t : Cell) (ht : l • t = 0) (e : ℝ)
    (x : SpaceSpinL2 S N) :
    ∑ j ∈ B.energyBlock e, ‖inner ℂ x (spatialTranslate S t (B.ψ j))‖^2 ≤
    ∑ j ∈ B.energyBlock e, ‖inner ℂ x (B.ψ j)‖^2 := by
  classical
  let J := B.energyBlock e
  let c j := inner ℂ (B.ψ j) x
  let z := ∑ j ∈ J, c j • B.ψ j
  let v j := spatialTranslate S t (B.ψ j)
  have orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact ((spatialTranslate S t).inner_map_map _ _).trans (orthonormal_iff_ite.mp B.ortho i j)
  have project i (hi : i∈J) : inner ℂ z (v i) = inner ℂ x (v i) := by
    have he := (B.mem_energyBlock e i).mp hi
    have block : v i = ∑ j ∈ J, inner ℂ (B.ψ j) (v i) • B.ψ j := by
      simpa only [J,v,he] using B.translated_block t ht i
    conv_lhs => rw [block,inner_sum]
    conv_rhs => rw [block,inner_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [inner_smul_right]
    congr 1
    exact (B.ortho.inner_left_sum c hj).trans (inner_conj_symm x (B.ψ j))
  have nrm : ‖z‖^2 = ∑ j ∈ J, ‖inner ℂ x (B.ψ j)‖^2 := by
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ),B.ortho.inner_sum c c J]
    simp only [Complex.conj_mul',←Complex.ofReal_pow]
    change (∑ j ∈ J, ((‖c j‖^2:ℝ):ℂ)).re = _
    rw [Complex.re_sum]
    simp only [Complex.ofReal_re]
    exact Finset.sum_congr rfl (fun j _ => congrArg (·^2) (norm_inner_symm (𝕜:=ℂ) (B.ψ j) x))
  have H := orth.sum_inner_products_le (s:=J) z
  rw [nrm] at H
  calc
    _ = ∑ i ∈ J, ‖inner ℂ (v i) z‖^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      change ‖inner ℂ x (v i)‖^2 = ‖inner ℂ (v i) z‖^2
      rw [←project i hi,norm_inner_symm (𝕜:=ℂ) z (v i)]
    _ ≤ _ := H

/-- For a bounded operator `T`, the sum of `‖T ψ‖²` over an orthonormal basis of an eigenspace
does not increase when the basis is translated. -/
theorem GibbsCell.translated_average_block (B : GibbsCell M β l hl) (t : Cell) (ht : l • t=0)
    {n : ℕ} (T : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S n) (e : ℝ) :
    ∑ j ∈ B.energyBlock e, ‖T (spatialTranslate S t (B.ψ j))‖^2 ≤
    ∑ j ∈ B.energyBlock e, ‖T (B.ψ j)‖^2 := by
  have H j := hasSum_norm_sectorCoeff_sq _ (T (spatialTranslate S t (B.ψ j)))
  have K j := hasSum_norm_sectorCoeff_sq _ (T (B.ψ j))
  apply hasSum_le _ (hasSum_sum (s:=B.energyBlock e) (fun j _ => H j))
    (hasSum_sum (s:=B.energyBlock e) (fun j _ => K j))
  intro p
  have h := translated_scalar_block B t ht e (T.adjoint (sectorMode S p.1 p.2))
  simpa only [sectorCoeff,ContinuousLinearMap.adjoint_inner_left] using h

/-- For a bounded operator `T`, the mean of `‖T ψ‖²` in the Gibbs state does not increase under a
primitive translation. -/
theorem GibbsCell.translated_average_le (B : GibbsCell M β l hl) (t : Cell) (ht : l • t=0)
    {n : ℕ} (T : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S n) :
    (∑' j, canonicalGibbs B.levels j * ‖T (spatialTranslate S t (B.ψ j))‖^2) ≤
    ∑' j, canonicalGibbs B.levels j * ‖T (B.ψ j)‖^2 := by
  classical
  let w := canonicalGibbs B.levels
  let a j := ‖T (spatialTranslate S t (B.ψ j))‖^2
  let b j := ‖T (B.ψ j)‖^2
  have bound (z : SpaceSpinL2 S N) (hz : ‖z‖=1) : ‖T z‖^2 ≤ ‖T‖^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simpa only [hz,mul_one] using T.le_opNorm z
  have sum (f : ℕ → ℝ) (pos : ∀ j, 0≤f j) (le : ∀ j, f j ≤ ‖T‖^2) :
      Summable (fun j => w j * f j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (pos j))
      (fun j => mul_le_mul_of_nonneg_left (le j) (canonicalGibbs_pos _ _).le)
      ((canonicalGibbs_summable B.levels).mul_right _)
  have sa := sum a (fun _ => sq_nonneg _) (fun j => bound _ (by simp [B.ortho.norm_eq_one]))
  have sb := sum b (fun _ => sq_nonneg _) (fun j => bound _ (B.ortho.norm_eq_one j))
  have gr (f : ℕ → ℝ) (e : ℝ) :
      (∑' j : B.levels.energy ⁻¹' {e}, w j * f j) =
      (Real.exp (-B.levels.β*e)/canonicalPartition B.levels) * ∑ j ∈ B.energyBlock e, f j := by
    have eqn : B.levels.energy ⁻¹' {e} = (B.energyBlock e : Set ℕ) :=
      Set.ext fun j => (B.mem_energyBlock e j).symm
    rw [eqn]
    refine (Finset.tsum_subtype (B.energyBlock e) (fun j => w j * f j)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [w,canonicalGibbs,(B.mem_energyBlock e j).mp hj]
  apply hasSum_le _ (sa.hasSum.tsum_fiberwise B.levels.energy) (sb.hasSum.tsum_fiberwise B.levels.energy)
  intro e
  rw [gr a,gr b]
  exact mul_le_mul_of_nonneg_left (B.translated_average_block t ht T e) (div_nonneg (Real.exp_pos _).le (canonicalPartition_pos B.levels).le)

end ThermalCrystals.Interacting
