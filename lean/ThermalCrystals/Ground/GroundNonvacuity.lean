import ThermalCrystals.Ground.PhysicalGround
import ThermalCrystals.GibbsNonvacuity.CoulombKato
import ThermalCrystals.GibbsPrimitiveTranslation

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

private theorem exists_minimal_level {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (cell : GibbsCell M 1 l hl) : ∃ n, ∀ m, cell.levels.energy n ≤ cell.levels.energy m := by
  let A := {n | cell.levels.energy n ≤ cell.levels.energy 0}
  have hp : ENNReal.ofReal (Real.exp (-cell.levels.β * cell.levels.energy 0)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hfin : A.Finite :=
    (ENNReal.finite_const_le_of_tsum_ne_top cell.levels.summable.tsum_ofReal_ne_top hp).subset
      (fun n hn => by
        change ENNReal.ofReal (Real.exp (-cell.levels.β * cell.levels.energy 0)) ≤
          ENNReal.ofReal (Real.exp (-cell.levels.β * cell.levels.energy n))
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hβ := cell.levels.beta_pos
        change cell.levels.energy n ≤ cell.levels.energy 0 at hn
        nlinarith)
  obtain ⟨n, hn, hmin⟩ := Set.exists_min_image A cell.levels.energy hfin
    ⟨0, show cell.levels.energy 0 ≤ cell.levels.energy 0 from le_rfl⟩
  refine ⟨n, fun m => ?_⟩
  by_cases hm : cell.levels.energy m ≤ cell.levels.energy 0
  · exact hmin m hm
  · exact hn.trans (le_of_not_ge hm)

private theorem overlap_block_le {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (cell : GibbsCell M β l hl) (t : Cell) (ht : l • t = 0) (e : ℝ)
    (x : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3)) :
    ∑ j ∈ cell.energyBlock e,
        ‖inner ℂ x (spatialTranslate (Λ.supercell l hl) t (cell.ψ j))‖ ^ 2 ≤
      ∑ j ∈ cell.energyBlock e, ‖inner ℂ x (cell.ψ j)‖ ^ 2 := by
  classical
  let S := Λ.supercell l hl
  let J := cell.energyBlock e
  let c j := inner ℂ (cell.ψ j) x
  let z := ∑ j ∈ J, c j • cell.ψ j
  let v j := spatialTranslate S t (cell.ψ j)
  have orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact ((spatialTranslate S t).inner_map_map _ _).trans
      (orthonormal_iff_ite.mp cell.ortho i j)
  have project i (hi : i ∈ J) : inner ℂ z (v i) = inner ℂ x (v i) := by
    have he := (cell.mem_energyBlock e i).mp hi
    have block : v i = ∑ j ∈ J, inner ℂ (cell.ψ j) (v i) • cell.ψ j := by
      simpa only [J, v, he] using cell.translated_block t ht i
    conv_lhs => rw [block, inner_sum]
    conv_rhs => rw [block, inner_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [inner_smul_right]
    congr 1
    exact (cell.ortho.inner_left_sum c hj).trans (inner_conj_symm x (cell.ψ j))
  have nrm : ‖z‖ ^ 2 = ∑ j ∈ J, ‖inner ℂ x (cell.ψ j)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), cell.ortho.inner_sum c c J]
    simp only [Complex.conj_mul', ← Complex.ofReal_pow]
    change (∑ j ∈ J, ((‖c j‖ ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.re_sum]
    simp only [Complex.ofReal_re]
    exact Finset.sum_congr rfl
      (fun j _ => congrArg (· ^ 2) (norm_inner_symm (𝕜 := ℂ) (cell.ψ j) x))
  have H := orth.sum_inner_products_le (s := J) z
  rw [nrm] at H
  calc
    _ = ∑ i ∈ J, ‖inner ℂ (v i) z‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      change ‖inner ℂ x (v i)‖ ^ 2 = ‖inner ℂ (v i) z‖ ^ 2
      rw [← project i hi, norm_inner_symm (𝕜 := ℂ) z (v i)]
    _ ≤ _ := H

private theorem overlap_block {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (cell : GibbsCell M β l hl) (t : Cell) (ht : l • t = 0) (e : ℝ)
    (f : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3)) :
    ∑ j ∈ cell.energyBlock e,
        ‖inner ℂ (cell.ψ j) (spatialTranslate (Λ.supercell l hl) t f)‖ ^ 2 =
      ∑ j ∈ cell.energyBlock e, ‖inner ℂ (cell.ψ j) f‖ ^ 2 := by
  let S := Λ.supercell l hl
  let J := cell.energyBlock e
  have hnt : l • (-t) = 0 := by simp [ht]
  have shift_norm (j : ℕ) :
      ‖inner ℂ (cell.ψ j) (spatialTranslate S t f)‖ =
        ‖inner ℂ f (spatialTranslate S (-t) (cell.ψ j))‖ := by
    calc
      ‖inner ℂ (cell.ψ j) (spatialTranslate S t f)‖ =
          ‖inner ℂ (spatialTranslate S t f) (cell.ψ j)‖ :=
        norm_inner_symm (𝕜 := ℂ) _ _
      _ = ‖inner ℂ (spatialTranslate S (-t) (spatialTranslate S t f))
          (spatialTranslate S (-t) (cell.ψ j))‖ := by
        rw [(spatialTranslate S (-t)).inner_map_map]
      _ = _ := by rw [← spatialTranslate_add, neg_add_cancel, spatialTranslate_zero]
  apply le_antisymm
  · calc
      _ = ∑ j ∈ J, ‖inner ℂ f (spatialTranslate S (-t) (cell.ψ j))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← shift_norm]
      _ ≤ ∑ j ∈ J, ‖inner ℂ f (cell.ψ j)‖ ^ 2 := overlap_block_le cell (-t) hnt e f
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_inner_symm (𝕜 := ℂ) f (cell.ψ j)]
  · have h := overlap_block_le cell t ht e (spatialTranslate S t f)
    calc
      _ = ∑ j ∈ J, ‖inner ℂ f (cell.ψ j)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_inner_symm (𝕜 := ℂ) (cell.ψ j) f]
      _ = ∑ j ∈ J, ‖inner ℂ (spatialTranslate S t f)
          (spatialTranslate S t (cell.ψ j))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [(spatialTranslate S t).inner_map_map]
      _ ≤ ∑ j ∈ J, ‖inner ℂ (spatialTranslate S t f) (cell.ψ j)‖ ^ 2 := h
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_inner_symm (𝕜 := ℂ) (spatialTranslate S t f) (cell.ψ j)]

/-- Every neutral physical supercell has a primitive-translation-invariant ground ensemble. -/
theorem GroundCell.nonempty (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    Nonempty (GroundCell M l hl) := by
  classical
  obtain ⟨cell, hcell⟩ := GibbsNonvacuity.exists_gibbsCell M l hl zero_lt_one .full
  obtain ⟨n₀, hn₀⟩ := exists_minimal_level cell
  let e := cell.levels.energy n₀
  let J := cell.energyBlock e
  have hn₀J : n₀ ∈ J := (cell.mem_energyBlock e n₀).mpr rfl
  have hJ : J.Nonempty := ⟨n₀, hn₀J⟩
  have hcard : (J.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hJ).ne'
  let w : ℕ → ℝ := fun n => if n ∈ J then (J.card : ℝ)⁻¹ else 0
  have hw (n : ℕ) (hn : n ∈ J) : w n = (J.card : ℝ)⁻¹ := by simp [w, hn]
  have hw0 (n : ℕ) (hn : n ∉ J) : w n = 0 := by simp [w, hn]
  have hsum : HasSum w 1 := by
    have h : HasSum w (∑ n ∈ J, w n) :=
      hasSum_sum_of_ne_finset_zero (s := J) (f := w) (fun n hn => hw0 n hn)
    have heq : (∑ n ∈ J, w n) = 1 := by
      calc
        (∑ n ∈ J, w n) = ∑ _n ∈ J, (J.card : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun n hn => hw n hn
        _ = 1 := by simp [nsmul_eq_mul, hcard]
    rwa [heq] at h
  refine ⟨{
    cell := cell
    unrestricted := hcell
    weight := w
    weight_nonneg := fun n => by
      by_cases hn : n ∈ J
      · rw [hw n hn]
        positivity
      · rw [hw0 n hn]
    weight_sum := hsum
    ground := fun n hn m => by
      have hnJ : n ∈ J := by
        by_contra h
        exact hn (hw0 n h)
      have hne := (cell.mem_energyBlock e n).mp hnJ
      rw [hne]
      exact hn₀ m
    invariant := fun t ht f => by
      have hblock := overlap_block cell t ht e f
      rw [tsum_eq_sum (s := J) (fun n hn => by rw [hw0 n hn, zero_mul]),
        tsum_eq_sum (s := J) (fun n hn => by rw [hw0 n hn, zero_mul])]
      calc
        (∑ n ∈ J, w n * ‖inner ℂ (cell.ψ n)
            (spatialTranslate (Λ.supercell l hl) t f)‖ ^ 2) =
            (J.card : ℝ)⁻¹ * ∑ n ∈ J, ‖inner ℂ (cell.ψ n)
              (spatialTranslate (Λ.supercell l hl) t f)‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          rw [hw n hn]
        _ = (J.card : ℝ)⁻¹ * ∑ n ∈ J, ‖inner ℂ (cell.ψ n) f‖ ^ 2 := by rw [hblock]
        _ = ∑ n ∈ J, w n * ‖inner ℂ (cell.ψ n) f‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          rw [hw n hn]
  }⟩

end ThermalCrystals.Ground

