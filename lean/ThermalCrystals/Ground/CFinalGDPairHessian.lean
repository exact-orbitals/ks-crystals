import ThermalCrystals.Ground.CFinalGDGreenHessian

/-!
# Uniform left inverse of the physical pair Hessian

The determinant is eventually nonzero by convergence to the free Coulomb
matrix. The adjugate formula gives a continuous inverse there. Bound its
nine entries on a common tail before choosing any cell or Green witness.
-/

noncomputable section

open Filter
open scoped Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary

private theorem eventual_left_inverse {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hA : Tendsto A atTop (𝓝 H)) (hH : H.det ≠ 0) :
    ∃ C > (0 : ℝ), ∀ᶠ l in atTop, ∃ N : Matrix (Fin 3) (Fin 3) ℝ,
      N * A l = 1 ∧ ∀ i j, |N i j| ≤ C := by
  let B := fun M : Matrix (Fin 3) (Fin 3) ℝ => M.det⁻¹ • M.adjugate
  have hdc : Continuous (fun X : Matrix (Fin 3) (Fin 3) ℝ => X.det) := continuous_id.matrix_det
  have hac : Continuous (fun X : Matrix (Fin 3) (Fin 3) ℝ => X.adjugate) :=
    continuous_id.matrix_adjugate
  have hdet : Tendsto (fun l => (A l).det) atTop (𝓝 H.det) :=
    hdc.continuousAt.tendsto.comp hA
  have hadj : Tendsto (fun l => (A l).adjugate) atTop (𝓝 H.adjugate) :=
    hac.continuousAt.tendsto.comp hA
  have hB : Tendsto (fun l => B (A l)) atTop (𝓝 (B H)) := (hdet.inv₀ hH).smul hadj
  let S := ∑ i, ∑ j, |B H i j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound (i j : Fin 3) : |B H i j| ≤ S := by
    apply le_trans (b := ∑ k, |B H i k|)
    · exact Finset.single_le_sum (f := fun k => |B H i k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    · exact Finset.single_le_sum (f := fun k => ∑ u, |B H k u|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hentry (i j : Fin 3) : ∀ᶠ l in atTop, |B (A l) i j| ≤ S + 1 := by
    have hc : Continuous (fun X : Matrix (Fin 3) (Fin 3) ℝ => X i j) :=
      continuous_id.matrix_elem i j
    have ht : Tendsto (fun l => |B (A l) i j|) atTop (𝓝 |B H i j|) :=
      (hc.continuousAt.tendsto.comp hB).abs
    have hlt : |B H i j| < S + 1 := (hbound i j).trans_lt (by linarith)
    exact ht.eventually (ge_mem_nhds hlt)
  have hall : ∀ᶠ l in atTop, ∀ i j, |B (A l) i j| ≤ S + 1 :=
    eventually_all.2 fun i => eventually_all.2 (hentry i)
  have hn : ∀ᶠ l in atTop, (A l).det ≠ 0 := hdet.eventually (isOpen_ne.mem_nhds hH)
  refine ⟨S + 1, by positivity, ?_⟩
  filter_upwards [hall, hn] with l hl hnz
  refine ⟨B (A l), ?_, hl⟩
  dsimp only [B]
  rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hnz, one_smul]

/-- A common threshold and entry bound for the left inverses used by
`GroundCell.norm_map_twoHoleSecondTrace_zero_le`. The matrix in the sum
is computed with the caller's own representative on that cell. -/
theorem cfinalGD_pairHessian_uniform_leftInverse (Λ : Lattice) (c R : Phys) (hne : c ≠ R) :
    ∃ C > (0 : ℝ), ∃ L : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl)
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
        ∃ N : Fin 3 → Fin 3 → ℝ,
          (∀ j j', ∑ i, N j i * E.twoHolePairHessian g c R i j' = if j = j' then 1 else 0) ∧
          ∀ j i, |N j i| ≤ C := by
  obtain ⟨A, hA, he⟩ := cfinalGD_pairHessian_limit Λ c R hne
  have hd : (cfinalGDHessian (fun z => ‖z‖⁻¹) (c - R)).det ≠ 0 := by
    have h := congrArg Matrix.det (cfinalGD_coulomb_leftInverse (sub_ne_zero.mpr hne))
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz
    rw [hz, mul_zero] at h
    exact zero_ne_one h
  obtain ⟨C, hC, hN⟩ := eventual_left_inverse hA hd
  obtain ⟨L, hL⟩ := eventually_atTop.mp (he.and hN)
  refine ⟨C, hC, L, ?_⟩
  intro l hl hlL M E g
  obtain ⟨heq, N, hleft, hb⟩ := hL l hlL
  refine ⟨fun j i => N j i, ?_, hb⟩
  intro j j'
  have hij := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X j j') hleft
  simpa only [Matrix.mul_apply, Matrix.one_apply, heq hl E g] using hij

end ThermalCrystals.Ground
