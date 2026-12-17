import ThermalCrystals.PhysicalResponseSources.P2DerivativeCalculus

/-! The half-line test in fixed-target cooling. A continuous cutoff of the
shifted inverse energy selects a compact window separated from the chemical
level. No spectral gap of the fibre Hamiltonian is used. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.FixedTargetCooling
open Passage Passage.ResolventCalculus Uniqueness
local notation "H" => Lp ℂ 2 μcell
local notation "Op" => H →L[ℂ] H

private theorem norm_le_of_diagonal (E : HilbertBasis ℕ ℂ H) (A : Op) (m : ℕ → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hm : ∀ i, |m i| ≤ c)
    (hA : ∀ i, A (E i) = (m i : ℂ) • E i) : ‖A‖ ≤ c := by
  have eq : A = basisMultiplier E m hc hm := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr E.dense_span)
    rintro _ ⟨i,rfl⟩
    rw [hA, basisMultiplier_basis]
  rw [eq]
  exact basisMultiplier_norm_le _ _ _ _

private theorem fd_reflection (β t : ℝ) : 2 - fd β 0 t = fd β 0 (-t) := by
  simp only [fd, sub_zero, mul_neg, Real.exp_neg]
  have h := Real.exp_pos (β*t)
  field_simp
  ring

private theorem fd_cutoff_error (β δ t q : ℝ) (hβ : 0 ≤ β)
    (side : (q = 0 ∧ δ ≤ t) ∨ (q = 2 ∧ t ≤ -δ)) :
    |fd β 0 t - q| ≤ 2 * Real.exp (-(β*δ)) := by
  have bound (t : ℝ) (ht : δ ≤ t) : fd β 0 t ≤ 2 * Real.exp (-(β*δ)) := by
    have hh := fd_le_two_exp β 0 t
    simp only [mul_zero,Real.exp_zero,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left ht hβ))) (by norm_num))
  rcases side with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
  · simpa only [sub_zero, abs_of_pos (fd_pos β 0 t)] using bound t ht
  · rw [abs_of_neg (sub_neg.mpr (fd_lt_two _ _ _)),neg_sub,fd_reflection]
    exact bound (-t) (by linarith)

/-- The limit resolvent's cutoff detects full occupation below zero and empty
occupation above zero on each actual fibre. The estimate holds for any
continuous shifted-resolvent test supported on the prescribed half-line away
from zero energy, regardless of degeneracies or bands crossing that level. -/
theorem cooling_halfline_cutoff {L : Lattice} {v : Cell → ℝ} {vs : ℕ → Cell → ℝ}
    {κ : Fin 3 → ℝ} (E : ∀ n, Eigenbasis L (vs n) κ) (F : Eigenbasis L v κ)
    {S δ : ℝ} (hδ : 0 < δ) (gE : ∀ n i, 1 ≤ (E n).ε i + S) (gF : ∀ i, 1 ≤ F.ε i + S)
    (hres : Tendsto (fun n => spectralResolvent (E n) S (gE n)) atTop
      (𝓝 (spectralResolvent F S gF)))
    (β : ℕ → ℝ) (hcold : Tendsto β atTop atTop) (hβ : ∀ n, 0 < β n)
    (summable : ∀ n, Summable fun i => fd (β n) 0 ((E n).ε i))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) (q : ℝ)
    (side : (q = 0 ∧ ∀ t, f (t+S)⁻¹ ≠ 0 → δ ≤ t) ∨
            (q = 2 ∧ ∀ t, f (t+S)⁻¹ ≠ 0 → t ≤ -δ)) :
    Tendsto (fun n => (((fdMatrix (β n) 0 (E n) (summable n)).operator -
      (q : ℂ) • (1 : Op)) * spectralFunction F S gF f hf)) atTop (𝓝 0) := by
  let Γ n := (fdMatrix (β n) 0 (E n) (summable n)).operator
  let D n : Op := Γ n - (q : ℂ) • (1 : Op)
  let T n := spectralFunction (E n) S (gE n) f hf
  let U := spectralFunction F S gF f hf
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)
  have hcap (n : ℕ) : ‖D n‖ ≤ 2 := by
    let b := hilbertBasis (E n)
    have hdiag i : D n (b i) = ((fd (β n) 0 ((E n).ε i) - q : ℝ) : ℂ) • b i := by
      have hh : Γ n (b i) = (fd (β n) 0 ((E n).ε i) : ℂ) • b i := by
        dsimp only [b]
        rw [hilbertBasis_apply]
        change (fdMatrix (β n) 0 (E n) (summable n)).operator
          ((fdMatrix (β n) 0 (E n) (summable n)).vector i) = _
        exact DensityMatrix.operator_vector _ _
      change Γ n (b i) - (q:ℂ) • (b i) = _
      rw [hh, ← sub_smul,Complex.ofReal_sub]
    apply norm_le_of_diagonal b (D n) _ (by norm_num : (0:ℝ) ≤ 2) _ hdiag
    intro i
    have h1 := fd_pos (β n) 0 ((E n).ε i)
    have h2 := fd_lt_two (β n) 0 ((E n).ε i)
    rcases side with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  have small (n : ℕ) : ‖D n * T n‖ ≤ 2 * Real.exp (-(β n * δ)) * M := by
    let b := hilbertBasis (E n)
    let m i := (fd (β n) 0 ((E n).ε i) - q) * f ((E n).ε i + S)⁻¹
    apply norm_le_of_diagonal b _ m (by positivity)
    · intro i
      let t := (E n).ε i
      have ht : 1 ≤ t+S := gE n i
      have hbound : |f (t+S)⁻¹| ≤ M := hM _ ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ ht⟩
      change |(fd (β n) 0 t - q) * f (t+S)⁻¹| ≤ _
      by_cases hz : f (t+S)⁻¹ = 0
      · rw [hz,mul_zero,abs_zero]; positivity
      rw [abs_mul]
      apply mul_le_mul _ hbound (abs_nonneg _) (by positivity)
      apply fd_cutoff_error _ _ _ _ (hβ n).le
      exact side.imp (fun h => ⟨h.1,h.2 t hz⟩) (fun h => ⟨h.1,h.2 t hz⟩)
    · intro i
      have hh : Γ n (b i) = (fd (β n) 0 ((E n).ε i) : ℂ) • b i := by
        dsimp only [b]
        rw [hilbertBasis_apply]
        change (fdMatrix (β n) 0 (E n) (summable n)).operator
          ((fdMatrix (β n) 0 (E n) (summable n)).vector i) = _
        exact DensityMatrix.operator_vector _ _
      change D n (spectralFunction (E n) S (gE n) f hf (b i)) = _
      rw [spectralFunction_basis, map_smul]
      change _ • (Γ n (b i) - (q : ℂ) • (b i)) = _
      rw [hh, ← sub_smul, smul_smul]
      simp [m, mul_comm]
  have hT : Tendsto T atTop (𝓝 U) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨r,hr,modulus⟩ := spectralFunction_modulus f hf S ε hε
    filter_upwards [Metric.tendsto_nhds.mp hres r hr] with n hn
    simpa only [dist_eq_norm,T,U] using modulus (E n) F (gE n) gF
      (by simpa only [dist_eq_norm] using hn)
  have hsmall : Tendsto (fun n => 2 * Real.exp (-(β n * δ)) * M) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (hcold.atTop_mul_const hδ)).const_mul 2).mul_const M
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => 2 * ‖U - T n‖ + 2 * Real.exp (-(β n * δ)) * M)
    (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · change ‖D n * U‖ ≤ _
    have he : D n * U = D n * (U - T n) + D n * T n := by rw [mul_sub, sub_add_cancel]
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hcap n) (norm_nonneg _))) (small n))
  · simpa using ((((tendsto_const_nhds (x := U)).sub hT).norm.const_mul 2).add hsmall)

end ThermalCrystals.FixedTargetCooling
