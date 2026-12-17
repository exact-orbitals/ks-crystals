import ThermalCrystals.Ground.MixedChartJet
import ThermalCrystals.Ground.SobolevTraceRadial
import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-! An even lifted mode gains three halves in the first radius,
uniformly in the receiver point and column space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace ThermalCrystals.Ground

open private sobolevTrace_norm_sq_eq sobolevTrace_pointValue_diff
  from ThermalCrystals.Ground.SobolevTraceMixedTrace

/-- Apply the critical even estimate to each receiver word in L²,
then embed the difference of the two receiver traces. -/
theorem even_lift_bound (d : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (J : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → K),
      IsMixedSobolevJet (d+3) 2 J → mixedJetNormSq J (d+3) 2 ≤ B →
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)), J [] [] (-z.1,z.2) = J [] [] z) →
      ∀ X y, ‖mixedPointValue J X y - mixedPointValue J 0 y‖ ≤ C * ‖X‖^(3/2 : ℝ) := by
  obtain ⟨A,hA,even⟩ := jet_even.{0} (2*d+3) (d+3) (by omega)
  obtain ⟨E,hE,embed⟩ := jet_embedding.{0} 3 2 (by norm_num)
  refine ⟨Real.sqrt (2*E*A*B),Real.sqrt_nonneg _,?_⟩
  intro K _ _ _ _ _ J hJ size heven X y
  let D : List (Fin 3) → Phys → K :=
    fun v t => (mixedTrace J v X) t - (mixedTrace J v 0) t
  have levels (l : ℕ) (w : List (Fin 3)) (hw : l + w.length ≤ 2) :
      hardyJetIntegral D l w ≤ A * ‖X‖^3 *
        ∑ k ∈ Finset.range (d+3+1), mixedJetIntegral J k l [] w := by
    induction l generalizing w with
    | zero =>
      have hlen : w.length ≤ 2 := by omega
      have hj := (mixed_curry J hJ w hlen).1
      have he := mixed_even_slices J hJ heven w hlen
      have hs := (even (Lp K 2 (volume : Measure Phys))
        (fun u => mixedSlice (J u w)) hj he).2.2 X
      have eq : hardyJetIntegral D 0 w = ‖mixedTrace J w X - mixedTrace J w 0‖^2 := by
        rw [hardyJetIntegral,sobolevTrace_norm_sq_eq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (mixedTrace J w X) (mixedTrace J w 0)] with t ht
        simp only [D,ht,Pi.sub_apply]
      rw [eq, ← hilbertJetNormSq_mixedSlice J hJ w hlen]
      exact hs
    | succ l ih =>
      rw [hardyJetIntegral]
      simp only [mixedJetIntegral_succ_right]
      rw [Finset.sum_comm,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => ih (i :: w) (by simp only [List.length_cons]; omega)
  have bound (l : ℕ) (hl : l ≤ 2) : hardyJetIntegral D l [] ≤ A * ‖X‖^3 * B := by
    refine (levels l [] (by simpa using hl)).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ size) (by positivity))
    unfold mixedJetNormSq
    exact Finset.sum_le_sum fun k _ => Finset.single_le_sum
      (f := fun j => mixedJetIntegral J k j [] [])
      (fun j _ => mixedJetIntegral_nonneg J k j [] []) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  have hp : ‖mixedPointValue J X y - mixedPointValue J 0 y‖^2 ≤
      E * (hardyJetIntegral D 0 [] + hardyJetIntegral D 2 []) := by
    refine sobolevTrace_pointValue_diff (C := E) (by omega) (by norm_num) hJ ?_ 0 X y
    intro L hL t
    have h := (embed K L hL).2.2 1 one_pos t
    simpa only [one_pow,one_mul,div_one] using h
  have power : (‖X‖ ^ (3/2 : ℝ))^2 = ‖X‖^3 := by
    rw [← Real.rpow_mul_natCast (norm_nonneg X),
      show (3/2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have nn : 0 ≤ Real.sqrt (2*E*A*B) * ‖X‖^(3/2 : ℝ) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) nn).mp
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2*E*A*B by positivity), power]
  exact hp.trans ((mul_le_mul_of_nonneg_left (add_le_add (bound 0 (by decide))
    (bound 2 le_rfl)) hE).trans_eq (by ring))

end ThermalCrystals.Ground
