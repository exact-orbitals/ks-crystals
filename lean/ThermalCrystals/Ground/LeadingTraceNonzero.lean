module

public import ThermalCrystals.Ground.ContactTwoTagValue
public import ThermalCrystals.Ground.PairHessianInverse
public import ThermalCrystals.Ground.NormingVectorTrace

/-!
# The leading trace along a sequence of cells

If the second-order coefficients along the axis of the second electron do not tend to zero, then
one of the finitely many components of the leading trace stays bounded below along a subsequence.
This holds although the index of the spherical harmonic may vary along the sequence, because the
coefficients are recovered from the components by fixed linear maps.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ThermalCrystals.Ground

open Interacting

private theorem channel_of_not_tendsto {ι : Type} [Fintype ι] (w : ℕ → ι → Fin 3 → ℝ)
    (hw : ∀ n b i, 0 ≤ w n b i) (h : ¬ Tendsto w atTop (𝓝 0)) :
    ∃ b i, ∃ ε > (0 : ℝ), ∃ᶠ n in atTop, ε ≤ w n b i := by
  by_contra hnone
  apply h
  refine tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun i => ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hn : ¬ (∃ᶠ n in atTop, ε ≤ w n b i) := fun hf => hnone ⟨b, i, ε, hε, hf⟩
  have he : ∀ᶠ n in atTop, ¬ ε ≤ w n b i := not_frequently.mp hn
  filter_upwards [he] with n hn'
  change dist (w n b i) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw n b i)]
  exact lt_of_not_ge hn'

namespace RetainedSequence

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : RetainedSequence M c)

local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- If the axis coefficients at the scale `s` do not tend to zero, then some component of the
leading trace of the normalized vector has norm at least `ε > 0` along a subsequence. The Green
functions are the ones that define the vector. -/
theorem leadingTrace_ne_zero_frequently (s : ℝ) (haxis : ¬ Tendsto (T.axis s) atTop (𝓝 0))
    (green : ∀ j, GreenLocalRepresentative (Λ.supercell (T.seq.size j) (T.seq.size_pos j))
      (T.seq.ensemble j).cell.green) :
    ∃ b : Fin (2 * T.q + 1), ∃ i : Fin 3, ∃ ε > (0 : ℝ), ∃ᶠ j in atTop, ε ≤
      ‖(T.seq.ensemble j).twoHoleSmoothMask c R (32 * s)
        ((T.seq.ensemble j).twoHoleNormingVector (T.two j) (green j) c R Z (M.charge T.p.1)
          s T.q b i)‖ := by
  obtain ⟨C, hC, L₀, hN⟩ := pairHessian_uniform_leftInverse Λ c R T.ne_centre.symm
  obtain ⟨L, hL⟩ := harmonicGradCoeff_leftInverse T.q
  let W (n : ℕ) (b : Fin (2 * T.q + 1)) (i : Fin 3) :=
    ‖(T.seq.ensemble n).twoHoleSmoothMask c R (32 * s)
      ((T.seq.ensemble n).twoHoleNormingVector (T.two n) (green n) c R Z (M.charge T.p.1)
        s T.q b i)‖
  have hw (n b i) : 0 ≤ W n b i := norm_nonneg _
  refine channel_of_not_tendsto W hw ?_
  intro hz
  let F (w : Fin (2 * T.q + 1) → Fin 3 → ℝ) :=
    ∑ a, ∑ j, ∑ b, |L a j b| * ∑ i, C * w b i
  have hc : Continuous F := by unfold F; fun_prop
  have hf : Tendsto (fun n => F (W n)) atTop (𝓝 0) := by
    have h0 : F 0 = 0 := by simp [F]
    have h : Tendsto (fun n => F (W n)) atTop (𝓝 (F 0)) := hc.continuousAt.tendsto.comp hz
    rwa [h0] at h
  apply haxis
  refine squeeze_zero' (Eventually.of_forall fun n => show 0 ≤ T.axis s n from norm_nonneg _) ?_ hf
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop L₀] with n hn
  let E := T.seq.ensemble n
  obtain ⟨N, hinv, hbound⟩ := hN _ (T.seq.size_pos n) hn E (green n)
  have hu := E.norm_map_twoHoleSecondTrace_zero_le (T.two n) (green n) c R Z (M.charge T.p.1)
    s T.q N hinv L hL (E.twoHoleSmoothMask c R (32 * s)) (T.a n)
  refine hu.trans (le_trans (b := ∑ j, ∑ b, |L (T.a n) j b| * ∑ i, C * W n b i) ?_ ?_)
  · refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (hbound j i) (hw n b i)
  · exact Finset.single_le_sum (f := fun a => ∑ j, ∑ b, |L a j b| * ∑ i, C * W n b i)
      (fun a _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg hC.le (hw n b i)))
      (Finset.mem_univ (T.a n))

end RetainedSequence

end ThermalCrystals.Ground
