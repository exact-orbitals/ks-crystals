import ThermalCrystals.Ground.TwoHoleTheoremMAxisRow
import ThermalCrystals.Ground.TwoHoleTheoremMAxisForcing
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverTests

/-! # Theorem M: punctured tests and Cartesian integration by parts

The weak computation of the first cusp gauge only needs tests disjoint from
`X = 0`. This module recovers the almost-everywhere row on the entire first
chart, and reads the kinetic term from the second pure Cartesian jet rows.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-- A punctured first-tag test law determines the same row almost everywhere
on the full ball. In particular no PDE extension or boundary trace at the
puncture is a prerequisite for the subsequent continuous trace argument. -/
theorem twoHoleTheoremM_ae_row_of_punctured_tests {n : ℕ} [NeZero n] {r : ℝ}
    {lhs rhs : Euc n → ℂ}
    (hi : LocallyIntegrableOn (fun X => lhs X - rhs X) (ball 0 r \ {0}) volume)
    (h : ∀ ψ : Euc n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball 0 r → (0 : Euc n) ∉ tsupport ψ →
      ∫ X, ψ X • (lhs X - rhs X) = 0) :
    lhs =ᵐ[(volume : Measure (Euc n)).restrict (ball 0 r)] rhs := by
  have ho : IsOpen (ball (0 : Euc n) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hrow := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
    (fun ψ hs hc hin => h ψ hs hc
      (fun X hX => (hin hX).1) (fun h0 => (hin h0).2 (Set.mem_singleton 0)))
  rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [hrow, volume.ae_ne (0 : Euc n)] with X hX hx hr
  exact sub_eq_zero.mp (hX ⟨hr, (fun e => hx (Set.mem_singleton_iff.mp e))⟩)

private theorem axis_part {n : ℕ} {i j : Fin n} :
    (EuclideanSpace.single i (1 : ℝ) : Euc n) j = if j = i then 1 else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Twice integrating in one lifted Cartesian direction moves the second
derivative of a scalar test onto the corresponding ordered row. This is
valid for any bounded real-linear receiver functional, with no dependence
on a strong derivative of the physical column. -/
theorem twoHoleTheoremM_pure_second_test {n m a b : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : List (Fin n) → List (Fin m) → Euc n × Euc m → H}
    (hU : IsMixedSobolevJet a b U) (ha : 2 ≤ a)
    (A : Lp H 2 (volume : Measure (Euc m)) →L[ℝ] F)
    (i : Fin n) (ψ : Euc n → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ X, (fderiv ℝ (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) X
        (EuclideanSpace.single i 1)) • A (mixedSlice (U [] []) X)) =
      ∫ X, ψ X • A (mixedSlice (U [i, i] []) X) := by
  let e : Euc n := EuclideanSpace.single i 1
  let f := fun w (X : Euc n) => mixedSlice (U w []) X
  have hf : IsHilbertSobolevJet a f := (mixed_curry U hU [] (by simp)).1
  have eq (w : List (Fin n)) (hw : w.length < a) (φ : Euc n → ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      (∫ X, fderiv ℝ φ X e • A (f w X)) = -∫ X, φ X • A (f (i :: w) X) := by
    have h := ((hf.weak w hw).map_clm
      ((hf.memLp w hw.le).locallyIntegrable (by norm_num))
      (fun j => (hf.memLp (j :: w) (by simpa using hw)).locallyIntegrable (by norm_num))
      A) φ hφ hφc e
    simpa [e, axis_part] using h
  let χ : Euc n → ℝ := fun x => fderiv ℝ ψ x e
  have hχ : ContDiff ℝ ∞ χ := (hs.fderiv_right (by simp)).clm_apply contDiff_const
  exact (eq [] (by simp; omega) χ hχ (hc.fderiv_apply ℝ e)).trans
    (by simpa only [neg_neg] using congrArg Neg.neg (eq [i] (by simp; omega) ψ hs hc))

section Lifted

universe u v

variable (d : ℕ) {K : Type u} {Q : Type v}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
  [IsScalarTower ℝ ℂ K] [CompleteSpace K]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [InnerProductSpace ℝ Q]
  [IsScalarTower ℝ ℂ Q] [CompleteSpace Q]

local notation "Slice" H:max => Lp H 2 (volume : Measure Phys)
local notation "Jet" H:max =>
  List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → H

/-- The receiver-tested residual before taking the axis limit. The form
and kinetic test functionals are independent of the first tag. -/
def twoHoleTheoremM_lifted_test_residual (κ : ℝ) (U G : Jet K) (V : Jet Q)
    (A F : Slice K →L[ℝ] ℂ) (B : Slice Q →L[ℝ] ℂ) (X : PartialWaveSpace d) : ℂ :=
  A (mixedSlice (U [] []) X) + B (mixedSlice (V [] []) X) -
    (F (mixedSlice (G [] []) X + (1 / 2 : ℝ) • ∑ i, mixedSlice (U [i, i] []) X) -
      κ • ∑ i, unitRadialDrift d X i • F (mixedSlice (U [i] []) X))

omit [InnerProductSpace ℂ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
  [InnerProductSpace ℂ Q] [IsScalarTower ℝ ℂ Q] [CompleteSpace Q] in
/-- The lifted residual is square integrable. No independent integrability
assumption is needed to apply distributional uniqueness to the physical row. -/
theorem twoHoleTheoremM_lifted_test_residual_memLp (κ : ℝ) (U G : Jet K) (V : Jet Q)
    (hU : IsMixedSobolevJet (d + 4) 2 U) (hG : IsMixedSobolevJet (d + 2) 2 G)
    (hV : IsMixedSobolevJet (d + 3) 2 V)
    (A F : Slice K →L[ℝ] ℂ) (B : Slice Q →L[ℝ] ℂ) :
    MemLp (twoHoleTheoremM_lifted_test_residual d κ U G V A F B) 2 volume := by
  have hu (w : List (Fin (2 * d + 3))) (hw : w.length ≤ d + 4) :
      MemLp (mixedSlice (U w [])) 2 volume :=
    memLp_mixedSlice (hU.memLp w [] hw (by simp))
  have ha := A.comp_memLp' (hu [] (by simp))
  have hb := B.comp_memLp' (memLp_mixedSlice (hV.memLp [] [] (by simp) (by simp)))
  have hg := memLp_mixedSlice (hG.memLp [] [] (by simp) (by simp))
  have hl : MemLp (fun X => ∑ i, mixedSlice (U [i, i] []) X) 2 volume :=
    memLp_finsetSum Finset.univ fun i _ => hu [i, i] (by simp)
  have hf := F.comp_memLp' (hg.add (hl.const_smul (1 / 2 : ℝ)))
  have hd (i : Fin (2 * d + 3)) :
      MemLp (fun X => unitRadialDrift d X i • F (mixedSlice (U [i] []) X)) 2 volume := by
    have hi := F.comp_memLp' (hu [i] (by simp))
    have hm : Measurable (fun X => unitRadialDrift d X i) := by
      simp only [unitRadialDrift, PiLp.smul_apply, smul_eq_mul]
      exact measurable_norm.inv.mul (EuclideanSpace.proj i).continuous.measurable
    apply hi.of_le (hm.aestronglyMeasurable.smul hi.aestronglyMeasurable)
    filter_upwards with X
    change ‖unitRadialDrift d X i • F (mixedSlice (U [i] []) X)‖ ≤
      ‖F (mixedSlice (U [i] []) X)‖
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le (unitRadialDrift d X) i).trans ?_)
    by_cases hx : X = 0
    · simp [hx, unitRadialDrift]
    · rw [unitRadialDrift, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg X)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  exact (ha.add hb).sub (hf.sub ((memLp_finsetSum Finset.univ fun i _ => hd i).const_smul κ))

/-- Pass the punctured weak form directly to the receiver axis, with the
same pure second Cartesian and forcing traces used by the frozen M3. -/
theorem twoHoleTheoremM_axis_row_of_punctured_tests {r : ℝ} (hr : 0 < r) (κ : ℝ)
    (U G : Jet K) (V : Jet Q)
    (hU : IsMixedSobolevJet (d + 4) 2 U) (hG : IsMixedSobolevJet (d + 2) 2 G)
    (hV : IsMixedSobolevJet (d + 3) 2 V)
    (heven : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      U [] [] (-z.1, z.2) = U [] [] z)
    (A F : Slice K →L[ℝ] ℂ) (B : Slice Q →L[ℝ] ℂ)
    (h : ∀ ψ : PartialWaveSpace d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball 0 r → (0 : PartialWaveSpace d) ∉ tsupport ψ →
      ∫ X, ψ X • twoHoleTheoremM_lifted_test_residual d κ U G V A F B X = 0) :
    A (mixedTrace U [] 0) + B (mixedTrace V [] 0) =
      F (mixedTrace G [] 0 + (1 / 2 : ℝ) •
        ∑ i, mixedTrace (fun w v => U (w ++ [i, i]) v) [] 0) := by
  have : NeZero (2 * d + 3) := ⟨by omega⟩
  have hm := twoHoleTheoremM_lifted_test_residual_memLp d κ U G V hU hG hV A F B
  have hi := (hm.locallyIntegrable (by norm_num)).locallyIntegrableOn (s := ball 0 r \ {0})
  apply twoHoleTheoremM_axis_row d hr κ U G V hU hG hV heven A F B
  exact twoHoleTheoremM_ae_row_of_punctured_tests hi h

end Lifted

end ThermalCrystals.Ground
