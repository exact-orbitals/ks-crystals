import ThermalCrystals.Ground.DyadicAssembly
import ThermalCrystals.Ground.TwoHoleTailShiftLeavesStatements

/-! A local joint representative may only agree with the tested
columns on the y ball. Both factors in integration by parts vanish
outside the support of the same test. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.ColumnEngine

open private all_directions from ThermalCrystals.Ground.DyadicAssembly

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

private theorem t3_test_congr {s : ℝ} {f g : Phys → K}
    (same : f =ᵐ[(volume : Measure Phys).restrict (ball 0 s)] g)
    (a : Phys → ℝ) (off : ∀ y ∉ ball (0:Phys) s, a y = 0) :
    (∫ y, a y • f y) = ∫ y, a y • g y := by
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp same] with y hy
  by_cases h : y ∈ ball (0:Phys) s
  · rw [hy h]
  · rw [off y h, zero_smul, zero_smul]

/-- Transfer axis tests to the local representative, then sum the
three identities for an arbitrary real direction. Prepending j to
[i] uses the ordered entry [j,i]. -/
theorem physical_t3_slice (s : ℝ) (J U : List (Fin 3) → Phys → K)
    (mem : ∀ w : List (Fin 3), w.length ≤ 2 → MemLp (J w) 2 ((volume : Measure Phys).restrict (ball 0 s)))
    (same : ∀ w : List (Fin 3), w.length ≤ 2 → J w =ᵐ[(volume : Measure Phys).restrict (ball 0 s)] U w)
    (tests : ∀ w : List (Fin 3), w.length < 2 → ∀ (j : Fin 3) (φ : Phys → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ ball (0:Phys) s →
      (∫ y, fderiv ℝ φ y (EuclideanSpace.single j 1) • U w y) =
        -∫ y, φ y • U (j :: w) y) :
    IsHilbertSobolevJetOn (ball (0:Phys) s) 2 J := by
  refine ⟨mem, ?_⟩
  intro w hw φ sm cp sub v
  have next (i : Fin 3) : (i :: w).length ≤ 2 := by
    simp only [List.length_cons]
    omega
  apply all_directions (mem w hw.le) (fun i => mem (i :: w) (next i)) φ sm cp sub _ v
  intro j
  have left := t3_test_congr (same w hw.le)
    (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) (by
      intro y hy
      have outside : y ∉ tsupport φ := fun h => hy (sub h)
      rw [fderiv_of_notMem_tsupport ℝ outside, ContinuousLinearMap.zero_apply])
  have right := t3_test_congr (same (j :: w) (next j)) φ (by
    intro y hy
    exact not_ne_iff.mp fun h => hy (sub (subset_tsupport φ h)))
  exact left.trans ((tests w hw j φ sm cp sub).trans (congrArg Neg.neg right.symm))

end ThermalCrystals.Ground.ColumnEngine
