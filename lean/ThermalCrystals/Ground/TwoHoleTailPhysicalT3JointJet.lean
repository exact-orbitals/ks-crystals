import ThermalCrystals.Ground.TwoHoleTailPhysicalT3Slice
import ThermalCrystals.Ground.TwoHoleTailPhysicalTailDerivative

/-! Recover the local y jet of the very same joint representative
used by the shell consumer. The physical multiplier is read only
on the support of each y test. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volX" => (volume : Measure Phys)
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "H" => Lp K 2 volX

theorem physical_t3_joint_jet {R s R₀ s₀ : ℝ} (rx : R ≤ R₀) (sy : s ≤ s₀)
    (T : K →L[ℂ] K) (W : H →L[ℂ] H)
    (gate : ∀ v, ∀ᵐ y ∂volX, y ∈ ball (0:Phys) s₀ → W v y = T (v y))
    (raw u : List (Fin 3) → Lp H 2 volX) (J : List (Fin 3) → Phys × Phys → K)
    (act : ∀ w : List (Fin 3), w.length ≤ 2 → u w = W.compLp (raw w))
    (read : ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R), ∀ w : List (Fin 3),
      (fun y => u w x y) =ᵐ[(volume : Measure Phys).restrict (ball 0 s)]
        (fun y => J w (x,y)))
    (tests : ∀ w : List (Fin 3), w.length < 2 → ∀ j,
      PhysicalTailDerivative T R₀ s₀ j (raw w) (raw (j :: w))) :
    ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R),
      IsHilbertSobolevJetOn (ball (0:Phys) s) 2 (fun w y => J w (x,y)) := by
  let testAt := fun (w : List (Fin 3)) (j : Fin 3) (x : Phys) =>
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball (0:Phys) s →
      (∫ y, fderiv ℝ φ y (EuclideanSpace.single j 1) • T (raw w x y)) =
        -∫ y, φ y • T (raw (j :: w) x y)
  have each (w : List (Fin 3)) (j : Fin 3) :
      ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R), w.length < 2 → testAt w j x := by
    by_cases hw : w.length < 2
    · have law := tests w hw j
      unfold PhysicalTailDerivative at law
      apply (ae_restrict_iff' measurableSet_ball).mpr
      filter_upwards [law] with x hx inside _ φ sm cp sub
      exact hx (ball_subset_ball rx inside) φ sm cp (sub.trans (ball_subset_ball sy))
    · exact ae_of_all _ fun _ h => (hw h).elim
  have allTests : ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R),
      ∀ (w : List (Fin 3)) (j : Fin 3), w.length < 2 → testAt w j x :=
    ae_all_iff.mpr (fun w => ae_all_iff.mpr (each w))
  have reps : ∀ᵐ x ∂volX, ∀ w, W.compLp (raw w) x = W (raw w x) :=
    ae_all_iff.mpr (fun w => W.coeFn_compLp (raw w))
  filter_upwards [read, allTests, ae_restrict_of_ae reps] with x hr ht he
  refine physical_t3_slice s (fun w y => J w (x,y)) (fun w y => T (raw w x y)) ?_ ?_ ?_
  · intro w _
    exact MemLp.ae_eq (hr w) ((Lp.memLp (u w x)).mono_measure Measure.restrict_le_self)
  · intro w hw
    refine (hr w).symm.trans ?_
    rw [act w hw, he w]
    apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards [gate (raw w x)] with y hy inside
    exact hy (ball_subset_ball sy inside)
  · exact fun w hw j => ht w j hw

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
