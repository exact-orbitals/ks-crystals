import ThermalCrystals.Ground.ColdYGraph
import ThermalCrystals.Ground.LiftSupported
import ThermalCrystals.Ground.FirstLiftSeedColumn
import ThermalCrystals.Ground.LiftSliceTransport

/-! # Read the form derivative from the ordered family

The local preimages live in a single form space. Evaluate the cut
root just once. The ordered weak law differentiates it in that space,
so there is no second comparison of representatives at the first row.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {d : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Z" => PartialWaveSpace d × Phys

private theorem readCut (I : F →L[ℝ] H) {s : ℝ}
    (χ : Cutoff (2*d+3)) (ω : Cutoff 3)
    (sx : tsupport (⇑χ) ⊆ ball 0 s) (sy : tsupport (⇑ω) ⊆ ball 0 s)
    {q : Z → F} {u : Z → H} (mq : MemLp (firstLiftCutRow χ ω q) 2 volume)
    (mu : MemLp u 2 volume) (matchQ : (fun z => I (q z)) =ᵐ[volume.restrict (ball 0 s)] u) :
    (I.compLpL 2 (volume : Measure (PartialWaveSpace d))).compLpL 2 volume
      (topZeroOuter (firstLiftCutRow χ ω q)) = topZeroBox χ ω u := by
  have sub : tsupport (twoHoleTheoremMTensor χ ω) ⊆ ball (0 : Z) s := by
    exact (twoHoleTheoremMTensor_tsupport χ ω).trans
      ((Set.prod_mono sx sy).trans (ball_prod_same _ _ _).subset)
  have same := smul_of_local measurableSet_ball sub matchQ
  have swap : MeasurePreserving Prod.swap
      ((volume : Measure Phys).prod (volume : Measure (PartialWaveSpace d)))
      ((volume : Measure (PartialWaveSpace d)).prod (volume : Measure Phys)) :=
    Measure.measurePreserving_swap
  rw [SliceTransport.map_outer I mq]
  apply Lp.ext
  filter_upwards [topZeroOuter_ae (I.comp_memLp' mq), topZeroBox_ae χ ω mu,
    Measure.ae_ae_of_ae_prod (swap.quasiMeasurePreserving.ae same)] with y a b e
  apply Lp.ext
  filter_upwards [a, b, e] with x hq hu he
  simp only [Function.comp_def] at hq
  rw [hq, hu]
  change (χ x * ω y) • I (q (x,y)) = (χ x * ω y) • u (x,y) at he
  change I (ω y • χ x • q (x,y)) = χ x • ω y • u (x,y)
  rw [map_smul, map_smul, smul_comm (ω y) (χ x)]
  simpa only [smul_smul] using he

/-- The empty word and the three first letters suffice for the form
input. Their common evaluation needs to agree with u only at the root. -/
theorem formRowsOfOrdered {r ε κ A : ℝ} {V : List (Fin 3) → Z → H}
    (ordered : FirstLiftOrdered d r r ε κ A V) (I : F →L[ℝ] H) (inj : Function.Injective I)
    (χ : Cutoff (2*d+3)) (η : Cutoff 3)
    (sx : tsupport (⇑χ) ⊆ ball 0 (r/2)) (sy : tsupport (⇑η) ⊆ ball 0 (r/2))
    (forms : ∀ v : List (Fin 3), v.length ≤ 1 →
      ∃ q : Z → F, MemLp q 2 (volume.restrict (ball 0 (r/2))) ∧
        (fun z => I (q z)) =ᵐ[volume.restrict (ball 0 (r/2))] V v)
    {u : Z → H} (mu : MemLp u 2 volume)
    (same : V [] =ᵐ[volume.restrict (ball 0 (r/2))] u) :
    HasFormRows I χ η u := by
  obtain ⟨q, mq, eq⟩ := forms [] (by simp)
  choose g mg eg using fun j : Fin 3 => forms [j] (by simp)
  have localize (ω : Cutoff 3) (inside : tsupport (⇑ω) ⊆ ball 0 (r/2)) :=
    ordered.seed_form_difference I inj [] (by simp) q g mq mg eq eg χ ω sx inside
  obtain ⟨cut, _, weak, _⟩ := localize η sy
  let dq := fun j : Fin 3 => topZeroOuter (fun z =>
    firstLiftCutRow χ (cutDeriv j η) q z + firstLiftCutRow χ η (g j) z)
  refine ⟨topZeroOuter (firstLiftCutRow χ η q), dq, weak,
    readCut (d := d) I χ η sx sy cut mu (eq.trans same), ?_⟩
  intro j
  have sub := (firstLift_cut_support η j).trans sy
  exact ⟨topZeroOuter (firstLiftCutRow χ (cutDeriv j η) q),
    readCut (d := d) I χ (cutDeriv j η) sx sub (localize _ sub).1 mu (eq.trans same)⟩

end ThermalCrystals.Ground.ColdGain
