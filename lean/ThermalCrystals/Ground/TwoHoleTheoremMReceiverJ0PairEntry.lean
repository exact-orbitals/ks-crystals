import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0PairCost
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPairEntry
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Retest

/-! # The signed paired entry from projected first and zeroth form columns -/

/-! # The kinetic adjoints in the paired J₀ equation -/

noncomputable section
open MeasureTheory ContinuousLinearMap
namespace ThermalCrystals.Ground.LiftRegularity
open private chart_apply chart_norm from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Chart

variable {Q E H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem inner_test_norm (A : E →L[ℝ] E) (P : E →L[ℝ] H)
    (K : H →L[ℝ] H) (nk : ‖K‖ ≤ 1) (comm : P.comp A = K.comp P) :
    ‖A.adjoint.comp P.adjoint‖ ≤ ‖P‖ := by
  rw [← adjoint_comp,comm,LinearIsometryEquiv.norm_map]
  exact (K.opNorm_comp_le P).trans (mul_le_of_le_one_left (norm_nonneg _) nk)

/-- Evaluation determines the whole masked graph. The gradient and
the complete y cutoff error commute with that action, so only the
kinetic contraction enters the two adjoint prices. -/
theorem m2_receiver_pair_maps (I : Q →L[ℝ] H) (inj : Function.Injective I) (hi : ‖I‖ ≤ 1)
    (R : E ≃L[ℝ] energyGraph 3 I) {D : ℝ} (hr : ‖R.toContinuousLinearMap‖ ≤ Real.sqrt D)
    (A : E →L[ℝ] E) (K : H →L[ℝ] H) (nk : ‖K‖ ≤ 1)
    (L : Q →L[ℝ] Q) (act : I.comp L = K.comp I) (ω : Cutoff 3) (j : Fin 3) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let K₃ := K.compLpL 2 (volume : Measure Phys)
    J.comp A = K₃.comp J →
    ‖A.adjoint.comp ((energyGradient I j).comp R.toContinuousLinearMap).adjoint‖ ≤
      Real.sqrt 2 * Real.sqrt D ∧
    ‖A.adjoint.comp ((m1ChartTest I ω).comp R.toContinuousLinearMap).adjoint‖ ≤
      m1ChartCost ω * Real.sqrt D := by
  intro J K₃ cmp
  have graph (z : E) : R (A z) = transverseMask I L K act (R z) := by
    apply energyValue_injective I inj
    rw [transverseMask_value]
    exact DFunLike.congr_fun cmp z
  have test (P : energyGraph 3 I →L[ℝ] Column 3 H) {c : ℝ} (hp : ‖P‖ ≤ c)
      (pass : ∀ x, P (transverseMask I L K act x) = K₃ (P x)) :
      ‖A.adjoint.comp (P.comp R.toContinuousLinearMap).adjoint‖ ≤ c * Real.sqrt D := by
    have bound := (P.opNorm_comp_le R.toContinuousLinearMap).trans
      (mul_le_mul hp hr (ContinuousLinearMap.opNorm_nonneg _)
        ((ContinuousLinearMap.opNorm_nonneg P).trans hp))
    refine le_trans (inner_test_norm A _ K₃ (K.norm_compLpL_le.trans nk) ?_) bound
    apply ContinuousLinearMap.ext
    intro z
    change P (R (A z)) = K₃ (P (R z))
    rw [graph,pass]
  refine ⟨test _ (energyGradient_norm_le I j) (fun z => transverseMask_gradient I L K act z j),
    test _ (chart_norm I hi ω) ?_⟩
  intro x
  rw [chart_apply,chart_apply]
  exact (chartError_masked I L K act ω x).symm

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] GraphTransport.graphInner
open scoped BoundedContinuousFunction
open private cut_rows from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Flux
open private tower_lower from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerSource

open private pair_cut_forms from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPairEntry

variable {m : ℕ} {Q E H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "N" => 2*m+3
local notation "Z" => Space N × Phys
local notation "Sheet" => List (Fin N) → List (Fin 3) → Z → H
local notation "IdH" => ContinuousLinearMap.id ℝ H

private theorem flux_split {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (χ : Cutoff N) (A : X →L[ℝ] X) (G₁ G₂ : Y →L[ℝ] X) (T : Y →L[ℝ] Y)
    (d h : Column N Y) (f : Column N X) :
    A.compLpL 2 volume (cutColumn χ (G₁.compLpL 2 volume (T.compLpL 2 volume d) +
      G₂.compLpL 2 volume h + f)) =
    cutColumn χ (((A.comp G₁).comp T).compLpL 2 volume d + (A.comp G₂).compLpL 2 volume h) +
      A.compLpL 2 volume (cutColumn χ f) := by
  have add (a b : Column N X) : cutColumn χ (a+b) = cutColumn χ a + cutColumn χ b :=
    (tagCutMap χ).map_add _ _
  simp only [add, map_add, cutColumn_compLp, fiber_comp, ContinuousLinearMap.comp_assoc]

/-- The physical product is used unchanged. Retest only after the
ordinary and dual remainders have been identified on that product. -/
theorem m2_receiver_pair_entry (hn : 2 < N)
    (κ ζ c : ℝ) (χ ξ : Cutoff N) (ω : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1)
    (j k : Fin 3) (I : Q →L[ℝ] H) (hi : ‖I‖ ≤ 1)
    (R : E ≃L[ℝ] energyGraph 3 I) {D : ℝ} (hr : ‖R.toContinuousLinearMap‖ ≤ Real.sqrt D)
    (A : E →L[ℝ] E) (P F : Column 3 H →L[ℝ] Column 3 H) (sym : P.toLinearMap.IsSymmetric)
    {Ω : Set (Space N)} (op : IsOpen Ω) (sub : tsupport (⇑χ) ⊆ Ω)
    (B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (u uj uk : Column N (Column 3 Q)) (x y : Z → H)
    {T : Sheet} {C : ℝ} (jet : IsMixedSobolevJet (m+3) 2 T) (cap : mixedJetNormSq T (m+3) 2 ≤ C^2)
    (rad : ∃ t : ℝ × Phys → H, ∀ᵐ z ∂(volume : Measure Z), T [] [] z = t (‖z.1‖,z.2))
    (inj : Function.Injective I) (K : H →L[ℝ] H) (nk : ‖K‖ ≤ 1) (A₂ : E →L[ℝ] E)
    (L : Q →L[ℝ] Q) (act : I.comp L = K.comp I)
    {s : List (Fin N) → ℝ} :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let Q₀ := (energyTransverse I).comp R.toContinuousLinearMap
    let h := cutColumn ξ (topZeroSlices (T [] [j,k]))
    let K₃ := K.compLpL 2 (volume : Measure Phys)
    J.comp A₂ = K₃.comp J →
    ∀ (cmp : J.comp A = P.comp J) (w : energyGraph N J),
      F.compLpL 2 volume (energyValue J w) = m1_box ξ ω x →
      P.compLpL 2 volume (energyValue J w) = m1_box ξ ω (T [] [j,k]) →
      TopZeroHasRows (m+3) (A₂.adjoint.compLpL 2 volume (m1FormTerms Q₀ B₂ Bk Bj
        (cutColumn χ u) (cutColumn χ uj) (cutColumn χ uk))) s →
      ∀ {U : List (Fin N) → Space N → Column 3 H}, IsHilbertSobolevJet 1 U →
      P.compLpL 2 volume (energyValue J w) = jetColumn (U []) →
      (∀ g : Fin 3 → Column N (energyGraph 3 IdH),
        (∀ e, (energyValue (n := 3) IdH).compLpL 2 volume (g e) = cutColumn ξ (topZeroSlices (T [] [e]))) →
        let d := ∑ e, (m1DriftStep IdH ζ e k).compLpL 2 volume (g e)
        M1ModeProduct κ c I R A ω j Ω (energyTransverse J w) U
          (topZeroSlices y) d h B₂ Bk Bj u uj uk) →
      M2ReceiverEntry (m+2) J A P cmp F χ ω x y K₃ A₂
        (m2ReceiverPairCost χ ξ ω j k κ ζ c C) (m1TowerDualCost (m+2) χ ξ ω j k ζ D C s) := by
  intro J Q₀ h K₃ cmp₂ cmp w rf rp forms U xu val law
  have ji : Function.Injective J := (energyValue_injective (m := 3) I inj).comp R.injective
  have kin (e : Fin 3) : ∃ v : Column N (energyGraph 3 IdH),
      TopZeroHasRows (m+3) v (m1KineticCost ξ C) ∧
      (energyValue (n := 3) IdH).compLpL 2 volume v = cutColumn ξ (topZeroSlices (T [] [e])) := by
    exact (m1_kinetic_drift_input ξ e jet cap).elim fun v h => ⟨v,h.1,h.2.1⟩
  choose g hg read using kin
  let d := ∑ e, (m1DriftStep IdH ζ e k).compLpL 2 volume (g e)
  have hd : TopZeroHasRows (m+3) d (m1TowerDrift ξ ζ C k) :=
    topZero_rows_sum (fun e => (m1DriftStep IdH ζ e k).compLpL 2 volume (g e))
      (fun e a => m1DriftCost ζ e k * m1KineticCost ξ C a)
      (fun e => topZero_rows_fiber _ (m1_drift_cost IdH ζ e k) (hg e))
  have tensor := m1_mode_tensor hn κ c I R A P sym ω j Ω y d h B₂ Bk Bj u uj uk
    xu cmp w val (law g read)
  have eq := m1_receiver_box_equation J ji A P cmp sym op χ sub ω w y _ _ tensor
  refine ⟨cutEnergy J χ w,_,_,eq,m1_receiver_box_read J F χ ξ flat ω w x rf,?_,?_⟩
  · simpa only [one_mul] using topZero_rows_fiber K₃ (K.norm_compLpL_le.trans nk)
      (m2_receiver_pair_kinetic hn J A P cmp w κ ζ c χ ξ ω flat j k jet cap rad rp
        (cut_rows (cutDeriv j ω) (tower_lower hd)))
  · have maps := m2_receiver_pair_maps I inj hi R hr A₂ K nk L act ω j cmp₂
    have drift := topZero_rows_fiber _ maps.1 (cut_rows ω hd)
    rw [fiber_comp] at drift
    have chart := topZero_rows_fiber _ maps.2 (x_cut_rows ξ jet [j,k] (by simp) cap)
    have split : A₂.adjoint.compLpL 2 volume (cutColumn χ (m1ModeFlux I R ω j d h B₂ Bk Bj u uj uk)) =
        cutColumn χ (((A₂.adjoint.comp ((energyGradient I j).comp R.toContinuousLinearMap).adjoint).comp
          (tagCutMap ω)).compLpL 2 volume d +
          (A₂.adjoint.comp ((m1ChartTest I ω).comp R.toContinuousLinearMap).adjoint).compLpL 2 volume h) +
        A₂.adjoint.compLpL 2 volume (m1FormTerms Q₀ B₂ Bk Bj (cutColumn χ u) (cutColumn χ uj)
          (cutColumn χ uk)) :=
      (flux_split χ A₂.adjoint ((energyGradient I j).comp R.toContinuousLinearMap).adjoint
        ((m1ChartTest I ω).comp R.toContinuousLinearMap).adjoint (tagCutMap ω) d h
        (m1FormTerms Q₀ B₂ Bk Bj u uj uk)).trans
        (congrArg (fun v => cutColumn χ (((A₂.adjoint.comp ((energyGradient I j).comp
          R.toContinuousLinearMap).adjoint).comp (tagCutMap ω)).compLpL 2 volume d +
          (A₂.adjoint.comp ((m1ChartTest I ω).comp R.toContinuousLinearMap).adjoint).compLpL 2
            volume h) + A₂.adjoint.compLpL 2 volume v) (pair_cut_forms χ Q₀ B₂ Bk Bj u uj uk))
    rw [split]
    exact topZero_rows_add (m1_tower_cut χ (topZero_rows_add drift chart)) forms

end ThermalCrystals.Ground.LiftRegularity
