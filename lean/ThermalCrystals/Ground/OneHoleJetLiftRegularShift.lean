import ThermalCrystals.Ground.OneHoleJetLiftRegularSource

/-! # The scalar shift on the padded third graph

Read the fourth ambient derivative directly from a gradient of the
last available graph. The same estimates will pay the cutoff terms.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def oneHoleRegularMass (B : ℝ) : ℝ := B + Real.sqrt 2 * B

/-- The value and every positive word through length four, with the
same scalar bound. No fourth graph occurs on the right. -/
theorem oneHole_third_graph_columns (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖)
    (v : List (Fin n) → energyGraph n I)
    (read : ∀ a, a.length < 3 → ∀ i, energyValue I (v (i::a)) = energyGradient I i (v a))
    {B : ℝ} (bd : ∀ a, a.length ≤ 3 → ‖v a‖ ≤ B) :
    let J := physicalEnergyJet I v
    let P := fun a => jetColumn (J a)
    IsHilbertSobolevJet 4 J ∧ P [] = energyValue I (v []) ∧
      (∀ i, P [i] = energyGradient I i (v [])) ∧
      (∀ a, a.length < 4 → HasHilbertWeakGradientN (P a) (fun i => P (i::a))) ∧
      ∀ a, a.length ≤ 4 → ‖P a‖ ≤ oneHoleRegularMass B := by
  intro J P
  have e (u : Column n H) : jetColumn (⇑u) = u := by simp [jetColumn,Lp.memLp]
  have jet : IsHilbertSobolevJet 4 J := physicalEnergyJet_sobolev I 3 v read
  have eq (a : List (Fin n)) (ha : a.length ≤ 4) : ⇑(P a) =ᵐ[volume] J a :=
    jetColumn_ae (jet.memLp a ha)
  refine ⟨jet,e _,fun i => e _,?_,?_⟩
  · intro a ha
    exact weakGradient_congr_ae (jet.weak a ha) (eq a ha.le).symm
      (fun i => (eq (i::a) (by simp only [List.length_cons]; omega)).symm)
  · intro a ha
    have pos := (norm_nonneg _).trans (bd [] (by simp))
    unfold oneHoleRegularMass
    cases a with
    | nil =>
      change ‖jetColumn (⇑(energyValue I (v [])))‖ ≤ _
      rw [e]
      have val : ‖energyValue I (v [])‖ ≤ ‖energyTransverse I (v [])‖ := by
        change ‖I.compLpL 2 volume (energyTransverse I (v []))‖ ≤ _
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [I.coeFn_compLpL (energyTransverse I (v []))] with x h
        rw [h]
        exact hI _
      exact val.trans (((energyTransverse I).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (energyTransverse_norm_le I)).trans
          ((bd [] (by simp)).trans (le_add_of_nonneg_right (by positivity)))))
    | cons i a =>
      change ‖jetColumn (⇑(energyGradient I i (v a)))‖ ≤ _
      rw [e]
      have pay := bd a (by simp only [List.length_cons] at ha; omega)
      exact ((energyGradient I i).le_opNorm _).trans
        ((mul_le_mul (energyGradient_norm_le I i) pay (norm_nonneg _) (Real.sqrt_nonneg _)).trans
          (le_add_of_nonneg_left pos))

/-- Scalar part of the regular source. -/
theorem oneHole_regular_shift (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖)
    (v : List (Fin n) → energyGraph n I)
    (read : ∀ a, a.length < 3 → ∀ i, energyValue I (v (i::a)) = energyGradient I i (v a))
    {B D T t : ℝ} (bd : ∀ a, a.length ≤ 3 → ‖v a‖ ≤ B) (ht : |t| ≤ T)
    (φ : Cutoff n) (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D) :
    OneHoleThirdSource (t • cutColumn φ (energyValue I (v []))) (T*(8*D*oneHoleRegularMass B)) := by
  obtain ⟨_,val,_,weak,cost⟩ := oneHole_third_graph_columns I hI v read bd
  have src := oneHole_third_cut φ cap dcap (fun a => jetColumn (physicalEnergyJet I v a))
    (fun a ha => weak a (by omega)) (fun a ha => cost a (by omega))
  have zero : jetColumn (physicalEnergyJet I v []) = energyValue I (v []) := val
  rw [zero] at src
  exact oneHole_third_source_smul src ht

end ThermalCrystals.Ground.LiftRegularity
