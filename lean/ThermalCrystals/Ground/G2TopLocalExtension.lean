import ThermalCrystals.Ground.G2TopMixedCost

/-! # Attach the last X derivatives to G1 before taking a chart cutoff -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground
open DyadicAssembly
open private liftedDrift_word_energy_le_mixedNorm from ThermalCrystals.Ground.TwoHoleLiftedDriftCommutator

namespace G2Top

/-- The joint test supplies the empty receiver word. At order zero the
remaining premise is vacuous. At order two it asks only for the last X
derivatives of the one- and two-letter G1 receiver words on this chart. -/
theorem local_extension {n p q : ℕ} (hq : q ≤ 2)
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {U : Set (Space n × Phys)} {χ : Space n × Phys → ℝ}
    (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U)
    {J : List (Fin n) → List (Fin 3) → Space n × Phys → K}
    {A : ℝ} (hJ : IsMixedSobolevJet p 2 J) (hcost : mixedJetNormSq J p 2 ≤ A)
    {F : Space n × Phys → K} (hbase : ∀ᵐ z ∂volume, z ∈ U → J [] [] z = F z)
    (hjoint : ∀ w : List (Fin n), w.length = p+1 →
      ∃ f : Space n × Phys → K, MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ A ∧
        ∀ φ : Space n × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (-1 : ℝ)^w.length • (∫ z, mixedTestDerivX w φ z • F z) = ∫ z, φ z • f z)
    (hmore : ∀ (w : List (Fin n)), w.length = p → ∀ (i : Fin n) (v : List (Fin 3)),
      0 < v.length → v.length ≤ q →
      ∃ f : Space n × Phys → K, MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ A ∧
        ∀ φ : Space n × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ z, dx i φ z • J w v z) = -∫ z, φ z • f z) :
    ∃ L : List (Fin n) → List (Fin 3) → Space n × Phys → K, L [] [] = J [] [] ∧
      (∀ w v, List.length w ≤ p+1 → List.length v ≤ q →
        MemLp (L w v) 2 volume ∧ (∫ z, ‖L w v z‖^2) ≤ A) ∧
      IsMixedSobolevJet (p+1) q (cutJet χ L) := by
  classical
  have rows (w : List (Fin n)) (i : Fin n) (v : List (Fin 3)) :
      ∃ f : Space n × Phys → K, w.length = p → v.length ≤ q →
        MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ A ∧
        ∀ φ : Space n × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ z, dx i φ z • J w v z) = -∫ z, φ z • f z := by
    by_cases hw : w.length = p
    · by_cases hv : v.length ≤ q
      · cases v with
        | nil =>
          obtain ⟨f,hf,he,ht⟩ := hjoint (i::w) (by simp [hw])
          exact ⟨f,fun _ _ => ⟨hf,he,last_x hJ hw i hbase ht⟩⟩
        | cons j v =>
          obtain ⟨f,hf⟩ := hmore w hw i (j::v) (by simp) hv
          exact ⟨f,fun _ _ => hf⟩
      · exact ⟨0,fun _ h => (hv h).elim⟩
    · exact ⟨0,fun h => (hw h).elim⟩
  choose R hR using rows
  let L := fun (w : List (Fin n)) (v : List (Fin 3)) =>
    if w.length ≤ p then J w v else
      match w with
      | [] => J [] v
      | i::u => R u i v
  have lo (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ p) :
      L w v = J w v := if_pos hw
  have hi (w : List (Fin n)) (v : List (Fin 3)) (i : Fin n) (hw : w.length = p) :
      L (i::w) v = R w i v := by simp [L,hw]
  have bound (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ p+1) (hv : v.length ≤ q) :
      MemLp (L w v) 2 volume ∧ (∫ z, ‖L w v z‖^2) ≤ A := by
    by_cases h : w.length ≤ p
    · rw [lo w v h]
      exact ⟨hJ.memLp w v h (hv.trans hq),
        (liftedDrift_word_energy_le_mixedNorm J w v h (hv.trans hq)).trans hcost⟩
    · cases w with
      | nil => exact (h (Nat.zero_le _)).elim
      | cons i w =>
        have e : w.length = p := by simp only [List.length_cons] at hw h; omega
        rw [hi w v i e]
        exact ⟨(hR w i v e hv).1,(hR w i v e hv).2.1⟩
  refine ⟨L,lo [] [] (Nat.zero_le _),bound,cutJet_mixed hd hc hs
    (fun w v hw hv => (bound w v hw hv).1) ?_ ?_⟩
  · intro w v hw hv i φ hφ hcomp hsupp
    rw [lo w v (Nat.le_of_lt_succ hw)]
    by_cases h : w.length = p
    · rw [hi w v i h]
      exact (hR w i v h hv).2.2 φ hφ hcomp hsupp
    · have hw' : w.length < p := by omega
      rw [lo (i::w) v (Nat.succ_le_of_lt hw')]
      simpa [dx,ite_smul] using
        hJ.weakX w v hw' (hv.trans hq) φ hφ hcomp (EuclideanSpace.single i 1)
  · intro v hv j φ hφ hcomp _
    rw [lo [] v (Nat.zero_le _),lo [] (j::v) (Nat.zero_le _)]
    simpa [dy,ite_smul] using
      hJ.weakY [] v (Nat.zero_le _) (lt_of_lt_of_le hv hq) φ hφ hcomp (EuclideanSpace.single j 1)

end G2Top
end ThermalCrystals.Ground
