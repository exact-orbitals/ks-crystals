import ThermalCrystals.Ground.G2TopLocalExtension
import ThermalCrystals.Ground.TwoHoleShellRatesRadialCutoff
import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-! # The same chart cutoff gives the global mixed jet and its axis trace -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

universe u

namespace ThermalCrystals.Ground
open DyadicAssembly

namespace G2Top

private theorem half_chart (n : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ χ : Space n × Phys → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ball (0 : Space n) r ×ˢ ball (0 : Phys) s ∧
      (∃ c : ℝ × Phys → ℝ, ∀ z, χ z = c (‖z.1‖,z.2)) ∧
      ∀ z : Space n × Phys, z.1 ∈ ball 0 (r/2) → z.2 ∈ ball 0 (s/2) → χ z = 1 := by
  have hr' : 0 < r/2 := by linarith
  have hr'' : r/2 < 3*r/4 := by linarith
  have hs' : 0 < s/2 := by linarith
  have hs'' : s/2 < 3*s/4 := by linarith
  let α : Space n → ℝ := ShellRates.radialCutoff hr' hr''
  let β : Phys → ℝ := ShellRates.radialCutoff hs' hs''
  let χ := fun z : Space n × Phys => α z.1 * β z.2
  have ht : tsupport χ ⊆ closedBall (0 : Space n) (3*r/4) ×ˢ closedBall (0 : Phys) (3*s/4) := by
    apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
    intro z hz
    have ha : α z.1 ≠ 0 := fun h => hz (by simp [χ,h])
    have hb : β z.2 ≠ 0 := fun h => hz (by simp [χ,h])
    exact ⟨ShellRates.radialCutoff_tsupport hr' hr'' (subset_closure (show z.1 ∈ Function.support α from ha)),
      ShellRates.radialCutoff_tsupport hs' hs'' (subset_closure (show z.2 ∈ Function.support β from hb))⟩
  refine ⟨χ,((ShellRates.radialCutoff_contDiff (n := n) hr' hr'').comp contDiff_fst).mul
    ((ShellRates.radialCutoff_contDiff (n := 3) hs' hs'').comp contDiff_snd),
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
      (isClosed_tsupport _) ht,?_,⟨fun t => ShellRates.radialBump hr' hr'' (t.1^2) * β t.2,fun _ => rfl⟩,?_⟩
  · intro z hz
    exact ⟨closedBall_subset_ball (show 3*r/4 < r by linarith) (ht hz).1,
      closedBall_subset_ball (show 3*s/4 < s by linarith) (ht hz).2⟩
  · intro z hx hy
    unfold χ α β
    rw [ShellRates.radialCutoff_eq_one hr' hr'' (mem_ball_zero_iff.mp hx).le,
      ShellRates.radialCutoff_eq_one hs' hs'' (mem_ball_zero_iff.mp hy).le,one_mul]

/-- The trace budget is chosen before the value space. For q = 0 this
requires only the joint test. For q = 2 it uses the two extra last-X rows. -/
theorem cutoff_trace (k q : ℕ) (hq : q ≤ 2) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (J : List (Fin (2*k+3)) → List (Fin 3) → PartialWaveSpace k × Phys → K)
      (F : PartialWaveSpace k × Phys → K) (A : ℝ),
      IsMixedSobolevJet (k+1) 2 J → mixedJetNormSq J (k+1) 2 ≤ A →
      (∃ P : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
        J [] [] z = P (‖z.1‖,z.2)) →
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
        J [] [] z = F z) →
      (∀ w : List (Fin (2*k+3)), w.length = k+2 →
        ∃ f : PartialWaveSpace k × Phys → K, MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ A ∧
          ∀ φ : PartialWaveSpace k × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ ball (0 : PartialWaveSpace k) r ×ˢ ball (0 : Phys) s →
            (-1 : ℝ)^w.length • (∫ z, mixedTestDerivX w φ z • F z) = ∫ z, φ z • f z) →
      (∀ w : List (Fin (2*k+3)), w.length = k+1 → ∀ (i : Fin (2*k+3)) (v : List (Fin 3)),
        0 < v.length → v.length ≤ q →
        ∃ f : PartialWaveSpace k × Phys → K, MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ A ∧
          ∀ φ : PartialWaveSpace k × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ ball (0 : PartialWaveSpace k) r ×ˢ ball (0 : Phys) s →
            (∫ z, dx i φ z • J w v z) = -∫ z, φ z • f z) →
      ∃ G : List (Fin (2*k+3)) → List (Fin 3) → PartialWaveSpace k × Phys → K,
        IsMixedSobolevJet (k+2) q G ∧ mixedJetNormSq G (k+2) q ≤ C*A ∧
        (∃ P : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
          G [] [] z = P (‖z.1‖,z.2)) ∧
        (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), z.1 ∈ ball 0 (r/2) → z.2 ∈ ball 0 (s/2) →
          G [] [] z = F z) ∧
        IsHilbertSobolevJet q (fun v => ⇑(mixedTrace G v 0)) ∧
        hilbertJetNormSq (fun v => ⇑(mixedTrace G v 0)) q ≤ C*A := by
  obtain ⟨χ,hd,hc,hu,⟨c,hc'⟩,hone⟩ := half_chart (2*k+3) hr hs
  obtain ⟨B,hB,cost⟩ := cutJet_cost.{u} (k+2) q hd hc
  obtain ⟨T,hT,trace⟩ := mixed_trace.{u} (2*k+3) 3 (k+2) q (by omega)
  refine ⟨max B (T*B),hB.trans (le_max_left _ _),?_⟩
  intro K _ _ _ _ _ J F A hJ hA hp hbase hjoint hmore
  have ha := (mixedJetNormSq_nonneg J _ _).trans hA
  have hb : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
      z ∈ ball (0 : PartialWaveSpace k) r ×ˢ ball (0 : Phys) s → J [] [] z = F z := by
    filter_upwards [hbase] with z hz h
    exact hz h.1 h.2
  obtain ⟨L,hL,he,hG⟩ := local_extension hq hd hc hu hJ hA hb hjoint hmore
  have hnorm := cost K L A ha he
  obtain ⟨ht,ht'⟩ := (trace K (cutJet χ L) hG).2 0
  refine ⟨cutJet χ L,hG,hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha),?_,?_,ht,?_⟩
  · obtain ⟨P,hP⟩ := hp
    refine ⟨fun t => c t • P t,?_⟩
    filter_upwards [hP] with z hz
    rw [cutJet_nil,hL,hz,hc']
  · filter_upwards [hbase] with z hz hx hy
    rw [cutJet_nil,hL,hone z hx hy,one_smul]
    exact hz (ball_subset_ball (by linarith : r/2 ≤ r) hx)
      (ball_subset_ball (by linarith : s/2 ≤ s) hy)
  · refine (ht'.trans (mul_le_mul_of_nonneg_left hnorm hT)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ha

end G2Top
end ThermalCrystals.Ground
