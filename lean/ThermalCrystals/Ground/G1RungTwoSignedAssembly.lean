import ThermalCrystals.Ground.G1RungTwoBaseAssembly
import ThermalCrystals.Ground.G1RungTwoJointBudget

/-! # Use the two paid rows with only the bottom receiver jets -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- The bounds precede both the cell and the representative choices.
The plateau reads the original two signed profiles without a new mask.
Only the receiver jets at log order zero are used. -/
theorem g1_rungTwo_signed_assembly (k : ℕ) {R ε₀ ε : ℝ}
    (hR : 0 < R) (hgap : ε₀ < ε) (hε : 0 ≤ ε) (hsub : ε < 1/2)
    {χ : PartialWaveSpace k → ℝ} (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ ball 0 R) (χr : ℝ → ℝ) (hr : ∀ x, χ x = χr ‖x‖)
    {θ : Phys → ℝ} (hdθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    {Y : Set Phys} (hY : MeasurableSet Y) (hsθ : tsupport θ ⊆ Y) (A B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
      [CompleteSpace K] (V W : ℕ → List (Fin 3) → ℝ → Phys → K),
      G1LocalShellCost k R ε₀ A Y V → G1LocalShellCost k R ε₀ B Y W →
      (∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 R),
        IsHilbertSobolevJetOn Y 2 (fun v => V 0 v (Real.log ‖x‖)) ∧
        IsHilbertSobolevJetOn Y 2 (fun v => W 0 v (Real.log ‖x‖))) →
      let U := fun j v x y => g1ReceiverCut θ Y V j v x y + g1ReceiverCut θ Y W j v x y
      (∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys),
        ∀ j < k+1, HasLogShellDerivativeOn (Iio (Real.log (2*R)))
          (fun x => U j v x y) (fun x => U (j+1) v x y)) →
      ∃ J : List (Fin (2*k+3)) → List (Fin 3) → PartialWaveSpace k × Phys → K,
        IsMixedSobolevJet (k+1) 2 J ∧ mixedJetNormSq J (k+1) 2 ≤ M^2 ∧
        (∃ p : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
          J [] [] z = p (‖z.1‖,z.2)) ∧
        (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
          z.1 ∈ ball 0 R → z.2 ∈ Y → χ z.1 = 1 → θ z.2 = 1 →
          J [] [] z = V 0 [] (Real.log ‖z.1‖) z.2 + W 0 [] (Real.log ‖z.1‖) z.2) := by
  obtain ⟨C,hC,assemble⟩ := g1_rungTwo_base_assembly k hR hsub hd hc hs
  obtain ⟨M₀,hM,budget⟩ := g1_rungTwo_joint_budget k hR hgap hε hdθ hcθ hY hsθ A B
  refine ⟨Real.sqrt C * M₀,mul_nonneg (Real.sqrt_nonneg _) hM,?_⟩
  intro K _ _ _ V W hV hW bottom U radial
  obtain ⟨P,E,hm,hE,control,_,he,hl,_⟩ := budget K V W hV hW
  have h0 : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 R),
      IsHilbertSobolevJet 2 (fun v y => U 0 v (Real.log ‖x‖) y) := by
    filter_upwards [bottom] with x hx
    exact (shellRates_global_cutoff_jet hY hx.1 hdθ hcθ hsθ).add
      (shellRates_global_cutoff_jet hY hx.2 hdθ hcθ hsθ)
  have hp := g1_common_receiver_law (k := k) (V := fun _ => P 0) (U := fun _ => U 0)
    hR (hl.mono fun _ h ht _ _ => h ht 0 (Nat.zero_le _)) (fun _ _ => h0) 0 (Nat.zero_le _)
  obtain ⟨jet,bound⟩ := assemble K P E hm control (g1_common_log_law hR he radial) hp
  let J := g1RungTwoSlicedJet k R χ P
  refine ⟨J,jet,?_,?_,?_⟩
  · rw [mul_pow,Real.sq_sqrt hC]
    exact bound.trans (mul_le_mul_of_nonneg_left hE hC)
  · let p (q : ℝ × Phys) := if q.1 < R then χr q.1 • P 0 [] (Real.log q.1) q.2 else 0
    refine ⟨p,.of_forall fun z => ?_⟩
    simp only [J,g1RungTwoSlicedJet,chartCutoffJet_nil,p,hr]
    by_cases hz : z.1 ∈ ball (0 : PartialWaveSpace k) R
    · simp only [indicator_of_mem hz,DyadicAssembly.jet_nil,mem_ball_zero_iff.mp hz,if_true]
    · have hn : ¬ ‖z.1‖ < R := fun h => hz (mem_ball_zero_iff.mpr h)
      simp only [indicator_of_notMem hz,smul_zero,hn,if_false]
  · filter_upwards [hl] with z hz hx hy hx' hy'
    have htop : ‖z.1‖ ≤ 4*R := by linarith only [hR,mem_ball_zero_iff.mp hx]
    have e : P 0 [] (Real.log ‖z.1‖) z.2 = U 0 [] (Real.log ‖z.1‖) z.2 :=
      hz htop 0 (Nat.zero_le _) [] (Nat.zero_le _)
    simp only [J,g1RungTwoSlicedJet,chartCutoffJet_nil,indicator_of_mem hx,
      DyadicAssembly.jet_nil,hx',one_smul,e,U,g1ReceiverCut,hy',indicator_of_mem hy]

end ThermalCrystals.Ground
