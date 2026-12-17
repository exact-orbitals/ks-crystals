import ThermalCrystals.Ground.ShortMovingTest
import ThermalCrystals.Ground.ShortMovingLift
import ThermalCrystals.Ground.ShortMovingCompact
import ThermalCrystals.Ground.ShortScalarJet
import ThermalCrystals.Ground.MixedPointValueHolder

/-! Extract the receiver increment before subtracting its Taylor polynomial. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin
open private undo_scalar_gauge from ThermalCrystals.Ground.ShortScalarJet

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- Only the scalar pairing is compact. At each index the test and column
live in that cell's Hilbert space. The scalar gauge is independent of the cell. -/
theorem receiver_limit {s L a D : ℝ} {green : T.TestGreen} {φ : ℕ → ℕ}
    {Ξ : ∀ n, T.TestColumn (φ n)} (b : Fin (2*T.q+1)) (hL : 0 < L) (ha : L < a)
    (lift : T.liftEnergy s L φ)
    (tests : ∀ᶠ n in atTop, ∃ x : Phys → T.TestColumn (φ n),
      (∀ y ∈ ball 0 a, ‖x y‖ ≤ D) ∧
      (∀ y ∈ ball 0 a, ∀ y' ∈ ball 0 a, ‖x y - x y'‖ ≤ D * ‖y-y'‖) ∧
      ∀ z : Chart T.q, ‖z.2‖ < a →
        T.receiverIntegral green (φ n) (Ξ n) b z = inner ℂ (x z.2)
          ((T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
            ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R T.q b ‖z.1‖ z.2))) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ f : Chart T.q → ℂ, ContinuousOn f (closedBall 0 L) ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
        Tendsto (fun n => T.receiverIntegral green (φ (ρ n)) (Ξ (ρ n)) b z) atTop (𝓝 (f z)) := by
  obtain ⟨B,jets⟩ := lift T.q (by omega) b
  obtain ⟨N,late⟩ := eventually_atTop.mp (jets.and tests)
  let ι := fun n : ℕ => n + N
  have ok (n : ℕ) := late (ι n) (Nat.le_add_left _ _)
  choose J hJ using fun n => (ok n).1.2
  choose x bound lip read using fun n => (ok n).2
  obtain ⟨C,hC,est⟩ := moving_lift_bound mixed_pointValue_holder T.q (sq_nonneg B)
  let V := fun n (z : Chart T.q) => mixedPointValue (J n) z.1 z.2
  have cap (n : ℕ) := est _ (J n) (hJ n).1 (hJ n).2.1
  have fit : closedBall (0 : Phys) L ⊆ ball 0 a := closedBall_subset_ball ha
  have hι : StrictMono ι := fun _ _ h => Nat.add_lt_add_right h N
  obtain ⟨χ,hχ,g,cg,conv⟩ := moving_compact (K := fun n => T.TestColumn (φ (ι n))) hL
    (hC.trans (le_max_right D C)) x V
    (fun n y hy => (bound n y (fit hy)).trans (le_max_left _ _))
    (fun n y hy w hw => (lip n y (fit hy) w (fit hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun n z _ => ((cap n).1 z).trans (le_max_right _ _))
    (fun n z _ w _ => ((cap n).2 z w).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  let G := @formGauge T.q (twoHoleKappa Z T.q) (M.charge T.p.1)
  have cG : Continuous G := by unfold G formGauge; fun_prop
  refine ⟨ι ∘ χ,hι.comp hχ,fun z => G z * g z,cG.continuousOn.mul cg,?_⟩
  obtain ⟨_,_,point⟩ := mixed_pointValue.{0} (2*T.q+3) 3 (T.q+3) 2 (by omega) (by norm_num)
  have rep : ∀ᵐ z ∂(volume : Measure (Chart T.q)), ∀ n, z ∈ ball 0 L →
      T.receiverIntegral green (φ (ι n)) (Ξ (ι n)) b z = G z * inner ℂ (x n z.2) (V n z) := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [(hJ n).2.2.2,(point _ (J n) (hJ n).1).2.1] with z hz hp mem
    have hx := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp mem)
    have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem)
    change mixedPointValue (J n) z.1 z.2 = J n [] [] z at hp
    rw [read n z (hy.trans ha)]
    unfold V
    rw [hp,hz (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy)]
    exact undo_scalar_gauge ((innerSL ℂ (x n z.2)).restrictScalars ℝ)
      ((T.seq.ensemble (φ (ι n))).twoHolePhysicalSmoothMask c R (2*s))
      (twoHoleKappa Z T.q) (M.charge T.p.1) ‖z.1‖ ‖z.2‖ _
  filter_upwards [ae_restrict_of_ae rep,ae_restrict_mem measurableSet_ball] with z hz mem
  exact ((conv z (ball_subset_closedBall mem)).const_mul (G z)).congr'
    (Eventually.of_forall fun n => (hz (χ n) mem).symm)

end ThermalCrystals.Ground.CFinalGDRetained
