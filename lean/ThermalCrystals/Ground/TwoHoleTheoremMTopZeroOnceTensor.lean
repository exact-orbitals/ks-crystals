import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedChart

/-! # Extend the once-gated G2 pairing without applying the gate twice -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

theorem tensor_column_map {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (L : V →L[ℝ] W) (φ : Space n → ℝ) (hm : MemLp φ 2 volume) (u : Column n V) :
    (∫ x, φ x • (L.compLpL 2 volume u) x) = L (∫ x, φ x • u x) := by
  simpa only [probe_apply] using probe_fiber L hm u

theorem tensor_column_sub {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (φ : Space n → ℝ) (hc : Continuous φ) (hφ : HasCompactSupport φ) (u v : Column n V) :
    (∫ x, φ x • (u - v : Column n V) x) = (∫ x, φ x • u x) - (∫ x, φ x • v x) := by
  have hf (f : Column n V) : Integrable (fun x => φ x • f x) :=
    ((Lp.memLp f).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hφ
  rw [← integral_sub (hf u) (hf v)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x hx
  change (u - v : Column n V) x = u x - v x at hx
  rw [hx, smul_sub]

/-- The true frozen receiver coefficient on the squared-gate test. The
ambient source already carries one physical gate, so its test carries
exactly one. -/
def ReceiverTopOnceTensor (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n))) (A : F →L[ℝ] F)
    (Ω : Set (Space n)) (w : energyGraph n I) (G : Column n H) : Prop :=
  ∀ (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : F, let z := A (A v)
    inner ℝ (∫ x, φ x • (secondTagFormAction B (energyTransverse I w)) x) z +
      (1 / 2 : ℝ) * ∑ i, inner ℝ
        (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) • energyGradient I i w x) (I z) =
      inner ℝ (∫ x, φ x • G x) (I (A v))

end ThermalCrystals.Ground.LiftRegularity
