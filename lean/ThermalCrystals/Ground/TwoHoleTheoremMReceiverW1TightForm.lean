import ThermalCrystals.Ground.MixedJetWord
import ThermalCrystals.Ground.TwoHoleLiftedDriftCommutator
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRows

/-! # Reflect the local weak rows through the physical form evaluation -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.M1Tight
open LiftRegularity
open private liftedDrift_norm_toLp_sq from ThermalCrystals.Ground.TwoHoleLiftedDriftCommutator

variable {n p : ℕ} {K Q : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
local notation "P" => Space n × Phys
local notation "Jet" H:max => List (Fin n) → List (Fin 3) → P → H

private theorem alongX {O : Set P} {f : P → K} {g : Fin n → P → K}
    (h : HasMixedWeakGradientX f g) (i : Fin n) : edge O f (g i) (ex i) := by
  intro φ hs hc _
  simpa [ex,EuclideanSpace.single,PiLp.single_apply,ite_smul,Finset.sum_ite_eq'] using
    h φ hs hc (EuclideanSpace.single i 1)

private theorem alongY {O : Set P} {f : P → K} {g : Fin 3 → P → K}
    (h : HasMixedWeakGradientY f g) (i : Fin 3) : edge O f (g i) (ey i) := by
  intro φ hs hc _
  simpa [ey,EuclideanSpace.single,PiLp.single_apply,ite_smul,Finset.sum_ite_eq'] using
    h φ hs hc (EuclideanSpace.single i 1)

private theorem transfer {O : Set P} (ho : MeasurableSet O)
    {f g : P → K} (e : f =ᵐ[volume.restrict O] g)
    {φ : P → ℝ} (sub : tsupport φ ⊆ O) :
    (∫ z, φ z • f z) = ∫ z, φ z • g z := by
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' ho).mp e] with z h
  by_cases a : z ∈ tsupport φ
  · rw [h (sub a)]
  · rw [image_eq_zero_of_notMem_tsupport a,zero_smul,zero_smul]

private theorem reflect_edge (I : Q →L[ℝ] K) (inj : Function.Injective I)
    {O : Set P} (ho : MeasurableSet O) {f g : P → Q} {u v : P → K}
    (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (ef : (fun z => I (f z)) =ᵐ[volume.restrict O] u)
    (eg : (fun z => I (g z)) =ᵐ[volume.restrict O] v)
    {a : P} (law : edge O u v a) : edge O f g a := by
  intro φ hs hc sub
  have sd := (tsupport_fderiv_apply_subset (f := φ) ℝ a).trans sub
  have left := (mf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ((hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := a))) (hc.fderiv_apply ℝ a)
  have right := (mg.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hs.continuous hc
  apply inj
  rw [map_neg,← I.integral_comp_comm left,← I.integral_comp_comm right]
  simp only [map_smul]
  exact (transfer ho ef sd).trans ((law φ hs hc sub).trans (congrArg Neg.neg (transfer ho eg sub).symm))

end ThermalCrystals.Ground.M1Tight
