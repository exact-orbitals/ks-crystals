import ThermalCrystals.Ground.DyadicAssembly
import Mathlib.Geometry.Manifold.PartitionOfUnity
import ThermalCrystals.Ground.LogShellRadialNorm

/-! # Cartesian dyadic assembly from unweighted log-shell L² bounds -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Ground.DyadicAssembly

/-- The closed physical dyadic shell expressed in the variable s = log r. -/
def dyadicLogInterval (R : ℝ) (m : ℕ) : Set ℝ :=
  Icc (Real.log (dyadicShellRadius R (m+1))) (Real.log (dyadicShellRadius R m))

theorem log_shell_upper {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) (m : ℕ)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : Space n in dyadicShell n R m, F (Real.log ‖x‖)) ≤
      (volume : Measure (Space n)).toSphere univ *
      (ENNReal.ofReal ((dyadicShellRadius R m)^n) * ∫⁻ s in dyadicLogInterval R m, F s) := by
  cases n with
  | zero => omega
  | succ d =>
    have le := (log_radial_shell_bounds d (Real.log (dyadicShellRadius R (m+1)))
      (Real.log (dyadicShellRadius R m)) F hF).2
    have sets : (fun x : Space (d+1) => ‖x‖) ⁻¹' Icc (dyadicShellRadius R (m+1)) (dyadicShellRadius R m) = dyadicShell (d+1) R m := by ext; rfl
    simpa only [Real.exp_nat_mul,Real.exp_log (dyadicShellRadius_pos hR m),
      Real.exp_log (dyadicShellRadius_pos hR (m+1)),dyadicLogInterval,sets] using le

/-- Null sets of log radius remain null on the physical annulus. This allows the log
profiles to be arbitrary representatives of local L² classes, including in dimension one. -/
theorem logNorm_quasiMeasurePreserving_shell {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) (m : ℕ) :
    QuasiMeasurePreserving (fun x : Space n => Real.log ‖x‖) (volume.restrict (dyadicShell n R m))
      (volume.restrict (dyadicLogInterval R m)) := by
  have meas : Measurable (fun x : Space n => Real.log ‖x‖) := Real.measurable_log.comp continuous_norm.measurable
  refine ⟨meas.aemeasurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hnull
  have le := log_shell_upper hn hR m (s.indicator (fun _ => (1:ℝ≥0∞))) (measurable_const.indicator hs)
  rw [lintegral_indicator_const hs,hnull,mul_zero,mul_zero,mul_zero,
    lintegral_indicator_const_comp meas hs,one_mul] at le
  rw [Measure.map_apply meas hs]
  exact le_antisymm le zero_le

variable {H : Type*} [NormedAddCommGroup H]

/-- The physical shell rate gains precisely n powers of the radius relative to its
unweighted log-coordinate rate. Local a.e. strong measurability suffices. -/
theorem shellBound_of_unweighted_log_rate {n : ℕ} (hn : 0 < n) {R γ : ℝ} (hR : 0 < R)
    {u : ℝ → H} (hu : ∀ m, AEStronglyMeasurable u (volume.restrict (dyadicLogInterval R m)))
    {C : ℝ} (hC : 0 ≤ C) (bound : ∀ m, ∫⁻ s in dyadicLogInterval R m, ‖u s‖ₑ^2 ≤
      ENNReal.ofReal (C*(dyadicShellRadius R m)^(2*γ))) :
    ShellBound R ((n:ℝ)+2*γ) (fun x : Space n => u (Real.log ‖x‖)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let σ := (volume : Measure (Space n)).toSphere
  let S := σ.real univ
  have hS : 0 ≤ S := measureReal_nonneg
  have qm := logNorm_quasiMeasurePreserving_shell hn hR
  constructor
  · let U := ⋃ m, dyadicShell n R m
    have union : AEStronglyMeasurable (fun x : Space n => u (Real.log ‖x‖)) (volume.restrict U) :=
      aestronglyMeasurable_iUnion_iff.mpr fun m => (hu m).comp_quasiMeasurePreserving (qm m)
    have pt : AEStronglyMeasurable (fun x : Space n => u (Real.log ‖x‖)) (volume.restrict {0}) := by simp
    have sub : closedBall (0 : Space n) R ⊆ U ∪ {0} := fun x hx => by
      by_cases hz : x = 0
      · exact Or.inr hz
      · exact Or.inl (mem_iUnion_dyadicShell hz (mem_closedBall_zero_iff.mp hx))
    exact (aestronglyMeasurable_union_iff.mpr ⟨union,pt⟩).mono_measure (Measure.restrict_mono sub le_rfl)
  · refine ⟨S*C,mul_nonneg hS hC,fun m => ?_⟩
    let t := dyadicShellRadius R m
    have ht : 0 < t := dyadicShellRadius_pos hR m
    let v := (hu m).mk u
    have vB : Measurable (fun s => ‖v s‖ₑ^2) := ((hu m).stronglyMeasurable_mk.eNorm).pow_const 2
    have ev : u =ᵐ[volume.restrict (dyadicLogInterval R m)] v := (hu m).ae_eq_mk
    have eqlog : (∫⁻ s in dyadicLogInterval R m, ‖v s‖ₑ^2) = ∫⁻ s in dyadicLogInterval R m, ‖u s‖ₑ^2 :=
      lintegral_congr_ae (ev.symm.mono (fun _ e => congrArg (fun z : H => ‖z‖ₑ^2) e))
    have eqphys : (∫⁻ x in dyadicShell n R m, ‖u (Real.log ‖x‖)‖ₑ^2) =
        ∫⁻ x in dyadicShell n R m, ‖v (Real.log ‖x‖)‖ₑ^2 :=
      lintegral_congr_ae (((qm m).ae_eq_comp ev).mono (fun _ e => congrArg (fun z : H => ‖z‖ₑ^2) e))
    rw [eqphys]
    have le := log_shell_upper hn hR m (fun s => ‖v s‖ₑ^2) vB
    rw [eqlog] at le
    refine le.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound m) zero_le) zero_le).trans_eq ?_)
    change σ univ * (ENNReal.ofReal (t^n)*ENNReal.ofReal (C*t^(2*γ))) = ENNReal.ofReal (S*C*t^((n:ℝ)+2*γ))
    rw [← ofReal_measureReal (measure_ne_top σ univ),← ENNReal.ofReal_mul (pow_nonneg ht.le _),
      ← ENNReal.ofReal_mul hS,Real.rpow_add ht,Real.rpow_natCast]
    congr 1
    ring

variable [NormedSpace ℝ H] [CompleteSpace H]

end ThermalCrystals.Ground.DyadicAssembly
