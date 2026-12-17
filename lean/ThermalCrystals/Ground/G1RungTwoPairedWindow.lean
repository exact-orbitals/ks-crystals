import ThermalCrystals.Ground.G1RungTwoCommonWindow
import ThermalCrystals.Ground.G1RungTwoJointLogCost
import ThermalCrystals.Ground.G1MixedShellSuccessor

/-! # Transfer the two signed cut contributions to a joint window mass -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground
open ColumnEngine
open private g1_l2_add_mass from ThermalCrystals.Ground.G1MixedShellSuccessor

/-- The two contributions can use independent representatives on each
shell. Both must read the actual receiver-cut row when added. -/
def G1PairedShell {K : Type*} [NormedAddCommGroup K] (k : ℕ) (t ε₀ A B : ℝ)
    (u : ℝ → Phys → K) : Prop :=
  let D := (g1ClosedShell t : Set (PartialWaveSpace k)) ×ˢ (univ : Set Phys)
  let μ := (volume : Measure (PartialWaveSpace k × Phys)).restrict D
  ∃ F G : PartialWaveSpace k × Phys → K,
    MemLp F 2 μ ∧ MemLp G 2 μ ∧
    t ^ (-(2*(k:ℝ)+3)) * (∫ z, ‖F z‖^2 ∂μ) ≤ (A * t^(-ε₀))^2 ∧
    t ^ (-(2*(k:ℝ)+3)) * (∫ z, ‖G z‖^2 ∂μ) ≤ (B * t^(-ε₀))^2 ∧
    ∀ᵐ z ∂μ, u (Real.log ‖z.1‖) z.2 = F z + G z

private theorem g1_paired_mass {K X : Type*} [NormedAddCommGroup K] [MeasurableSpace X]
    {μ : Measure X} {u F G : X → K} {a A B b : ℝ} (ha : 0 ≤ a)
    (hf : MemLp F 2 μ) (hg : MemLp G 2 μ)
    (hA : a * (∫ z, ‖F z‖^2 ∂μ) ≤ (A*b)^2)
    (hB : a * (∫ z, ‖G z‖^2 ∂μ) ≤ (B*b)^2)
    (he : ∀ᵐ z ∂μ, u z = F z + G z) :
    ENNReal.ofReal a * (∫⁻ z, ‖u z‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal (2*(A^2+B^2) * b^2) := by
  have hfg : u =ᵐ[μ] F + G := he
  have hu : MemLp u 2 μ := (hf.add hg).ae_eq hfg.symm
  have hi : Integrable (fun z => ‖u z‖^2) μ := hu.integrable_norm_pow two_ne_zero
  have hn : (∫⁻ z, ‖u z‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (∫ z, ‖u z‖^2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  have hu' : (∫ z, ‖u z‖^2 ∂μ) = ∫ z, ‖F z + G z‖^2 ∂μ :=
    integral_congr_ae (he.mono fun _ h => congrArg (fun x : K => ‖x‖^2) h)
  rw [hn,← ENNReal.ofReal_mul ha,hu']
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (g1_l2_add_mass hf hg) ha).trans ?_
  rw [mul_left_comm a 2, mul_add, mul_assoc 2,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hA.trans_eq (mul_pow _ _ _))
    (hB.trans_eq (mul_pow _ _ _))) (by norm_num)

/-- The dimensional factor comes from radial measure only. The two
squared costs may be fixed before the Hilbert space or the cell. -/
theorem g1_paired_window_transfer (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Type} [NormedAddCommGroup K]
      (u : ℝ → Phys → K), StronglyMeasurable (fun z : ℝ × Phys => u z.1 z.2) →
      ∀ (t ε₀ A B : ℝ), 0 < t → G1PairedShell k t ε₀ A B u →
      (∫⁻ y, ∫⁻ x in Icc (Real.log t - Real.log 2) (Real.log t), ‖u x y‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * (2*(A^2+B^2)) * Real.exp (-2 * ε₀ * Real.log t)) := by
  obtain ⟨D,hD,window⟩ := g1_rungTwo_joint_log_cost_holds k
  refine ⟨D.toReal,ENNReal.toReal_nonneg,?_⟩
  intro K _ u hm t ε₀ A B ht paid
  obtain ⟨F,G,hf,hg,hA,hB,he⟩ := paid
  have h := window (Y := univ) MeasurableSet.univ
    (fun z => ‖u z.1 z.2‖ₑ ^ 2) (hm.eNorm.pow_const 2) t ht
  rw [Measure.restrict_univ] at h
  have hdim : -((2*k+3 : ℕ) : ℝ) = -(2*(k:ℝ)+3) := by push_cast; ring
  rw [hdim,mul_assoc] at h
  have hmass := g1_paired_mass (u := fun z : PartialWaveSpace k × Phys =>
    u (Real.log ‖z.1‖) z.2) (Real.rpow_nonneg ht.le _) hf hg hA hB he
  refine (h.trans (mul_le_mul_right hmass D)).trans_eq ?_
  have hexp : (t^(-ε₀))^2 = Real.exp (-2 * ε₀ * Real.log t) := by
    rw [Real.rpow_def_of_pos ht,pow_two,← Real.exp_add]
    congr 1
    ring
  rw [hexp,mul_assoc D.toReal,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hD.ne]

end ThermalCrystals.Ground
