import ThermalCrystals.Ground.TwoHoleTailAssemblyProjectedConsumer
import ThermalCrystals.Ground.TwoHoleTailPhysicalJointUniform

/-!
# The two-hole conormal angular tail

Choose the common bound at the last angular degree before selecting
the cell. The physical family and the trace keep their common radius.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport ColumnEngine

private theorem common_plateau_bound (m₀ : ℕ) (ε price Ctrace : ℝ)
    (hp : 0 ≤ price) (ht : 0 ≤ Ctrace) :
    ∃ C : ℝ, 0 ≤ C ∧ Ctrace ≤ C ∧ ∀ k : ℕ, k ≤ m₀ + 1 →
      price ≤ C^2 ∧ (4 * 2^(2 * angularExponent k ε)) * price ≤ C^2 := by
  let shell := fun k : ℕ => (4 * (2 : ℝ)^(2 * angularExponent k ε)) * price
  let B := max price (shell (m₀+1))
  let C := max Ctrace (Real.sqrt B)
  have hB : 0 ≤ B := hp.trans (le_max_left _ _)
  have hc : Ctrace ≤ C := le_max_left _ _
  have hsq : B ≤ C^2 := by
    calc
      B = (Real.sqrt B)^2 := (Real.sq_sqrt hB).symm
      _ ≤ C^2 := pow_le_pow_left₀ (Real.sqrt_nonneg B) (le_max_right _ _) 2
  refine ⟨C, ht.trans hc, hc, ?_⟩
  intro k hk
  have hcast : (k : ℝ) ≤ ((m₀+1 : ℕ) : ℝ) := Nat.cast_le.mpr hk
  have ha : 2 * angularExponent k ε ≤ 2 * angularExponent (m₀+1) ε := by
    unfold angularExponent
    linarith only [hcast]
  have hpow := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) ha
  have hshell : shell k ≤ shell (m₀+1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 4 by norm_num)) hp
  exact ⟨(le_max_left _ _).trans hsq, hshell.trans ((le_max_right _ _).trans hsq)⟩

private theorem enlarge_plateau_trace {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Ft : Phys × Phys → K} {r s γ Ctrace C : ℝ}
    (trace : TailPlateauT3 Ft r s γ Ctrace) (ht : 0 ≤ Ctrace) (hc : Ctrace ≤ C) :
    TailPlateauT3 Ft r s γ C := by
  obtain ⟨J, jet, bound⟩ := trace
  refine ⟨J, jet, ?_⟩
  filter_upwards [bound] with ρ hρ
  refine ⟨hρ.1, hρ.2.trans ?_⟩
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hc 2) (sq_nonneg _)

/-- The projected family supplies the exact statement-scale form and
the gauged root on the same late cells as the ungauged trace. -/
theorem twoHole_conormal_tail_2B_holds : twoHole_conormal_tail_2B_statement := by
  apply twoHole_conormal_tail_2B_of_plateau_exports
  intro Λ M c p_R r₀ s₀ centre m₀ j₀ qmax ε hq hε he
  obtain ⟨δ₀, pos, select⟩ :=
    GroundCell.physical_joint_uniform M c p_R centre m₀ j₀ hq hε he
  refine ⟨δ₀, pos, ?_⟩
  intro δ hd narrow
  obtain ⟨r, hr, rx, sy, ρ₀, hρ₀, r_obs, obs, profiles⟩ := select δ hd narrow
  refine ⟨r, hr, rx, r, hr, sy, ρ₀, hρ₀, r_obs, obs, ?_⟩
  intro η ρ hη hρ
  obtain ⟨Cs, cs, L, price, hp, Ctrace, ht, cells⟩ := profiles η hη hρ
  obtain ⟨C, hC, hc, cap⟩ := common_plateau_bound m₀ ε price Ctrace hp ht
  refine ⟨Cs, cs, L, C, hC, ?_⟩
  intro l late hl Γ hn
  obtain ⟨green, Qs, paid, trace⟩ := cells l late hl Γ hn
  refine ⟨green, Qs, ?_, enlarge_plateau_trace trace ht hc⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let R := crystalNucleus M p_R
  let root := fun (k i : ℕ) (p q : ℝ) (z : Phys × Phys) =>
    Γ.twoHoleDepthSmoothMask c R δ i
      (Γ.twoHoleWeightMul η c R (centreCharge M c) (M.charge p_R.1) (r_obs+ρ) p q
        (Γ.twoHoleGaugedAngularTail hn c R (M.charge p_R.1) k z))
  change PhysicalJointOutput Qs.evaluation root m₀ j₀ qmax ε r r price at paid
  unfold PhysicalJointOutput PhysicalJointSlots at paid
  exact tailPlateauT12_of_projected_family Qs.evaluation root m₀ j₀ qmax ε r r price C
    hε he cap paid

end ThermalCrystals.Ground
