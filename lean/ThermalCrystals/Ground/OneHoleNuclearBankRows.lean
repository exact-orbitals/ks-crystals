import ThermalCrystals.Ground.OneHoleNuclearGateModes
import ThermalCrystals.WeightedShellAnchorKinetic

/-! # The source, lower-bound shift and donor kinetic rows

A single estimate works for each sliced residual and for the original
column. It also applies to the differentiated donor, for which the
one-electron cost is retained. No derivative of the residual is needed.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate GateKinetic Transport

variable {S : Lattice} {n : ℕ} {r₀ b : ℝ}

private theorem shell_mass (y : Phys) (hr₀ : 0 < r₀) (fit : ChartFits S (2*r₀))
    (hb : 0 < b) (wide : 2*r₀ ≤ b) (big : 2*b < greenInjectivityRadius S)
    (j : ℕ) (u : FermionSpace S n) :
    let θ := oneHoleNuclear_original_profile S hr₀ y fit
    let χ := physicalCountProfile S y hb
    let v := physicalShell S n χ.val j u
    (∫ q, (∑ i, θ.val (q i).1 ^ 2) * ‖v.val q‖^2 ∂fermionConfigMeasure S n) ≤
      weightedShellCap j * ‖u.val‖^2 := by
  intro θ χ v
  have nn := zero_le_one.trans (weightedShellCap_one_le j)
  rw [← TaggedHessian.squared_norm_integral, ← integral_const_mul]
  refine integral_mono_ae (tagSum_integrable θ.val v.val)
    ((Lp.memLp u.val).norm.integrable_sq.const_mul _) ?_
  filter_upwards [shell_sq_ae χ.val j u] with q hq
  let m := ∑ i, χ.val (q i).1
  change ‖v.val q‖^2 = shellGate j m ^ 2 * ‖u.val q‖^2 at hq
  rw [hq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hp : padded j m
  · have hs : (∑ i, θ.val (q i).1 ^ 2) ≤ m := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : (q i).1 ∈ radialCoreBall S y (2*r₀)
      · have hχ : χ.val (q i).1 = 1 := countProfile_plateau S y hb big _
          (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith : 2*r₀ ≤ 2*(b/2))) h)
        rw [hχ]
        exact (sq_le_one_iff₀ (s3aNuclearCutoff_nonneg S hr₀ y _)).mpr
          (s3aNuclearCutoff_le_one S hr₀ y _)
      · have hz : θ.val (q i).1 = 0 := s3aNuclearCutoff_eq_zero_of_notMem S hr₀ y h
        rw [hz,zero_pow (by decide : 2 ≠ 0)]
        exact (countProfile_le_window S y hb big _).1.1
    exact (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (gate_sq_le_one j m)).trans (hs.trans
        ((le_add_of_nonneg_left zero_le_one).trans hp.2))
  · rw [shellGate_off hp,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact nn

/-- Use with the masked trace for the donor and shift, and with the
residual column for the source. The same physical shell acts on both. -/
theorem oneHoleNuclear_bank_rows (hn : 1 ≤ n) (y : Phys)
    (hr₀ : 0 < r₀) (fit : ChartFits S (2*r₀)) (hb : 0 < b)
    (wide : 2*r₀ ≤ b) (big : 2*b < greenInjectivityRadius S)
    (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S)) {D : ℝ} (hg : ∀ s, ‖g s‖^2 ≤ D)
    (j : ℕ) (z : ColumnSpace S n) (hf : ∀ r σ, columnSlice z r σ ∈ FermionSpace S n)
    (I : Finset (Fin 2 × (Fin 3 → ℤ))) :
    let θ := oneHoleNuclear_original_profile S hr₀ y fit
    let χ := physicalCountProfile S y hb
    (∑' r : ℕ, ∑ σ : Fin 2, ENNReal.ofReal (oneHoleNuclear_replacement_row θ.val g
      (physicalShell S n χ.val j ⟨columnSlice z r σ,hf r σ⟩) I)) ≤
      ENNReal.ofReal (D * weightedShellCap j * ‖z‖^2) := by
  intro θ χ
  have hD := (sq_nonneg _).trans (hg 0)
  have hs := hasSum_norm_sq_columnSlice z
  rw [ENNReal.ofReal_mul (mul_nonneg hD (zero_le_one.trans (weightedShellCap_one_le j))),
    ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hs.summable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  let u : FermionSpace S n := ⟨columnSlice z r σ,hf r σ⟩
  rw [← ENNReal.ofReal_mul (mul_nonneg hD (zero_le_one.trans (weightedShellCap_one_le j))),
    mul_assoc]
  exact ENNReal.ofReal_le_ofReal ((oneHoleNuclear_replacement_le hn θ.val g hg
    (physicalShell S n χ.val j u) I).trans (mul_le_mul_of_nonneg_left
      (shell_mass y hr₀ fit hb wide big j u) hD))

/-- For J = 8·2^j the differentiated donor costs at most a cubic,
including the single tag factor in the previous estimate. -/
theorem oneHoleNuclear_donor_cubic {A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    A * ((8*2^j : ℕ) : ℝ)^(4/3 : ℝ) * weightedShellCap j ≤
      4*A * weightedShellCap j^3 := by
  have h := weightedShellCap_one_le j
  have e : ((8*2^j : ℕ) : ℝ) = 2 * weightedShellCap j := by
    unfold weightedShellCap
    push_cast
    ring
  rw [e]
  have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * weightedShellCap j)
    (by norm_num : (4/3 : ℝ) ≤ 2)
  rw [Real.rpow_two] at hp
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA)
    (zero_le_one.trans h)).trans_eq (by ring)

end ThermalCrystals.Ground
