module

public import ThermalCrystals.TaggedHessianHeatKinetic

/-! # The commutator with the shells of the count

Each shell of the count is a smooth function `G_j` of the smoothed count `c = ∑ᵢ χ(xᵢ)`. The
commutator of the kinetic energy with `G_j` contains the first derivative `G_j'(c) ∇χ(xᵢ)` and the
second derivatives `G_j''(c) |∇χ(xᵢ)|² + G_j'(c) Δχ(xᵢ)`. With `n_W` the number of electrons in
the support `W` of `χ`, its square is at most a constant times `n_W² |u|² + n_W ∑_{xᵢ ∈ W}
|∇ᵢu|²`. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Classical
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-! ### The commutator at one configuration -/

theorem indicator_sum_filter {n : ℕ} (W : Set Cell) (q : SectorConfig n) (f : Fin n × Fin 3 → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin 3 => (q p.1).1 ∈ W), f p =
      ∑ i, ∑ a, W.indicator 1 (q i).1 * f (i, a) := by
  classical
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (q i).1 ∈ W
  · simp [h]
  · simp [h]

theorem indicator_sum_three {n : ℕ} (W : Set Cell) (q : SectorConfig n) (c : ℝ) :
    ∑ i, ∑ _a : Fin 3, W.indicator 1 (q i).1 * c = 3 * c * ∑ i, W.indicator (1 : Cell → ℝ) (q i).1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- The square of the commutator at one configuration, in terms of the number of electrons in the
support `W` of the function `χ`. -/
theorem cutoff_point {n : ℕ} (W : Set Cell) (q : SectorConfig n) (d dd : Fin n → Fin 3 → ℝ) {B : ℝ}
    (hd : ∀ i a, |d i a| ≤ B ∧ |dd i a| ≤ B) (out : ∀ i a, (q i).1 ∉ W → d i a = 0 ∧ dd i a = 0)
    (s s₂ : ℝ) (uq : ℂ) (w : Fin n → Fin 3 → ℂ) :
    ‖(-(1/2:ℂ)) * ∑ i, ∑ a, ((((s₂ * d i a * d i a + s * dd i a : ℝ)) : ℂ) * uq +
        2 * ((s * d i a : ℝ) : ℂ) * w i a)‖^2 ≤
      (1/2) * (3 * (∑ i, W.indicator 1 (q i).1) * (|s₂| * B^2 + |s| * B))^2 * ‖uq‖^2 +
      2 * s^2 * (3 * B^2 * ∑ i, W.indicator 1 (q i).1) *
        (∑ i, ∑ a, W.indicator 1 (q i).1 * ‖w i a‖^2) := by
  classical
  have h := count_cutoff_cost (Finset.univ.filter fun p : Fin n × Fin 3 => (q p.1).1 ∈ W)
    (fun p => d p.1 p.2) (fun p => dd p.1 p.2) s s₂ uq (fun p => w p.1 p.2)
    (fun p hp => (out p.1 p.2 (by simpa using hp)).1)
  dsimp only at h
  have eL : (∑ i, ∑ a, ((((s₂ * d i a * d i a + s * dd i a : ℝ)) : ℂ) * uq +
        2 * ((s * d i a : ℝ) : ℂ) * w i a)) =
      ∑ p : Fin n × Fin 3, ((((s₂ * d p.1 p.2 * d p.1 p.2 + s * dd p.1 p.2 : ℝ)) : ℂ) * uq +
        2 * (s:ℂ) * (d p.1 p.2 : ℂ) * w p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    push_cast; ring
  rw [eL]
  refine h.trans ?_
  have ind0 (i : Fin n) : 0 ≤ W.indicator (1 : Cell → ℝ) (q i).1 :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have scal : |∑ p : Fin n × Fin 3, (s₂ * d p.1 p.2 * d p.1 p.2 + s * dd p.1 p.2)| ≤
      3 * (∑ i, W.indicator 1 (q i).1) * (|s₂| * B^2 + |s| * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fintype.sum_prod_type]
    calc ∑ i, ∑ a, |s₂ * d (i, a).1 (i, a).2 * d (i, a).1 (i, a).2 + s * dd (i, a).1 (i, a).2|
        ≤ ∑ i, ∑ _a : Fin 3, W.indicator 1 (q i).1 * (|s₂| * B^2 + |s| * B) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
          by_cases hw : (q i).1 ∈ W
          · rw [Set.indicator_of_mem hw, Pi.one_apply, one_mul]
            have h1 := (hd i a).1
            have h2 := (hd i a).2
            calc |s₂ * d i a * d i a + s * dd i a| ≤ |s₂| * |d i a|^2 + |s| * |dd i a| := by
                  refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul, abs_mul]; ring
              _ ≤ |s₂| * B^2 + |s| * B := by gcongr
          · obtain ⟨z1, z2⟩ := out i a hw
            rw [z1, z2, Set.indicator_of_notMem hw]; simp
      _ = _ := by rw [indicator_sum_three]; ring
  have scal2 : (∑ p : Fin n × Fin 3, (s₂ * d p.1 p.2 * d p.1 p.2 + s * dd p.1 p.2))^2 ≤
      (3 * (∑ i, W.indicator 1 (q i).1) * (|s₂| * B^2 + |s| * B))^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) scal 2
  have dsum : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin 3 => (q p.1).1 ∈ W), d p.1 p.2 ^ 2 ≤
      3 * B^2 * ∑ i, W.indicator 1 (q i).1 := by
    rw [indicator_sum_filter W q (fun p => d p.1 p.2 ^ 2)]
    calc ∑ i, ∑ a, W.indicator 1 (q i).1 * d (i, a).1 (i, a).2 ^ 2
        ≤ ∑ i, ∑ _a : Fin 3, W.indicator 1 (q i).1 * B^2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left ?_ (ind0 i)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i a).1 2
      _ = _ := indicator_sum_three W q _
  rw [indicator_sum_filter W q (fun p => ‖w p.1 p.2‖^2)]
  have hw0 : 0 ≤ ∑ i, ∑ a, W.indicator 1 (q i).1 * ‖w (i, a).1 (i, a).2‖^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => mul_nonneg (ind0 i) (sq_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scal2 (by norm_num)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dsum (by positivity)) hw0)

/-! ### Derivatives of the shells -/

section Column
variable {S : Lattice} {n : ℕ}

theorem cutoff_jet_d (χ : WeightedDerivatives.Profile S) (j : ℕ) (i : Fin n) (a : Fin 3) (q : SectorConfig n) :
    (scalarJet (profileCountJet (N := n) χ) (shellCutoff_smooth j)).d i a q =
      deriv (shellCutoff j) (∑ m, χ.val (q m).1) * χ.d a (q i).1 := by
  rw [← profileCount_value]; rfl

theorem cutoff_jet_dd (χ : WeightedDerivatives.Profile S) (j : ℕ) (i : Fin n) (a : Fin 3) (q : SectorConfig n) :
    (scalarJet (profileCountJet (N := n) χ) (shellCutoff_smooth j)).dd i a q =
      deriv (deriv (shellCutoff j)) (∑ m, χ.val (q m).1) * χ.d a (q i).1 * χ.d a (q i).1 +
        deriv (shellCutoff j) (∑ m, χ.val (q m).1) * χ.dd a (q i).1 := by
  rw [← profileCount_value]; rfl

end Column

theorem cutoff_error_val {S : Lattice} {n : ℕ} (χ : WeightedDerivatives.Profile S) (j : ℕ) (u : FermionSpace S n)
    (hu : sectorMemH2 S u.val) :
    (fermionKin S (countShell S n χ.val j u)
        (countMultiplier_graph S χ (shellCutoff j) (shellCutoff_smooth j) u hu).choose -
      countShell S n χ.val j (fermionKin S u hu)).val =
    correction S (scalarJet (profileCountJet (N := n) χ) (shellCutoff_smooth j)) u.val := by
  have h := (countMultiplier_graph S χ (shellCutoff j) (shellCutoff_smooth j) u hu).choose_spec
  rw [Submodule.coe_sub, sub_eq_iff_eq_add']
  exact h

end ThermalCrystals.Interacting
