import ThermalCrystals.Ground.TheoremJBSourcePairBound
import ThermalCrystals.Ground.TheoremJBSourceVolume
import ThermalCrystals.Ground.TheoremJBSourceGeometry
import ThermalCrystals.Ground.TheoremJTestedEquationStatements

/-!
# Theorem J (R-inst-B): the pair data from (C6-pair)

* `supercell_toCoord_small`: past a volume threshold, every displacement of size at most
  `2‖v₀‖` has reduced supercell coordinates of size at most `3/4`.
* `pairLift_bounds`: (C6-pair) `theoremJ_pairDeriv_bounded_statement` gives, past a volume
  threshold and uniformly in the volume, the Green representative and the order `j ∈ [1, J]`,
  smoothness and a common bound for `D^j L` on `B(v₀, ‖v₀‖/2)`, `L` the lifted supercell Green
  function, `v₀ ≠ 0`.
* `pairData_of_bounds`: from such bounds (orders `1 … N + 2`) the pair parts
  `P_y = pairTaylorFn L (v₀ + y)` give every pair hypothesis of
  `TheoremJSourceConvergent.of_volumes` on a chart ball of radius `L_c` with `2 L_c ≤ ‖v₀‖/2`:
  bounded, Lipschitz and continuous coefficients `pairCoeffs P j ι`, `1 ≤ j ≤ N`, and the
  `C^{N+1}` bounds and `y`-Lipschitz bounds of `D^{N+1} P_y` used by the Taylor remainder.
-/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- Past a volume threshold the reduced supercell coordinates of `w`, `‖w‖ ≤ 2‖v₀‖`, are small. -/
theorem supercell_toCoord_small (Λ : Lattice) (v₀ : Phys) :
    ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ w : Phys, ‖w‖ ≤ 2 * ‖v₀‖ →
      ∀ i : Fin 3, |toCoord (Λ.supercell l hl) w i| ≤ 3 / 4 := by
  let K := ‖toCoordCLM Λ‖
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (3 * K * ‖v₀‖)
  refine ⟨L₀ + 1, fun l hl hl₀ w hw i => ?_⟩
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hLl : 3 * K * ‖v₀‖ ≤ l := hL₀.trans (by exact_mod_cast (show L₀ ≤ l by omega))
  have h := abs_toCoord_le (Λ.supercell l hl) w i
  rw [toCoordCLM_supercell_norm] at h
  have hK : 0 ≤ K := norm_nonneg _
  calc |toCoord (Λ.supercell l hl) w i| ≤ K / l * ‖w‖ := h
    _ ≤ K / l * (2 * ‖v₀‖) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ 3 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hl0]
      nlinarith [norm_nonneg v₀]

/-- **Derivative bounds of the lifted Green function near `v₀ ≠ 0`** from (C6-pair). -/
theorem pairLift_bounds (hPair : theoremJ_pairDeriv_bounded_statement) (Λ : Lattice) {v₀ : Phys}
    (hv : v₀ ≠ 0) (J : ℕ) :
    ∃ L₀ : ℕ, ∃ CL : ℝ, 0 ≤ CL ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G → ∀ g : GreenLocalRepresentative (Λ.supercell l hl) G,
      ∀ j, 1 ≤ j → j ≤ J → ∀ w ∈ ball v₀ (‖v₀‖ / 2),
        ContDiffAt ℝ j ((Λ.supercell l hl).lift g.value) w ∧
        ‖iteratedFDeriv ℝ j ((Λ.supercell l hl).lift g.value) w‖ ≤ CL := by
  choose C hC0 hC using fun j : ℕ => hPair Λ (j + 1) (by omega)
  have hv0 : 0 < ‖v₀‖ := norm_pos_iff.2 hv
  obtain ⟨L₀, hL₀⟩ := supercell_toCoord_small Λ v₀
  let CL : ℝ := ∑ j ∈ Finset.range (J + 1), C j * (2 / ‖v₀‖) ^ (j + 2)
  refine ⟨L₀, CL, Finset.sum_nonneg fun j _ => by have := hC0 j; positivity,
    fun l hl hl₀ G hG g j hj1 hjJ w hw => ?_⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hw1 : ‖v₀‖ / 2 < ‖w‖ := by
    have h1 := norm_sub_norm_le v₀ w
    rw [← dist_eq_norm, dist_comm] at h1
    have := mem_ball.1 hw
    linarith
  have hw2 : ‖w‖ ≤ 2 * ‖v₀‖ := by
    have := norm_le_norm_add_norm_sub' w v₀
    have h3 : ‖w - v₀‖ < ‖v₀‖ / 2 := by rw [← dist_eq_norm]; exact mem_ball.1 hw
    linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) hw1)
  obtain ⟨hd, hb⟩ := hC j' l hl hG g w hw0 (hL₀ l hl hl₀ w hw2)
  refine ⟨by exact_mod_cast hd, hb.trans ?_⟩
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hterm : C j' / ‖w‖ ^ (j' + 1 + 1) ≤ C j' * (2 / ‖v₀‖) ^ (j' + 2) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (hC0 j')
    rw [← inv_pow, show j' + 1 + 1 = j' + 2 by ring]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_eq_one_div, div_le_div_iff₀ hwpos hv0]
    linarith
  refine hterm.trans ?_
  exact Finset.single_le_sum (f := fun j => C j * (2 / ‖v₀‖) ^ (j + 2))
    (fun j _ => by have := hC0 j; positivity) (Finset.mem_range.2 (by omega))

section PairData
variable {Lf : Phys → ℝ} {v₀ : Phys} {ρ CL : ℝ} {N : ℕ}

/-- **The pair data of `of_volumes`** from derivative bounds of orders `1 … N + 2` on `B(v₀, ρ)`. -/
theorem pairData_of_bounds
    (hL : ∀ j, 1 ≤ j → j ≤ N + 2 → ∀ w ∈ ball v₀ ρ,
      ContDiffAt ℝ j Lf w ∧ ‖iteratedFDeriv ℝ j Lf w‖ ≤ CL)
    {Lc : ℝ} (hLc : 0 < Lc) (hρ : 2 * Lc ≤ ρ) :
    let P : Phys → Phys → ℝ := fun y => pairTaylorFn Lf (v₀ + y)
    (∀ j, 1 ≤ j → j ≤ N → ∀ ι y, ‖y‖ ≤ Lc → |pairCoeffs P j ι y| ≤ CL) ∧
    (∀ j, 1 ≤ j → j ≤ N → ∀ ι y y', ‖y‖ ≤ Lc → ‖y'‖ ≤ Lc →
      |pairCoeffs P j ι y - pairCoeffs P j ι y'| ≤ CL * ‖y - y'‖) ∧
    (∀ j, 1 ≤ j → j ≤ N → ∀ ι, ContinuousOn (pairCoeffs P j ι) (ball (0 : Phys) Lc)) ∧
    (∀ y, ‖y‖ < Lc → ContDiffOn ℝ (N + 1) (P y) (ball 0 Lc)) ∧
    (∀ y, ‖y‖ < Lc → ∀ x ∈ ball (0 : Phys) Lc, ‖iteratedFDeriv ℝ (N + 1) (P y) x‖ ≤ CL) ∧
    (∀ y y', ‖y‖ < Lc → ‖y'‖ < Lc → ∀ x ∈ ball (0 : Phys) Lc,
      ‖iteratedFDeriv ℝ (N + 1) (P y) x - iteratedFDeriv ℝ (N + 1) (P y') x‖ ≤ CL * ‖y - y'‖) ∧
    (∀ y, P y 0 = 0) := by
  intro P
  have hLcρ : Lc < ρ := by linarith
  have hyρ : ∀ y : Phys, ‖y‖ ≤ Lc → ‖y‖ < ρ := fun y hy => hy.trans_lt hLcρ
  have hcl : ∀ j, 1 ≤ j → j ≤ N → ∀ ι y y', ‖y‖ ≤ Lc → ‖y'‖ ≤ Lc →
      |pairCoeffs P j ι y - pairCoeffs P j ι y'| ≤ CL * ‖y - y'‖ := fun j hj1 hjN ι y y' hy hy' =>
    pairCoeff_sub_le (L := Lf) (v₀ := v₀) (ρ := ρ) (j := j) (by omega)
      (fun w hw => by exact_mod_cast (hL (j + 1) (by omega) (by omega) w hw).1)
      (fun w hw => (hL (j + 1) (by omega) (by omega) w hw).2) (hyρ y hy) (hyρ y' hy') ι
  refine ⟨fun j hj1 hjN ι y hy => ?_, hcl, fun j hj1 hjN ι => ?_, fun y hy => ?_,
    fun y hy x hx => ?_, fun y y' hy hy' x hx => ?_, fun y => pairTaylorFn_zero _ _⟩
  · exact pairCoeff_le (L := Lf) (v₀ := v₀) (ρ := ρ) (j := j) (by omega)
      (fun w hw => (hL j hj1 (by omega) w hw).1) (fun w hw => (hL j hj1 (by omega) w hw).2)
      (hyρ y hy) ι
  · -- Lipschitz on the closed ball, hence continuous on the open one
    intro y hy
    have hy' : ‖y‖ ≤ Lc := (mem_ball_zero_iff.1 hy).le
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε / (CL + 1), by
      have : 0 ≤ CL := (abs_nonneg _).trans (pairCoeff_le (L := Lf) (v₀ := v₀) (ρ := ρ) (j := j)
        (by omega) (fun w hw => (hL j hj1 (by omega) w hw).1)
        (fun w hw => (hL j hj1 (by omega) w hw).2) (hyρ y hy') ι)
      positivity, fun {y'} hy'b hd => ?_⟩
    have hCL : 0 ≤ CL := (abs_nonneg _).trans (pairCoeff_le (L := Lf) (v₀ := v₀) (ρ := ρ) (j := j)
      (by omega) (fun w hw => (hL j hj1 (by omega) w hw).1)
      (fun w hw => (hL j hj1 (by omega) w hw).2) (hyρ y hy') ι)
    have hy'' : ‖y'‖ ≤ Lc := (mem_ball_zero_iff.1 hy'b).le
    rw [Real.dist_eq]
    calc |pairCoeffs P j ι y' - pairCoeffs P j ι y| ≤ CL * ‖y' - y‖ :=
          hcl j hj1 hjN ι y' y hy'' hy'
      _ ≤ CL * (ε / (CL + 1)) := by
          rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left hd.le hCL
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  · exact pairTaylor_contDiffOn (L := Lf) (v₀ := v₀) (ρ := ρ) (ρx := Lc) (ρy := Lc)
      (fun w hw => by exact_mod_cast (hL (N + 1) (by omega) (by omega) w hw).1) (by linarith) hy
  · exact pairTaylor_deriv_le (L := Lf) (v₀ := v₀) (ρ := ρ) (ρx := Lc) (ρy := Lc)
      (fun w hw => by exact_mod_cast (hL (N + 1) (by omega) (by omega) w hw).1)
      (fun w hw => (hL (N + 1) (by omega) (by omega) w hw).2) (by linarith) hy hx
  · exact pairTaylor_deriv_sub_le (L := Lf) (v₀ := v₀) (ρ := ρ) (ρx := Lc) (ρy := Lc)
      (fun w hw => by exact_mod_cast (hL (N + 2) (by omega) le_rfl w hw).1)
      (fun w hw => (hL (N + 2) (by omega) le_rfl w hw).2) (by linarith) hy hy' hx

end PairData

end ThermalCrystals.Ground
