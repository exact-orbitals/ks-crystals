import ThermalCrystals.Ground.TheoremJTestedEquationStatements

/-! # (C6-mult): pair derivatives of the supercell Green function against the count kernel

Under (C6-pair) (`theoremJ_pairDeriv_bounded_statement`), a power of the `m`-th derivative of the
lifted supercell Green function at a point `w` of the extended fundamental chart, at distance at
least `ε` from the pole, is bounded by a constant times the count kernel of any spectator whose
displacement `y` from the centre has `‖y‖ ≤ 2‖w‖`. The power must make the decay at least `‖w‖⁻⁶`.
The constant depends on the lattice, the order, the power and `ε`, not on the cell size.

The same comparison bounds the spectator derivatives of the one-tag increment (the order-`K` bound
of (C6-mult)) and the spectator gradients of its Taylor symbols (the gates). -/

noncomputable section
open Set Metric
namespace ThermalCrystals.Ground
open PhysicalBoundary

/-- Every reduced point has a lift whose reduced coordinates lie in `[-1/2, 1/2]`. -/
theorem exists_coord_lift (S : Lattice) (θ : Cell) :
    ∃ w : Phys, greenProjection S w = θ ∧ ∀ k, |toCoord S w k| ≤ 1 / 2 := by
  let u (i : Fin 3) : ℝ := AddCircle.equivIoc 1 (-(1/2:ℝ)) (θ i)
  refine ⟨fromCoord S u, ?_, ?_⟩
  · change toCell (toCoord S (fromCoord S u)) = θ
    rw [toCoord_fromCoord]
    funext i
    exact AddCircle.coe_equivIoc
  · intro k
    rw [toCoord_fromCoord]
    have hb := (AddCircle.equivIoc 1 (-(1/2:ℝ)) (θ k)).property
    change -(1/2:ℝ) < u k ∧ u k ≤ -(1/2:ℝ)+1 at hb
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]

/-- A decay of order at least six is dominated by the cube of a Lorentzian, away from zero. -/
theorem inv_pow_le_countWeight {ε s : ℝ} (hε : 0 < ε) (hs : ε ≤ s) (a : ℝ) {m : ℕ}
    (hm : 6 ≤ m) :
    (s ^ m)⁻¹ ≤ ((ε ^ (m - 6))⁻¹ * (ε⁻¹ ^ 2 + a ^ 2) ^ 3) * ((1 + (a * s) ^ 2)⁻¹) ^ 3 := by
  have hs0 : 0 < s := hε.trans_le hs
  set k := ε⁻¹ ^ 2 + a ^ 2 with hk
  have hk0 : 0 < k := by positivity
  have hone : 1 ≤ s ^ 2 * ε⁻¹ ^ 2 := by
    rw [← mul_pow, ← div_eq_mul_inv]
    exact one_le_pow₀ ((one_le_div hε).mpr hs)
  have hlor : 1 + (a * s) ^ 2 ≤ s ^ 2 * k := by
    rw [hk]; nlinarith [sq_nonneg (a * s)]
  have hlor0 : 0 < 1 + (a * s) ^ 2 := by positivity
  have hsplit : s ^ m = s ^ 6 * s ^ (m - 6) := by
    rw [← pow_add]; congr 1; omega
  have hpow : ε ^ (m - 6) ≤ s ^ (m - 6) := pow_le_pow_left₀ hε.le hs _
  have hε6 : 0 < ε ^ (m - 6) := by positivity
  -- (1 + (a s)²)³ ≤ s⁶ k³
  have hcube : (1 + (a * s) ^ 2) ^ 3 ≤ s ^ 6 * k ^ 3 := by
    calc (1 + (a * s) ^ 2) ^ 3 ≤ (s ^ 2 * k) ^ 3 := pow_le_pow_left₀ hlor0.le hlor 3
      _ = s ^ 6 * k ^ 3 := by ring
  rw [hsplit, show ((ε ^ (m - 6))⁻¹ * k ^ 3) * ((1 + (a * s) ^ 2)⁻¹) ^ 3 =
      k ^ 3 / (ε ^ (m - 6) * (1 + (a * s) ^ 2) ^ 3) by field_simp, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (ε ^ (m - 6) * (1 + (a * s) ^ 2) ^ 3)
      ≤ s ^ (m - 6) * (s ^ 6 * k ^ 3) := by
        rw [one_mul]
        exact mul_le_mul hpow hcube (by positivity) (by positivity)
    _ = k ^ 3 * (s ^ 6 * s ^ (m - 6)) := by ring

/-- **(C6-pair) against the count kernel.** For an order `m ≥ 1` and a power `p` with
`p (m + 1) ≥ 6`: at every point `w` of the extended chart with `ε ≤ ‖w‖`, the `p`-th power of
`‖D^m G(w)‖` is at most `C` times the count kernel at the centre of any spectator `c + y` with
`‖y‖ ≤ 2 ‖w‖`. Here `G` is the lifted supercell Green representative. -/
theorem pairDeriv_pow_le_countKernel (hP : theoremJ_pairDeriv_bounded_statement) (Λ : Lattice)
    {m p : ℕ} (hm : 1 ≤ m) (hp : 6 ≤ p * (m + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c y w : Phys),
        (∀ k, |toCoord (Λ.supercell l hl) w k| ≤ 3 / 4) → ε ≤ ‖w‖ → ‖y‖ ≤ 2 * ‖w‖ →
        ContDiffAt ℝ m ((Λ.supercell l hl).lift g.value) w ∧
        ‖iteratedFDeriv ℝ m ((Λ.supercell l hl).lift g.value) w‖ ^ p ≤
          C * twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c)
            (greenProjection (Λ.supercell l hl) (c + y)) := by
  obtain ⟨C₀, hC₀, bound⟩ := hP Λ m hm
  set a := 2 * (Real.pi * ‖toCoordCLM Λ‖) with ha_def
  have ha : 0 ≤ a := by positivity
  set W := (ε ^ (p * (m + 1) - 6))⁻¹ * (ε⁻¹ ^ 2 + a ^ 2) ^ 3 with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨C₀ ^ p * W, by positivity, ?_⟩
  intro l hl G hG g c y w hw hεw hy
  have hw0 : 0 < ‖w‖ := hε.trans_le hεw
  have hne : w ≠ 0 := norm_pos_iff.mp hw0
  obtain ⟨hcd, hb⟩ := bound l hl hG g w hne hw
  refine ⟨hcd, ?_⟩
  have step1 : ‖iteratedFDeriv ℝ m ((Λ.supercell l hl).lift g.value) w‖ ^ p ≤
      C₀ ^ p * (‖w‖ ^ (p * (m + 1)))⁻¹ := by
    calc _ ≤ (C₀ / ‖w‖ ^ (m + 1)) ^ p := pow_le_pow_left₀ (norm_nonneg _) hb p
      _ = C₀ ^ p * (‖w‖ ^ (p * (m + 1)))⁻¹ := by
        rw [div_pow, ← pow_mul, mul_comm (m + 1) p, div_eq_mul_inv]
  have step2 := inv_pow_le_countWeight hε hεw a hp
  have step3 : ((1 + (a * ‖w‖) ^ 2)⁻¹) ^ 3 ≤
      twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c)
        (greenProjection (Λ.supercell l hl) (c + y)) := by
    refine le_trans ?_ (twoHoleCountKernel_ge_physical Λ l hl c (c + y))
    rw [add_sub_cancel_left]
    apply pow_le_pow_left₀ (by positivity)
    apply inv_anti₀ (by positivity)
    have h1 : Real.pi * ‖toCoordCLM Λ‖ * ‖y‖ ≤ a * ‖w‖ := by
      rw [ha_def]
      have : 0 ≤ Real.pi * ‖toCoordCLM Λ‖ := by positivity
      nlinarith
    have h0 : 0 ≤ Real.pi * ‖toCoordCLM Λ‖ * ‖y‖ := by positivity
    nlinarith
  calc _ ≤ C₀ ^ p * (‖w‖ ^ (p * (m + 1)))⁻¹ := step1
    _ ≤ C₀ ^ p * (W * ((1 + (a * ‖w‖) ^ 2)⁻¹) ^ 3) :=
        mul_le_mul_of_nonneg_left step2 (by positivity)
    _ ≤ C₀ ^ p * (W * twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) (c + y))) := by
        gcongr
    _ = _ := by ring

end ThermalCrystals.Ground
