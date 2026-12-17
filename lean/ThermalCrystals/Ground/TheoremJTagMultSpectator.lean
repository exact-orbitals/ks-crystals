import ThermalCrystals.Ground.TheoremJTagMultCount

/-! # (C6-mult) M3: the spectator part of the one-tag increment

The spectator part of the one-tag increment at centre `c` is `x ↦ ∑ᵢ G(qᵢ - (X + x))`, with `G`
the supercell Green representative and `X` the reduced centre. When every spectator keeps torus
distance `2ε` from the centre it is smooth on `ball 0 r` (`r ≤ ε`). Under (C6-pair) its derivative
of order `K ≥ 5` is bounded there by a constant times the sum of the count kernels at the centre:
each term decays like `‖w‖^{-(K+1)}`, with `K + 1 ≥ 6`, and the count kernel decays like `‖w‖⁻⁶`.
The constant depends on the lattice, `K` and `ε` only. -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private greenProjection_add greenProjection_zero
  from ThermalCrystals.GreenLocalRepresentative

/-- The spectator part of the one-tag increment at centre `c`. -/
def oneTagSpectatorPart {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G) (c : Phys)
    {n : ℕ} (q : SectorConfig n) (x : Phys) : ℝ :=
  ∑ i, g.value ((q i).1 - (greenProjection S c + greenProjection S x))

/-- A displacement within `ε` of the centre of a coordinate lift of reduced size at most `1/2`
stays in the extended chart `3/4`, once `‖toCoordCLM Λ‖ r ≤ 1/4`. -/
theorem toCoord_sub_le {Λ : Lattice} {l : ℕ} (hl : 1 ≤ l) {w x : Phys} {r : ℝ}
    (hw : ∀ k, |toCoord (Λ.supercell l hl) w k| ≤ 1 / 2) (hx : ‖x‖ < r)
    (hr : ‖toCoordCLM Λ‖ * r ≤ 1 / 4) (k : Fin 3) :
    |toCoord (Λ.supercell l hl) (w - x) k| ≤ 3 / 4 := by
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have lin : toCoord (Λ.supercell l hl) (w - x) k =
      toCoord (Λ.supercell l hl) w k - toCoordCLM (Λ.supercell l hl) x k := by
    change toCoordCLM (Λ.supercell l hl) (w - x) k = toCoordCLM (Λ.supercell l hl) w k - _
    rw [map_sub]; rfl
  have hxk : |toCoordCLM (Λ.supercell l hl) x k| ≤ 1 / 4 := by
    calc |toCoordCLM (Λ.supercell l hl) x k| ≤ ‖toCoordCLM (Λ.supercell l hl) x‖ :=
          norm_le_pi_norm (toCoordCLM (Λ.supercell l hl) x) k
      _ ≤ ‖toCoordCLM (Λ.supercell l hl)‖ * ‖x‖ := (toCoordCLM _).le_opNorm x
      _ = ‖toCoordCLM Λ‖ / l * ‖x‖ := by rw [toCoordCLM_supercell_norm]
      _ ≤ ‖toCoordCLM Λ‖ * r := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          have : ‖toCoordCLM Λ‖ * ‖x‖ ≤ ‖toCoordCLM Λ‖ * r :=
            mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
          have h0 : 0 ≤ ‖toCoordCLM Λ‖ * r :=
            mul_nonneg (norm_nonneg _) ((norm_nonneg x).trans hx.le)
          nlinarith [h0, hl0]
      _ ≤ 1 / 4 := hr
  rw [lin]
  calc |toCoord (Λ.supercell l hl) w k - toCoordCLM (Λ.supercell l hl) x k|
      ≤ |toCoord (Λ.supercell l hl) w k| + |toCoordCLM (Λ.supercell l hl) x k| := abs_sub _ _
    _ ≤ 1 / 2 + 1 / 4 := add_le_add (hw k) hxk
    _ = 3 / 4 := by norm_num

/-- **The spectator part of the one-tag increment.** Under (C6-pair), for `K ≥ 5`: if every
spectator keeps torus distance `2ε` from the centre, the spectator part is smooth on `ball 0 r`
(`r ≤ ε`, `‖toCoordCLM Λ‖ r ≤ 1/4`) and its `K`-th derivative there is at most `C` times the sum
of the count kernels at the centre. -/
theorem oneTagSpectatorPart_bounds (hP : theoremJ_pairDeriv_bounded_statement) (Λ : Lattice)
    {K : ℕ} (hK : 5 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Phys) {n : ℕ} (q : SectorConfig n)
        {r : ℝ}, r ≤ ε → ‖toCoordCLM Λ‖ * r ≤ 1 / 4 →
        (∀ i, TorusDistGe (Λ.supercell l hl) (2 * ε)
          ((q i).1 - greenProjection (Λ.supercell l hl) c)) →
        ContDiffOn ℝ ∞ (oneTagSpectatorPart g c q) (ball 0 r) ∧
        ∀ x ∈ ball (0 : Phys) r, ‖iteratedFDeriv ℝ K (oneTagSpectatorPart g c q) x‖ ≤
          C * ∑ i, twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (q i).1 := by
  obtain ⟨C, hC, bound⟩ := pairDeriv_pow_le_countKernel hP Λ (m := K) (p := 1) (by omega)
    (by omega) hε
  refine ⟨C, hC, ?_⟩
  intro l hl G hG g c n q r hrε hrT far
  set F := (Λ.supercell l hl).lift g.value with hF
  choose w hw hwc using fun i => exists_coord_lift (Λ.supercell l hl) ((q i).1 - greenProjection (Λ.supercell l hl) c)
  -- the spectator part through the chosen lifts
  have eqA : oneTagSpectatorPart g c q = fun x => ∑ i, F (w i - x) := by
    funext x
    unfold oneTagSpectatorPart
    refine Finset.sum_congr rfl fun i _ => ?_
    change g.value _ = g.value (greenProjection (Λ.supercell l hl) (w i - x))
    rw [greenProjection_sub, hw i, sub_sub]
  have far' (i : Fin n) : 2 * ε ≤ ‖w i‖ := far i (w i) (hw i)
  have off (i : Fin n) {x : Phys} (hx : ‖x‖ < r) : w i - x ∈ greenOffPole (Λ.supercell l hl) := by
    intro h0
    have hlift : greenProjection (Λ.supercell l hl) x = (q i).1 - greenProjection (Λ.supercell l hl) c := by
      have := greenProjection_sub (Λ.supercell l hl) (w i) x
      rw [h0, hw i] at this
      exact (sub_eq_zero.mp this.symm).symm
    have := far i x hlift
    linarith
  have term (i : Fin n) : ContDiffOn ℝ ∞ (fun x => F (w i - x)) (ball 0 r) :=
    g.smooth.comp (contDiff_const.sub contDiff_id).contDiffOn
      (fun x hx => off i (mem_ball_zero_iff.mp hx))
  have smooth : ContDiffOn ℝ ∞ (fun x => ∑ i, F (w i - x)) (ball 0 r) :=
    ContDiffOn.sum fun i _ => term i
  refine ⟨by rw [eqA]; exact smooth, ?_⟩
  intro x hx
  have hx' := mem_ball_zero_iff.mp hx
  have at_x (i : Fin n) : ContDiffAt ℝ K (fun x => F (w i - x)) x :=
    ((term i).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have sumEq : iteratedFDeriv ℝ K (fun x => ∑ i, F (w i - x)) x =
      ∑ i, iteratedFDeriv ℝ K (fun x => F (w i - x)) x := by
    have h := iteratedFDerivWithin_sum_apply (𝕜 := ℝ) (s := univ) (u := Finset.univ)
      (f := fun i x => F (w i - x)) (i := K) (x := x) uniqueDiffOn_univ (mem_univ x)
      (fun i _ => (at_x i).contDiffWithinAt)
    simp only [iteratedFDerivWithin_univ] at h
    convert h using 2
    funext y
    simp
  have each (i : Fin n) : ‖iteratedFDeriv ℝ K (fun x => F (w i - x)) x‖ ≤
      C * twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (q i).1 := by
    -- reflection and translation preserve the norm of the iterated derivative
    have hrefl : (fun x => F (w i - x)) =
        (fun z => F (z + w i)) ∘ (LinearIsometryEquiv.neg ℝ (E := Phys)) := by
      funext z; simp [sub_eq_neg_add]
    rw [hrefl, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_right]
    simp only [LinearIsometryEquiv.coe_neg]
    rw [neg_add_eq_sub]
    have hwx : ε ≤ ‖w i - x‖ := by
      have := norm_sub_norm_le (w i) x
      linarith [far' i]
    have hy : ‖w i‖ ≤ 2 * ‖w i - x‖ := by
      have := norm_le_norm_sub_add (w i) x
      linarith
    have b := (bound l hl hG g c (w i) (w i - x)
      (toCoord_sub_le hl (hwc i) hx' hrT) hwx hy).2
    rw [pow_one] at b
    have hq : greenProjection (Λ.supercell l hl) (c + w i) = (q i).1 := by
      rw [greenProjection_add, hw i, add_sub_cancel]
    rwa [hq] at b
  rw [eqA, sumEq, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => each i)

end ThermalCrystals.Ground
