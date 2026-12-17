import ThermalCrystals.Ground.TwoHoleTailYWordEquation
import ThermalCrystals.Ground.GenericConormalPhysicalFormSource
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftIntegrate
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftMeasurable
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftMask
import ThermalCrystals.Ground.PhysicalConormalGate

/-!
# The kernel y-difference form as pad data (TL 2B item 9, debts 1 to 3)

The y-layer pad data `YPadData` asks, for the y-difference form `Gy`, for uniform jets (`gjets`),
a frozen part with an increment (`frozen`, `S`, `P`, `hfr`, `split`) and the two shifted-mask
identities (`hJ₂`, `hJ₂'`). Here `Gy` is the kernel y-difference form
`yQuotientChartForm ho F₀ c S S'` of the physical frozen chart form `F₀` with the two cut-off
graph shifts `S = graphShift η h` and `S' = graphShift η(· - h) (-h)`. The constant drift part
`(c ζ) • driftForm` is an extra source elsewhere and is not part of `Gy`.

* Generic packaging (`ColumnEngine`): from one jet bound `Cg` of `Gy` on an open `O ∋ 0` and one
  move identity `Gy x (J (J f)) w = Gy x (J f) (J₂ w)` on `O`, the fields are
  `frozen := Gy 0`, `S := Gy x - Gy 0` (`kernelIncrement`, constant `2 Cg`), `P := 0`
  (`zeroIncrement`, the P0 trick), `split` by algebra, `hJ₂` at `x = 0` and `hJ₂'` by
  subtraction.
* Kernel form (`GroundCell`): if `F₀ x f g = A • ∫_{Y₀} p_x(y)(u f y, u g y)` for spectator
  columns `u` supported in `Y₀`, and the shifts act on `u` as cut-off shifts, then
  `Gy x f g = A • yKernelDiff c h (u f) (τ̃_h (u g)) x` (`yQuotient_kernel_eq`), the integrated
  kernel difference of `integrated_reference_yDifference_jets`. Its jets are at most
  `|A| K(i+1) Cη ‖u f‖ ‖u g‖`, uniform in the step when `|c| ‖h‖ ≤ 1` and `r + ‖h‖ ≤ b`
  (`yQuotient_kernel_jets`). With a mask acting by `ρ • T` and a second mask by `ρ₂ • T`,
  `ρ y ρ y = ρ y ρ₂ (y + h)`, the kernel difference moves the mask exactly
  (`yQuotient_kernel_mask_move`, from `reference_pair_difference_shiftedMask`).
* Physical instance (`physical_yKernel_bounds`): the spectator of the conormal graph, the
  physical graph shifts and the conormal gates.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace ThermalCrystals.Ground.ColumnEngine

section package

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The increment `Gy x − Gy 0`** as an angular chart increment on `O`. Its jets of order `≥ 1`
are those of `Gy`; its zeroth jet is at most twice the jet bound `Cg` of `Gy`. -/
def kernelIncrement {U O : Set Phys} (Gy : ConormalChartForm F U) (hO : IsOpen O) (hOU : O ⊆ U)
    (h0 : (0 : Phys) ∈ O) (k N : ℕ) (hN : max k 1 ≤ N) {Cg Cq : ℝ} (hCg : 0 ≤ Cg) (hCq : 2 * Cg ≤ Cq)
    (bd : ∀ i ≤ N, ∀ x ∈ O, ∀ f h, ‖iteratedFDeriv ℝ i (fun y => Gy.val y f h) x‖ ≤ Cg * ‖f‖ * ‖h‖) :
    AngularChartIncrement F O k Cq where
  val x := Gy.val x - Gy.val 0
  zero f h := by
    show (Gy.val 0 - Gy.val 0) f h = 0
    simp
  smooth f h := by
    have s : ContDiffOn ℝ ∞ (fun x => Gy.val x f h - Gy.val 0 f h) O :=
      ((Gy.smooth f h).mono hOU).sub contDiffOn_const
    exact s.of_le (by simp)
  jet j hj x hx f h := by
    have hfh : 0 ≤ ‖f‖ * ‖h‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hCC : Cg ≤ Cq := by linarith
    rcases Nat.eq_zero_or_pos j with rfl | pos
    · change ‖iteratedFDeriv ℝ 0 (fun y => Gy.val y f h - Gy.val 0 f h) x‖ ≤ Cq * ‖f‖ * ‖h‖
      rw [norm_iteratedFDeriv_zero]
      have b1 : ‖Gy.val x f h‖ ≤ Cg * ‖f‖ * ‖h‖ := by
        simpa only [norm_iteratedFDeriv_zero] using bd 0 (Nat.zero_le _) x hx f h
      have b2 : ‖Gy.val 0 f h‖ ≤ Cg * ‖f‖ * ‖h‖ := by
        simpa only [norm_iteratedFDeriv_zero] using bd 0 (Nat.zero_le _) 0 h0 f h
      calc ‖Gy.val x f h - Gy.val 0 f h‖ ≤ ‖Gy.val x f h‖ + ‖Gy.val 0 f h‖ := norm_sub_le _ _
        _ ≤ Cg * ‖f‖ * ‖h‖ + Cg * ‖f‖ * ‖h‖ := add_le_add b1 b2
        _ = (2 * Cg) * (‖f‖ * ‖h‖) := by ring
        _ ≤ Cq * (‖f‖ * ‖h‖) := mul_le_mul_of_nonneg_right hCq hfh
        _ = Cq * ‖f‖ * ‖h‖ := by ring
    · have cd : ContDiffAt ℝ j (fun y => Gy.val y f h) x :=
        ((Gy.smooth f h).contDiffAt (Filter.mem_of_superset (hO.mem_nhds hx) hOU)).of_le
          (by simp)
      change ‖iteratedFDeriv ℝ j ((fun y => Gy.val y f h) - (fun _ : Phys => Gy.val 0 f h)) x‖ ≤
        Cq * ‖f‖ * ‖h‖
      rw [iteratedFDeriv_sub_apply cd contDiffAt_const, iteratedFDeriv_const_of_ne pos.ne',
        Pi.zero_apply, sub_zero]
      calc ‖iteratedFDeriv ℝ j (fun y => Gy.val y f h) x‖ ≤ Cg * ‖f‖ * ‖h‖ :=
            bd j (le_trans hj hN) x hx f h
        _ = Cg * (‖f‖ * ‖h‖) := by ring
        _ ≤ Cq * (‖f‖ * ‖h‖) := mul_le_mul_of_nonneg_right hCC hfh
        _ = Cq * ‖f‖ * ‖h‖ := by ring

/-- **The zero increment** (the P0 trick of `angular_energy_word_step`). -/
def zeroIncrement (O : Set Phys) (k : ℕ) {Cq : ℝ} (hCq : 0 ≤ Cq) : AngularChartIncrement F O k Cq where
  val _ := 0
  zero _ _ := rfl
  smooth _ _ := contDiffOn_const
  jet j _ x _ f h := by
    have z : iteratedFDeriv ℝ j (fun _ : Phys => (0 : ℂ)) x = 0 := by simp
    calc ‖iteratedFDeriv ℝ j (fun y => ((fun _ : Phys => (0 : F →L⋆[ℂ] F →L[ℂ] ℂ)) y) f h) x‖
        = ‖iteratedFDeriv ℝ j (fun _ : Phys => (0 : ℂ)) x‖ := rfl
      _ = 0 := by rw [z, norm_zero]
      _ ≤ Cq * ‖f‖ * ‖h‖ := mul_nonneg (mul_nonneg hCq (norm_nonneg _)) (norm_nonneg _)

variable {U O : Set Phys} (Gy : ConormalChartForm F U)

/-- The `gjets` field: the jets of order `1..K₂` from the jet bound up to order `N ≥ K₂`. -/
theorem kernel_gjets {K₂ N : ℕ} (hN : K₂ ≤ N) {Cg : ℝ}
    (bd : ∀ i ≤ N, ∀ x ∈ O, ∀ f h, ‖iteratedFDeriv ℝ i (fun y => Gy.val y f h) x‖ ≤ Cg * ‖f‖ * ‖h‖) :
    ∀ i, 1 ≤ i → i ≤ K₂ → ∀ x ∈ O, ∀ f h,
      ‖iteratedFDeriv ℝ i (fun y => Gy.val y f h) x‖ ≤ Cg * ‖f‖ * ‖h‖ :=
  fun i _ hi x hx f h => bd i (le_trans hi hN) x hx f h

/-- The `hfr` field: the frozen part `Gy 0` is bounded by the zeroth jet bound. -/
theorem kernel_hfr (h0 : (0 : Phys) ∈ O) {N : ℕ} {Cg Cq : ℝ} (hCg : 0 ≤ Cg) (hCq : 2 * Cg ≤ Cq)
    (bd : ∀ i ≤ N, ∀ x ∈ O, ∀ f h, ‖iteratedFDeriv ℝ i (fun y => Gy.val y f h) x‖ ≤ Cg * ‖f‖ * ‖h‖)
    (f h : F) : ‖Gy.val 0 f h‖ ≤ Cq * ‖f‖ * ‖h‖ := by
  have b : ‖Gy.val 0 f h‖ ≤ Cg * ‖f‖ * ‖h‖ := by
    simpa only [norm_iteratedFDeriv_zero] using bd 0 (Nat.zero_le _) 0 h0 f h
  have hfh : 0 ≤ ‖f‖ * ‖h‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCC : Cg ≤ Cq := by linarith
  calc ‖Gy.val 0 f h‖ ≤ Cg * ‖f‖ * ‖h‖ := b
    _ = Cg * (‖f‖ * ‖h‖) := by ring
    _ ≤ Cq * (‖f‖ * ‖h‖) := mul_le_mul_of_nonneg_right hCC hfh
    _ = Cq * ‖f‖ * ‖h‖ := by ring

/-- The `split` field: `Gy x = Gy 0 + ((Gy x - Gy 0) + 0)`. -/
theorem kernel_split (hO : IsOpen O) (hOU : O ⊆ U) (h0 : (0 : Phys) ∈ O) (k N : ℕ) (hN : max k 1 ≤ N) {Cg Cq : ℝ} (hCg : 0 ≤ Cg) (hCq : 2 * Cg ≤ Cq)
    (bd : ∀ i ≤ N, ∀ x ∈ O, ∀ f h, ‖iteratedFDeriv ℝ i (fun y => Gy.val y f h) x‖ ≤ Cg * ‖f‖ * ‖h‖)
    (hCq0 : 0 ≤ Cq) (x : Phys) :
    Gy.val x = Gy.val 0 + ((kernelIncrement Gy hO hOU h0 k N hN hCg hCq bd).val x +
      (zeroIncrement O k hCq0).val x) := by
  show Gy.val x = Gy.val 0 + ((Gy.val x - Gy.val 0) + 0)
  abel

/-- The `hJ₂` field: the move identity at the origin. -/
theorem kernel_frozen_move (h0 : (0 : Phys) ∈ O) (Jf J₂ : F →L[ℂ] F)
    (move : ∀ x ∈ O, ∀ f w, Gy.val x (Jf (Jf f)) w = Gy.val x (Jf f) (J₂ w)) (f w : F) :
    Gy.val 0 (Jf (Jf f)) w = Gy.val 0 (Jf f) (J₂ w) :=
  move 0 h0 f w

/-- The `hJ₂'` field: the move identity for the increment, by subtracting the origin. -/
theorem kernel_increment_move (hO : IsOpen O) (hOU : O ⊆ U) (h0 : (0 : Phys) ∈ O) (k N : ℕ) (hN : max k 1 ≤ N) {Cg Cq : ℝ} (hCg : 0 ≤ Cg)
    (hCq : 2 * Cg ≤ Cq)
    (bd : ∀ i ≤ N, ∀ x ∈ O, ∀ f h, ‖iteratedFDeriv ℝ i (fun y => Gy.val y f h) x‖ ≤ Cg * ‖f‖ * ‖h‖)
    (hCq0 : 0 ≤ Cq) (Jf J₂ : F →L[ℂ] F)
    (move : ∀ x ∈ O, ∀ f w, Gy.val x (Jf (Jf f)) w = Gy.val x (Jf f) (J₂ w)) :
    ∀ x ∈ O, ∀ f w,
      ((kernelIncrement Gy hO hOU h0 k N hN hCg hCq bd).val x +
        (zeroIncrement (F := F) O k hCq0).val x : F →L⋆[ℂ] F →L[ℂ] ℂ)
          (Jf (Jf f)) w =
        ((kernelIncrement Gy hO hOU h0 k N hN hCg hCq bd).val x +
        (zeroIncrement (F := F) O k hCq0).val x : F →L⋆[ℂ] F →L[ℂ] ℂ)
          (Jf f) (J₂ w) := by
  intro x hx f w
  change Gy.val x (Jf (Jf f)) w - Gy.val 0 (Jf (Jf f)) w + 0 =
    Gy.val x (Jf f) (J₂ w) - Gy.val 0 (Jf f) (J₂ w) + 0
  rw [move x hx f w, move 0 h0 f w]

end package

end ThermalCrystals.Ground.ColumnEngine
