import ThermalCrystals.Ground.G2TopReceiverProduct
import ThermalCrystals.Ground.G2TopLogProjection

/-! # Project the entire upper Leibniz sum on the original T2 annulus -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.G2Top
open ColumnEngine

/-- Each d-band pays the vanishing order k-d+1. Sum first, then project
the literal function on the physical sphere. In particular no norm or
measurability of a projected derivative is an input to this estimate. -/
theorem receiver_projection (k : ℕ) (κ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (D : Fin (k+1) → ℝ) (hD : ∀ d, 0 ≤ D d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S : Lattice} {n : ℕ}
      [TopologicalSpace.SeparableSpace (ColumnSpace' S n)] {j₀ : ℕ}
      {rB sB s ε : ℝ}, k+2 ≤ j₀ → r ≤ rB → s ≤ sB →
    ∀ {f : Fin (k+1) → Phys × Phys → ColumnSpace' S n}
      (U : ∀ d : Fin (k+1), G1RungTwoRawRows (f d) j₀ d.val rB sB ε C)
      (b : Fin (k+1) → List (Fin 3) → ℕ → Phys × Phys → ColumnIndex' n → ℝ)
      (t : ℝ), 0 < t → t ≤ r/2 →
    let Y := ball (0 : Phys) s
    let O := g1RungTwoAnnulus t
    let X := (g1ClosedShell t : Set (PartialWaveSpace k)) ×ˢ Y
    let u := fun d i => (U d).row (List.replicate i .dilation)
    let W := fun w j z => ∑ d, receiverTower (b d) (u d) j 0 0 w z
    (∀ d : Fin (k+1), ∀ w : List (Fin 3), w.length ≤ 2 → ∀ i < k+2,
      G1RungTwoShellPair S n O Y (D d*t^(k-d.val+1)) (b d w i) (b d w (i+1))) →
    ∀ (w : List (Fin 3)), w.length ≤ 2 → ∀ a : Fin (2*k+1), ∀ j ≤ k+2,
    let F := fun z : PartialWaveSpace k × Phys =>
      g1LogLiftTower k a κ (fun _ => 1) 1 (fun i x => W w i (x,z.2)) j (Real.log ‖z.1‖)
    MemLp F 2 (volume.restrict X) ∧
      t ^ (-(2*(k:ℝ)+3)) * (∫ z in X, ‖F z‖^2) ≤ (B * t ^ (1-ε))^2 := by
  classical
  choose P hP hp using fun j : ℕ => g2_top_joint_log_cost k j κ 1 hr
  let I := (Finset.univ : Finset (Fin (k+1)))
  let M := fun d => (2:ℝ)^(k+2) * (8*(D d * (2*C)))
  let L := Real.sqrt (I.card * ∑ d ∈ I, M d ^ 2)
  let A := ∑ j ∈ Finset.range (k+3), P j
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => hP i
  refine ⟨A*L,mul_nonneg hA hL,?_⟩
  intro S n _ j₀ rB sB s ε hj₀ hrB hsB f U b t ht htr Y O X u W pairs w hw a j hj F
  have slot (d : Fin (k+1)) (i : ℕ) (hi : i ≤ k+2) :
      let H := receiverTower (b d) (u d) i 0 0 w
      MemLp H 2 (volume.restrict (O ×ˢ Y)) ∧
        t ^ (-(3:ℝ)) * (∫ z in O ×ˢ Y, ‖H z‖^2) ≤ (M d * t ^ ((k:ℝ)+(1-ε)))^2 := by
    intro H
    let Q := (D d*(2*C)) * t^(((d.val+(k-d.val+1):ℕ):ℝ)-ε)
    have e := receiver_product (m := k-d.val+1) (U d) hrB hsB hr1 hj₀ ht htr
      (hD d) (b d) (pairs d) w hw
    have h : MemLp H 2 (volume.restrict (O ×ˢ Y)) ∧
        t ^ (-(3:ℝ)) * (∫ z in O ×ˢ Y, ‖H z‖^2) ≤ (2^i * (8*Q))^2 := by
      cases i with
      | zero => exact (e 0 0 0 (by omega)).1
      | succ i => exact (e i 0 0 (by omega)).2.1
    have hd : d.val + (k-d.val+1) = k+1 := by have := d.isLt; omega
    have he : (((d.val+(k-d.val+1):ℕ):ℝ)-ε) = (k:ℝ)+(1-ε) := by
      rw [hd,Nat.cast_add,Nat.cast_one]; ring
    have hM := hD d
    have hQ : 0 ≤ Q := by unfold Q; positivity
    refine ⟨h.1,h.2.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
    calc
      _ ≤ (2:ℝ)^(k+2) * (8*Q) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
      _ = _ := by unfold Q M; rw [he]; ring
  have input (i : ℕ) (hi : i ≤ j) :=
    g2_top_sum_cost I (fun d => receiverTower (b d) (u d) i 0 0 w) M
      (μ := (volume : Measure (Phys × Phys)).restrict (O ×ˢ Y))
      (a := t ^ (-(3:ℝ))) (b := t ^ ((k:ℝ)+(1-ε))) (Real.rpow_nonneg ht.le _)
      (fun d _ => (slot d i (hi.trans hj)).1) (fun d _ => (slot d i (hi.trans hj)).2)
  obtain ⟨hm,hc⟩ := hp j (ColumnSpace' S n) a Y measurableSet_ball (W w) t L (1-ε) ht htr hL input
  have hle : P j ≤ A := Finset.single_le_sum (f := P) (fun i _ => hP i)
    (Finset.mem_range.mpr (by omega))
  exact ⟨hm,hc.trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (hP j) hL)
    (Real.rpow_nonneg ht.le _)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hL)
      (Real.rpow_nonneg ht.le _)) 2)⟩

end ThermalCrystals.Ground.G2Top
