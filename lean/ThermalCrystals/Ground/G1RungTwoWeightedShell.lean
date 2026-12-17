import ThermalCrystals.Ground.G1RungTwoSuccessorBase
import ThermalCrystals.Ground.G1RungTwoWeightedRows
import ThermalCrystals.Ground.G1RungTwoUpperSymbol
import ThermalCrystals.Ground.G2TopShellSelector
import ThermalCrystals.Ground.G2TopPhysicalReceiverProjection
import ThermalCrystals.Ground.G2TopRemainderRows
import ThermalCrystals.Ground.GenericMultiplierGroundTagPoles

/-! # One signed physical shell tower for all four weights -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol ColumnEngine
open private g2_receiver_pairs from ThermalCrystals.Ground.G2TopPhysicalReceiverProjection
open private g2_top_weak_fin from ThermalCrystals.Ground.G2TopRemainderRows
open private G2Top.sum_receiver_jet from ThermalCrystals.Ground.G2TopReceiverAngular

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q*l^3-2

/-- Order zero uses the same finite array as positive orders, with
one term, the full tail and no Taylor subtraction. -/
theorem g1_rungTwo_weighted_recombine (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ T D : ℝ}
    (hδ : 0 < δ) (hT : 0 < T) (hρ : ρ < T)
    (fit : ‖toCoordCLM Λ‖ * (T+T) < δ/4) (sep : ChartSeparated M c D)
    (clear : T+T ≤ D) (inj : T < greenInjectivityRadius S)
    (hdist : 4*(((δ/4)/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R))
    (k : ℕ) (z : Phys × Phys) (hy : z.2 ∈ ball 0 (T/4)) :
    let A := fun d : ℕ => if d < k-1 then E.g1GaugedBand hN c R ζ d z
      else E.twoHoleGaugedAngularTail hN c R ζ (k-1) z
    let J := E.twoHolePhysicalSmoothMask c R δ
    let W := E.twoHoleWeightMul η c R Z ζ o 1 0
    let b := fun d : Fin (k-1+1) => E.g2ReceiverSymbol g η c R Z ζ o (δ/4) (k-d.val)
    (∑ d, spectatorMul' S ncol (b d [] 0 z) (J (W (A d.val)))) =
      E.g1RungTwoPaidSplit hN g η c R Z ζ o δ k z := by
  cases k with
  | zero =>
    intro A J W b
    rw [Fin.sum_univ_one]
    simp only [b,Nat.zero_sub,← E.g1_rungTwo_upper_symbol_eq g η c R Z ζ o hδ,
      E.g1_rungTwo_upper_symbol_base hN g η c R Z ζ o δ z,g1RungTwoPaidSplit,
      Finset.range_zero,Finset.sum_empty,add_zero,A,Nat.not_lt_zero,if_false,J,W]
  | succ k =>
    intro A J W b
    have hb : b = fun d : Fin (k+1) => E.g2ReceiverSymbol g η c R Z ζ o (δ/4) (k-d.val+1) := by
      funext d
      dsimp only [b]
      rw [show k.succ-d.val = k-d.val+1 by have := d.isLt; omega]
    rw [hb]
    exact E.g1_rungTwo_successor_base hN g η hη c R Z ζ o hδ hT hρ fit sep clear inj hdist k z hy

end GroundCell

/-- Recombine before projection. All summands have the same rate
k-ε. The last input index is k-1, including the case k = 0, and every
receiver word uses the same paid field exponent. -/
theorem g1_rungTwo_weighted_shell {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys)
    (hRc : R ≠ c) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ L₀ : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {δ r s T D : ℝ}, 0 < δ → 0 < r → r ≤ 1 → r ≤ T/4 → 0 < s → s < T/4 →
    s + T ≤ ‖R-c‖/2 → r + ρ < T → ‖toCoordCLM Λ‖ * (T+T) < δ/4 →
    ChartSeparated M c D → T+T ≤ D →
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ hN : 2 ≤ M.q*l^3,
    let S := Λ.supercell l hl
    ∀ E : GroundCell M l hl, T < greenInjectivityRadius S →
    4*(((δ/4)/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R) →
    ∀ (g : GreenLocalRepresentative S E.cell.green)
      {m₀ j₀ : ℕ} {ζ q_max ε rB sB o C_shift : ℝ},
    let Z := centreCharge M c
    TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε δ rB sB o η ρ C_shift C l hl E hN →
    1 ≤ q_max → k ≤ m₀ → k+1 ≤ j₀ → r ≤ rB → s ≤ sB → r ≤ o → ∀ w : TwoHoleWeightW1,
    let K := ColumnSpace' S (M.q*l^3-2)
    let Y := ball (0 : Phys) s
    ∃ H : ℕ → List (Fin 3) → Phys × Phys → K,
      (∀ᵐ z ∂(volume : Measure (Phys × Phys)), z.1 ∈ ball 0 r → z.2 ∈ Y →
        H 0 [] z = E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) w
          (E.g1RungTwoPaidSplit hN g η c R Z ζ (o+ρ) δ k z)) ∧
      ∀ t : ℝ, 0 < t → t ≤ r/2 →
        let O := g1RungTwoAnnulus t
        let μ := (volume : Measure (Phys × Phys)).restrict (O ×ˢ Y)
        (∀ᵐ x ∂(volume : Measure Phys).restrict O,
          IsHilbertSobolevJetOn Y 2 (fun v y => H 0 v (x,y))) ∧
        (∀ v : List (Fin 3), v.length ≤ 2 → ∀ i < k+1,
          ∀ᵐ y ∂(volume : Measure Phys).restrict Y, ConormalGenerator.dilation.WeakDerivativeOn O
            (fun x => H i v (x,y)) (fun x => H (i+1) v (x,y))) ∧
        (∀ v : List (Fin 3), v.length ≤ 2 → ∀ i ≤ k+1,
          MemLp (H i v) 2 μ ∧ t ^ (-(3:ℝ)) * (∫ z, ‖H i v z‖^2 ∂μ) ≤
            (A * t ^ ((k:ℝ) + -ε))^2) := by
  classical
  choose L B hB pair using fun d : Fin (k-1+1) =>
    g2_receiver_pairs M c R hRc η hη (k-d.val) (k+1)
  let I := (Finset.univ : Finset (Fin (k-1+1)))
  let Dp := fun d => (2:ℝ)^(k+1) * (8*(B d * (2*C)))
  let A := Real.sqrt (I.card * ∑ d ∈ I, Dp d ^ 2)
  refine ⟨Finset.univ.sup L,A,Real.sqrt_nonneg _,?_⟩
  intro δ r s T D hδ hr hr1 hrT hs hsT hsep hrρ fit sep clear l hl hl₀ hN S E hinj hdist g
    m₀ j₀ ζ q_max ε rB sB o C_shift Z tail hq hk hj₀ hrB hsB ho w K Y
  have hT : 0 < T := by linarith only [hr,hrT]
  have fit' : ‖toCoordCLM Λ‖ * (T+T) < 2*((δ/4)/2) := by linarith only [fit]
  obtain ⟨U⟩ := E.g1_rungTwo_weighted_rows tail hC hq (k-1) (by omega) 2 (by decide) w
  have hJ : E.twoHoleDepthSmoothMask c R δ (2+1) = E.twoHolePhysicalSmoothMask c R δ := by
    change E.twoHolePhysicalSmoothMask c R ((8*δ)/(2:ℝ)^3) = _
    rw [show 8*δ/(2:ℝ)^3 = δ by ring]
  let b := fun d : Fin (k-1+1) => E.g2ReceiverSymbol g η c R Z ζ (o+ρ) (δ/4) (k-d.val)
  let u := fun d i => (U d).row (List.replicate i .dilation)
  let V := fun d i v => G2Top.receiverTower (b d) (u d) i 0 0 v
  let H := fun i v z => ∑ d, V d i v z
  have allPairs (t : ℝ) (ht : 0 < t) (htr : t ≤ r/2) (d : Fin (k-1+1)) :=
    pair d ζ (o+ρ) (δ/4) s T r D (by positivity) hr hr1 hrT hsT.le hsep hrρ
    (add_le_add ho le_rfl) fit' sep clear l hl
    ((Finset.le_sup (f := L) (Finset.mem_univ d)).trans hl₀) hN E hinj hdist g t ht htr
  refine ⟨H,?_,?_⟩
  · have pos : ∀ᵐ z ∂(volume : Measure (Phys × Phys)), 0 < ‖z.1‖ := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae
        (((volume : Measure Phys).ae_ne 0).mono fun _ hx => norm_pos_iff.mpr hx)
    filter_upwards [ae_all_iff.mpr fun d : Fin (k-1+1) => (U d).base,pos] with z hz hp hx hy
    obtain ⟨m,ht,htr,hlo,hhi,_⟩ := g2_top_shell_selector hp (mem_ball_zero_iff.mp hx)
    have hbound (d : Fin (k-1+1)) : BddSymbol (b d [] 0 z) :=
      ((allPairs _ ht htr d [] (by simp) 0 (Nat.succ_pos k)).bounded z ⟨⟨hlo,hhi⟩,hy⟩).1
    have eq := E.g1_rungTwo_weighted_recombine hN g η hη c R Z ζ (o+ρ) hδ hT
      (by linarith only [hr,hrρ]) fit sep clear hinj hdist k z (ball_subset_ball hsT.le hy)
    refine Eq.trans ?_ (congrArg (⇑(E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) w)) eq)
    simp only [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    change spectatorMul' S (M.q*l^3-2) (b d [] 0 z) ((U d).row [] [] z) = _
    rw [hz d (ball_subset_ball hrB hx) (ball_subset_ball hsB hy),hJ]
    exact (E.g1_rungTwo_weight_transfer η hη c R Z ζ (o+ρ) δ w _ (hbound d) _).1
  intro t ht htr O μ
  have pairs := allPairs t ht htr
  have base (d : Fin (k-1+1)) : ∀ᵐ x ∂(volume : Measure Phys).restrict O,
      IsHilbertSobolevJetOn Y 2 (fun w y => V d 0 w (x,y)) := by
    refine E.g2_receiver_base_jet (t := t) g η hη c R Z ζ (o+ρ) (δ/4) (k-d.val) (U d)
      hT hs hsT hsB (by linarith only [htr,hrB]) (by linarith only [htr,hrT])
      fit' sep clear hdist ?_
    intro x hx
    exact ((pairs d [] (by simp) 0 (by omega)).bounded (x,0) ⟨hx,mem_ball_self hs⟩).1
  have step (d : Fin (k-1+1)) := G2Top.receiver_product (m := k-d.val)
    (U d) hrB hsB hr1 hj₀ ht htr (hB d) (b d) (pairs d)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr base] with x hx
    exact G2Top.sum_receiver_jet (s := s) (f := fun d w y => V d 0 w (x,y)) hx
  · intro v hv i hi
    have hO : IsOpen O :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    exact g2_top_weak_fin hO.measurableSet (fun d => V d i v) (fun d => V d (i+1) v)
      (fun d => (step d v hv i 0 0 (by omega)).1.1)
      (fun d => (step d v hv i 0 0 (by omega)).2.1.1)
      (fun d => (step d v hv i 0 0 (by omega)).2.2) I
  · intro v hv i hi
    have slot (d : Fin (k-1+1)) :
        MemLp (V d i v) 2 μ ∧ t ^ (-(3:ℝ)) * (∫ z, ‖V d i v z‖^2 ∂μ) ≤
          (Dp d * t ^ ((k:ℝ) + -ε))^2 := by
      let Q := (B d*(2*C)) * t^(((d.val+(k-d.val):ℕ):ℝ)-ε)
      have e := step d v hv
      have h : MemLp (V d i v) 2 μ ∧
          t ^ (-(3:ℝ)) * (∫ z, ‖V d i v z‖^2 ∂μ) ≤ (2^i * (8*Q))^2 := by
        cases i with
        | zero => exact (e 0 0 0 (by omega)).1
        | succ i => exact (e i 0 0 (by omega)).2.1
      have hd : d.val + (k-d.val) = k := by have := d.isLt; omega
      have hBd := hB d
      have hQ : 0 ≤ Q := by unfold Q; positivity
      refine ⟨h.1,h.2.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
      calc
        _ ≤ (2:ℝ)^(k+1) * (8*Q) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
        _ = _ := by simp only [Q,Dp,hd,sub_eq_add_neg,mul_assoc]
    exact g2_top_sum_cost I (fun d => V d i v) Dp (μ := μ)
      (a := t ^ (-(3:ℝ))) (b := t ^ ((k:ℝ) + -ε)) (Real.rpow_nonneg ht.le _)
      (fun d _ => (slot d).1) (fun d _ => (slot d).2)

end ThermalCrystals.Ground
