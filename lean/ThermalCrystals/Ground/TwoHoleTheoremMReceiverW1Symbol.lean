import ThermalCrystals.Ground.TwoHoleTailWeightSymbols

/-! # The IMS cost of the four weights on the wider kinetic chart -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

private theorem m1_slot_sq (w : TwoHoleWeightW1) (f s u v : ℝ) (hs : 1 ≤ s) :
    let p := w.exponents.1
    let q := w.exponents.2
    (f ^ p * (q * s ^ (q-1) * v) + s ^ q * (p * f ^ (p-1) * u))^2 ≤ v^2 + u^2 := by
  cases w with
  | one => simpa [TwoHoleWeightW1.exponents] using add_nonneg (sq_nonneg v) (sq_nonneg u)
  | countOne =>
    simp only [TwoHoleWeightW1.exponents, Real.rpow_zero, sub_self, zero_mul, mul_zero,
      one_mul, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg u)
  | field =>
    simp only [TwoHoleWeightW1.exponents, Real.rpow_zero, sub_self, zero_mul, mul_zero,
      one_mul, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg v)
  | countHalf =>
    simp only [TwoHoleWeightW1.exponents, Real.rpow_zero, zero_mul, mul_zero, one_mul, add_zero]
    have h : s ^ ((1:ℝ)/2-1) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hs (show (1:ℝ)/2-1 ≤ 0 by norm_num)).trans_eq
        (Real.rpow_zero _)
    have a := Real.rpow_nonneg (zero_le_one.trans hs) ((1:ℝ)/2-1)
    have c : ((1:ℝ)/2 * s ^ ((1:ℝ)/2-1)) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)/2 * s ^ ((1:ℝ)/2-1))
        (show (1:ℝ)/2 * s ^ ((1:ℝ)/2-1) ≤ 1 by linarith) 2
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg v) c).trans (le_add_of_nonneg_right (sq_nonneg _))

namespace GroundCell

/-- The derivative of any one of the four weights costs one count.
The field and full count weights do not need an extra half power. -/
theorem m1_weight_first_sq_le {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (o : ℝ) :
    ∃ B ≥ (0:ℝ), ∃ N : ℕ, ∀ l ≥ N, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
      (c R : Phys) (Z ζ : ℝ) (w : TwoHoleWeightW1) (q : SectorConfig (M.q*l^3-2)),
      (∑ i, ∑ j, ((first (E.twoHoleWeightFn_smooth η hη c R Z ζ o
        w.exponents.1 w.exponents.2)).d i j q)^2) ≤ B * twoHoleCountFn (M := M) (hl := hl) c R
          (fun i => (q i).1) := by
  obtain ⟨B,hB,N,cost⟩ := norming_physical_pair_cost Λ η hη o o
  refine ⟨B,hB,N,?_⟩
  intro l hlN hl E c R Z ζ w q
  let S := Λ.supercell l hl
  have hI := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c Z).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall c o)
  have hJ := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη R ζ).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall R o)
  have hM : ContDiff ℝ 1 (lift S (E.twoHoleFieldFn η c R Z ζ o)) :=
    patchAmplitude_smooth E.cell.green_eq η hI hJ (isCompact_closedBall _ _) (isCompact_closedBall _ _)
  have hS : ContDiff ℝ 1 (lift S (twoHoleCountFn (M := M) (hl := hl) c R)) :=
    countSmooth S l (cellPoint S c) (cellPoint S R) (M.q*l^3-2)
  have pair := cost l hlN hl E.cell.green_eq c R (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    Subset.rfl Subset.rfl hI hJ q
  refine le_trans ?_ ((pair_sum_eq (first hS) (first hM) q).symm.trans_le pair)
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have derivative := rpow_mul_first_eq (p := w.exponents.1) (r := w.exponents.2) hM hS
    (E.twoHoleWeightFn_smooth η hη c R Z ζ o w.exponents.1 w.exponents.2)
    (E.one_le_twoHoleFieldFn η c R Z ζ o) (fun _ => one_le_twoHoleCountMajorant ..) i j q
  exact (congrArg (fun x : ℝ => x^2) derivative).trans_le
    (m1_slot_sq w _ _ _ _ (one_le_twoHoleCountMajorant ..))

/-- Wider observation for the IMS loss at the weighted gate. Its two summands
are first-lift weights at the same observation radius. -/
def m1WideRep {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o δ : ℝ) (w : TwoHoleWeightW1) : Rep (M.q*l^3-2) :=
  twoHoleMaskRep (M := M) (hl := hl) c R δ *
    (E.twoHoleWeightRep η hη c R Z ζ o w.exponents.1 w.exponents.2 +
      E.twoHoleWeightRep η hη c R Z ζ o 0 1)

private theorem m1_product_bound {m m' w s b k dm dw : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ m') (hw : 0 ≤ w) (hs : 1 ≤ s) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (grad : dm ≤ k*m'^2) (weight : dw ≤ b*s) :
    2*w^2*dm + 2*m^2*dw ≤ 2*(k+b)*(m'*(w+s))^2 := by
  have ps := zero_le_one.trans hs
  have pm := hm.trans hm'
  have wle := pow_le_pow_left₀ hw (le_add_of_nonneg_right ps : w ≤ w+s) 2
  have sle : s ≤ (w+s)^2 := by
    exact (show s ≤ s^2 by nlinarith).trans
      (pow_le_pow_left₀ ps (le_add_of_nonneg_left hw) 2)
  have p := mul_le_mul (pow_le_pow_left₀ hm hm' 2) sle ps (sq_nonneg _)
  have q := mul_le_mul_of_nonneg_left wle (sq_nonneg m')
  refine (add_le_add (mul_le_mul_of_nonneg_left grad (by positivity : 0 ≤ 2*w^2))
    (mul_le_mul_of_nonneg_left weight (by positivity : 0 ≤ 2*m^2))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left p hb, mul_le_mul_of_nonneg_left q hk]

set_option maxHeartbeats 1200000 in
/-- Physical width 2δ, with a uniform constant paid on the width δ
kinetic column. The supercell scale cancels before integration. -/
theorem m1_gate_first_sq_le {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (o δ : ℝ) (hδ : 0 < δ) :
    ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ l ≥ N, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
      (c R : Phys) (Z ζ : ℝ) (w : TwoHoleWeightW1) (q : SectorConfig (M.q*l^3-2)),
      (∑ i, ∑ j, ((E.twoHoleGateFirst η hη c R Z ζ o w.exponents.1
        w.exponents.2 δ 2).d i j q)^2) ≤ 2*C*(E.m1WideRep η hη c R Z ζ o δ w q)^2 := by
  obtain ⟨B,hB,N,wt⟩ := m1_weight_first_sq_le M η hη o
  obtain ⟨H,hH,mask⟩ := twoHoleSmoothFirstDerivatives_bound
  let k := H * ‖toCoordCLM Λ‖^2 / (2*δ)^2
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨k+B,add_nonneg hk hB,N,?_⟩
  intro l hlN hl E c R Z ζ w q
  let S := Λ.supercell l hl
  let n := M.q*l^3-2
  let σ := (2*δ)/(l:ℝ)
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have hp : 0 < σ := by unfold σ; positivity
  let D := twoHoleSmoothFirstDerivatives S n (cellPoint S c) (cellPoint S R) σ
  let F := first (E.twoHoleWeightFn_smooth η hη c R Z ζ o w.exponents.1 w.exponents.2)
  let m := twoHoleSmoothRep n (cellPoint S c) (cellPoint S R) σ q
  let m' := twoHoleSmoothRep n (cellPoint S c) (cellPoint S R) (σ/2) q
  let W := E.twoHoleWeightRep η hη c R Z ζ o w.exponents.1 w.exponents.2 q
  let s := twoHoleCountFn (M := M) (hl := hl) c R (fun i => (q i).1)
  have hs : 1 ≤ s := one_le_twoHoleCountMajorant ..
  have hw : 0 ≤ W := (E.twoHoleWeightRep_le_half η hη c R Z ζ o w.exponents.1 w.exponents.2 q).1
  have bm : (∑ i, ∑ j, (D.d i j q)^2) ≤ k*m'^2 := by
    apply twoHoleSmoothFirst_dom S n _ _ hp hk
    intro z
    have h := mask Λ l hl n (cellPoint S c) (cellPoint S R) σ hp z
    rwa [show (l:ℝ) * σ = 2*δ by unfold σ; field_simp] at h
  have wid : E.m1WideRep η hη c R Z ζ o δ w q = m' * (W+s) := by
    have e : E.twoHoleWeightRep η hη c R Z ζ o 0 1 q = s := by
      change E.twoHoleFieldFn η c R Z ζ o (fun i => (q i).1) ^ (0:ℝ) * s ^ (1:ℝ) = s
      rw [Real.rpow_zero, Real.rpow_one, one_mul]
    simp only [m1WideRep, ContinuousMap.mul_apply, ContinuousMap.add_apply, e,
      twoHoleMaskRep, show δ / (l:ℝ) = σ/2 by unfold σ; ring]
    <;> rfl
  rw [wid]
  have each (i : Fin n) (j : Fin 3) :
      ((E.twoHoleGateFirst η hη c R Z ζ o w.exponents.1 w.exponents.2 δ 2).d i j q)^2 ≤
        2*W^2*(D.d i j q)^2 + 2*m^2*(F.d i j q)^2 := by
    change (((twoHoleSmoothFirstDerivatives S n (cellPoint S c) (cellPoint S R)
      ((8*δ/(2:ℝ)^2)/(l:ℝ))).d i j q) * W + twoHoleSmoothRep n (cellPoint S c)
        (cellPoint S R) ((8*δ/(2:ℝ)^2)/(l:ℝ)) q * F.d i j q)^2 ≤ _
    rw [show 8*δ / (2:ℝ)^2 = 2*δ by ring]
    change (D.d i j q * W + m * F.d i j q)^2 ≤ _
    nlinarith only [sq_nonneg (D.d i j q * W - m * F.d i j q)]
  have total := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  exact total.trans (m1_product_bound (twoHoleSmoothRep_nonneg n _ _ σ q)
    (twoHoleSmoothRep_le_half n _ _ hp q) hw hs hB hk bm (wt l hlN hl E c R Z ζ w q))

end GroundCell
end ThermalCrystals.Ground
