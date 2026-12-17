import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedDifference
import ThermalCrystals.Ground.PhysicalSecondTagLp

/-! # The finite coefficient cap for the same physical receiver field -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace ThermalCrystals.Ground.LiftRegularity

theorem receiver_line_difference_norm {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H]
    (b db : Phys → H) (e y : Phys) (h L : ℝ) (hL : 0 ≤ L) (cdb : Continuous db)
    (der : ∀ t ∈ Set.uIcc (0 : ℝ) h, HasLineDerivAt ℝ b (db (y + t • e)) (y + t • e) e)
    (cap : ∀ t ∈ Set.uIcc (0 : ℝ) h, ‖db (y + t • e)‖ ≤ L) :
    ‖h⁻¹ • (b (y + h • e) - b y)‖ ≤ L := by
  by_cases hh : h = 0
  · simp [hh, hL]
  let z (t : ℝ) := y + t • e
  have ci : IntervalIntegrable (fun t => db (z t)) volume 0 h :=
    (cdb.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _
  have dx (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) h) :
      HasDerivAt (fun r => b (z r)) (db (z t)) t := by
    have d := der t ht
    change HasDerivAt (fun r : ℝ => b (z t + r • e)) (db (z t)) (0 : ℝ) at d
    have d₀ : HasDerivAt (fun r : ℝ => b (z t + r • e)) (db (z t)) (t - t) := by
      simpa only [sub_self] using d
    convert d₀.comp_sub_const t t using 1
    ext r
    dsimp [z]
    rw [sub_smul]
    abel
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt dx ci
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := h) (f := fun t => db (z t))
    (fun t ht => cap t (uIoc_subset_uIcc ht))
  rw [integral] at bound
  have bound' : ‖b (y + h • e) - b y‖ ≤ L * |h| := by
    simpa [z] using bound
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  apply (inv_mul_le_iff₀ (abs_pos.mpr hh)).2
  simpa [mul_comm] using bound'

/-- The entire signed receiver segment stays inside the original open chart
for small steps whenever the translated older row can be nonzero there. -/
theorem eventually_receiver_segment_in_chart {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : Column 3 H) (e : Phys) {Ω C : Set Phys} (hΩ : IsOpen Ω) (hC : IsCompact C)
    (inside : C ⊆ Ω) (supp : ∀ᵐ y ∂volume, y ∉ C → u y = 0) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ y ∂volume,
      (LiftRegularity.translate (h • e) u) y ≠ 0 → ∀ t ∈ Set.uIcc (0 : ℝ) h, y + t • e ∈ Ω := by
  obtain ⟨δ, hδ, fit⟩ := hC.exists_cthickening_subset_open hΩ inside
  have near : ∀ᶠ h : ℝ in 𝓝 0, ‖h • e‖ < δ := by
    have ct : Continuous (fun h : ℝ => ‖h • e‖) := by fun_prop
    have lim : Tendsto (fun h : ℝ => ‖h • e‖) (𝓝 0) (𝓝 0) := by simpa using ct.tendsto 0
    exact lim (gt_mem_nhds hδ)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds] with h hh
  have moved := (measurePreserving_add_right (volume : Measure Phys) (h • e)).quasiMeasurePreserving.ae supp
  filter_upwards [translate_ae (h • e) u, moved] with y hy hs
  change y + h • e ∉ C → u (y + h • e) = 0 at hs
  intro nz t ht
  have hyC : y + h • e ∈ C := by
    by_contra hn
    exact nz (hy.trans (hs hn))
  have atMost : |t - h| ≤ |h| := by
    rw [uIcc, mem_Icc] at ht
    by_cases hpos : 0 ≤ h
    · simp only [min_eq_left hpos, max_eq_right hpos] at ht
      rw [abs_of_nonneg hpos, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [ht.1]
    · have hn := (lt_of_not_ge hpos).le
      simp only [min_eq_right hn, max_eq_left hn] at ht
      rw [abs_of_nonpos hn, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
  have hd : dist (y + t • e) (y + h • e) ≤ δ := by
    rw [dist_eq_norm, show (y + t • e) - (y + h • e) = (t - h) • e by rw [sub_smul]; abel,
      norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right atMost (norm_nonneg _)).trans
      (by simpa only [norm_smul, Real.norm_eq_abs] using hh.le)
  exact fit (mem_cthickening_of_dist_le _ _ δ C hyC hd)

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity
attribute [local instance 2200] IsScalarTower.left
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
  {hN : M.q * l ^ 3 = n + 2} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
  {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : E.NormingExteriorForm hN g X Y δ C}

open ThermalCrystals.Ground.LiftRegularity (receiver_line_difference_norm)

set_option maxHeartbeats 750000 in
/-- For a finite receiver step staying on the physical open chart, the
actual zeroth coefficient difference has the first derivative cap. -/
theorem PhysicalSecondTagFields.receiver_seed_cap (F : PhysicalSecondTagFields Q a D K)
    (e y : Phys) (h : ℝ) (hK : 0 ≤ K 1)
    (inside : ∀ t ∈ Set.uIcc (0 : ℝ) h, y + t • e ∈ ball (0 : Phys) a) :
    ‖h⁻¹ • (F.op 0 Fin.elim0 (y + h • e) - F.op 0 Fin.elim0 y)‖ ≤ K 1 * ‖e‖ := by
  exact receiver_line_difference_norm (F.op 0 Fin.elim0) (F.op 1 (Fin.cons e Fin.elim0))
    e y h (K 1 * ‖e‖) (mul_nonneg hK (norm_nonneg _)) (F.continuous 1 _)
    (fun t ht => F.operator_line 0 Fin.elim0 e (inside t ht))
    (fun t _ => by simpa using F.bound 1 (Fin.cons e Fin.elim0) (y + t • e))

set_option maxHeartbeats 850000 in
/-- The energy quotient commutator uses the same gate. In the difference of
zeroth fields the reference pairing cancels, leaving only the two genuine
potential multipliers. This holds even for the bounded extensions. -/
theorem PhysicalSecondTagFields.receiver_seed_coefficient_cross
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a)
    (g₀ : ColumnIndex' n → ℝ) (A : Q.Carrier →L[ℝ] Q.Carrier)
    (acts : ∀ v, ⇑(Q.evaluation (A v)) =ᵐ[columnMeasure' (Λ.supercell l hl) n]
      fun p => (g₀ p : ℂ) * Q.evaluation v p)
    (e : Phys) (h : ℝ) :
    let V := receiverMatrixDifference (F.lp 0 Fin.elim0) e h
    ∀ᵐ y ∂volume, ∀ u v : Q.Carrier, inner ℝ (V y u) (A v) = inner ℝ (V y (A u)) v := by
  intro V
  let b := F.lp 0 Fin.elim0
  let op := F.op 0 Fin.elim0
  have original : ⇑b =ᵐ[volume] op := F.lp_ae 0 Fin.elim0
  have moved := (measurePreserving_add_right (volume : Measure Phys) (h • e)).quasiMeasurePreserving.ae_eq_comp original
  have zeroth (y : Phys) (u v : Q.Carrier) :
      inner ℝ (op y u) v = (inner ℂ u v).re + realMultiplierPair (Q.evaluation.restrictScalars ℝ)
        (E.secondTagPotentialJet hN g X Y 0 Fin.elim0 (chartClip a y)) u v := by
    rw [F.clip_pair]
    change secondTagFormPair Q u v _ = _
    exact F.matrix.value _ (mem_closedBall_zero_iff.mp (chartClip_mem ha y)) u v
  filter_upwards [receiverMatrixDifference_ae b e h, original, moved] with y hy h0 h1
  intro u v
  change b (y + h • e) = op (y + h • e) at h1
  change V y = h⁻¹ • (b (y + h • e) - b y) at hy
  rw [hy, h1, h0]
  have cross (z : Phys) := realMultiplierPair_mask (Q.evaluation.restrictScalars ℝ)
    (E.secondTagPotentialJet hN g X Y 0 Fin.elim0 (chartClip a z)) g₀ A acts u v
  simp only [smul_apply, sub_apply, real_inner_smul_left, inner_sub_left, zeroth, cross]
  ring

set_option maxHeartbeats 850000 in
/-- The physical coefficient cap and crossing for a compactly supported old
masked form row, with the support and chart chosen before the step. -/
theorem PhysicalSecondTagFields.receiver_seed_local_coefficient_data
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a) (hK : 0 ≤ K 1)
    (g₀ : ColumnIndex' n → ℝ) (A : Q.Carrier →L[ℝ] Q.Carrier)
    (acts : ∀ v, ⇑(Q.evaluation (A v)) =ᵐ[columnMeasure' (Λ.supercell l hl) n]
      fun p => (g₀ p : ℂ) * Q.evaluation v p)
    (e : Phys) (u : Column 3 H) {T : Set Phys} (cT : IsCompact T)
    (inside : T ⊆ ball (0 : Phys) a) (supp : ∀ᵐ y ∂volume, y ∉ T → u y = 0) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0,
      let V := receiverMatrixDifference (F.lp 0 Fin.elim0) e h
      (∀ᵐ y ∂volume, ∀ v θ : Q.Carrier, inner ℝ (V y v) (A θ) = inner ℝ (V y (A v)) θ) ∧
      (∀ᵐ y ∂volume, (LiftRegularity.translate (h • e) u) y ≠ 0 → ‖V y‖ ≤ K 1 * ‖e‖) := by
  filter_upwards [eventually_receiver_segment_in_chart u e isOpen_ball cT inside supp] with h hh
  refine ⟨F.receiver_seed_coefficient_cross ha g₀ A acts e h, ?_⟩
  let b := F.lp 0 Fin.elim0
  let op := F.op 0 Fin.elim0
  have original : ⇑b =ᵐ[volume] op := F.lp_ae 0 Fin.elim0
  have moved := (measurePreserving_add_right (volume : Measure Phys) (h • e)).quasiMeasurePreserving.ae_eq_comp original
  filter_upwards [receiverMatrixDifference_ae b e h, original, moved, hh] with y hy h0 h1 hs
  intro hn
  change b (y + h • e) = op (y + h • e) at h1
  change ‖receiverMatrixDifference b e h y‖ ≤ _
  rw [hy, h0, h1]
  exact F.receiver_seed_cap e y h hK (hs hn)

end ThermalCrystals.Ground.GroundCell
