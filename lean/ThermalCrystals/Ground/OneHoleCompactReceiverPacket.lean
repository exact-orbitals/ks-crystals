import ThermalCrystals.Ground.NuclearFormBound
import ThermalCrystals.Ground.TransportNuclearPotential

/-! # Local count bound for compact receiver packets

Prop N is used at one chart for each receiver. The chart poles are paid by
integrating a single finite sum, not by a pointwise bound or by multiplying
the spectator form by the multiplicity of the cover. -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private integrableOn_inv_norm_ball from ThermalCrystals.Ground.SmearKernel

private def receiverChartPole (r : ℝ) (t : Phys) : ℝ :=
  (ball (0 : Phys) r).indicator (fun s : Phys => 1 / ‖s‖) t

private theorem receiverChartPole_integrable (r : ℝ) :
    Integrable (receiverChartPole r) :=
  (integrableOn_inv_norm_ball r).integrable_indicator measurableSet_ball

private theorem receiverChartPole_nonneg (r : ℝ) (t : Phys) : 0 ≤ receiverChartPole r t :=
  indicator_nonneg (fun _ _ => by positivity) t

private theorem receiverCountBall_subset (S : Lattice)
    {z t c : Phys} {R a A : ℝ} (ht : ‖t‖ ≤ R) (hc : ‖z + t - c‖ ≤ a / 24)
    (ha : 0 ≤ a) (hA : a ≤ A) :
    radialCoreBall S c (2 * a) ⊆ radialCoreBall S z (R + 3 * A) := by
  apply image_mono
  intro u hu
  rw [mem_closedBall, dist_eq_norm] at hu ⊢
  have hcz := norm_add_le (c - (z + t)) t
  have heq : c - (z + t) + t = c - z := by abel
  rw [heq, norm_sub_rev c (z + t)] at hcz
  have huz := norm_add_le (u - c) (c - z)
  have heq' : u - c + (c - z) = u - z := by abel
  rw [heq'] at huz
  linarith

/-- A normalized nonnegative receiver packet is bounded below by the enlarged
local spectator count form. The threshold and cost are uniform in the packet's
centre, the particular chart centres, the original tag, and the section. Only
the finite list of chart radii has to be chosen in advance; the separation and
cover hypotheses concern the actual packet centre. -/
theorem compactReceiverPacket_lower_of_charts {Λ : Lattice} {M : NeutralMotif Λ}
    {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (x z : Phys) (R : ℝ) (c : ι → Phys),
      (∀ i, ChartSeparated M (c i) (a i)) →
      (∀ t : Phys, ‖t‖ < R → ∃ i, ‖z + t - c i‖ < a i / 24) →
      ∀ (v : ColumnSpace (Λ.supercell l hl) (spectators M l)),
      SpectatorFormDomain E (greenProjection (Λ.supercell l hl) x) v →
      ∀ w : Phys → ℝ, Measurable w → (∀ t, 0 ≤ w t) → (∀ t, |w t| ≤ B) →
      (∀ t, R ≤ ‖t‖ → w t = 0) → (∫ t, w t) = 1 →
      -K * countForm (radialCoreBall (Λ.supercell l hl) z (R + 3 * ∑ i, a i)) v ≤
        ∫ t, w t * E.spectatorForm (greenProjection (Λ.supercell l hl) (z + t)) v := by
  classical
  obtain ⟨D, hD, hN⟩ := nuclear_form_lower
  choose L hL using fun i : ι => hN (Λ := Λ) (ha i)
  let _ := M.fintypeSite
  let Q : ℝ := ∑ s : M.Site, M.charge s
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun s _ => (M.charge_pos s).le
  have hQc (c : Phys) : centreCharge M c ≤ Q := by
    rcases centreCharge_cases M c with ⟨p, _, hp⟩ | ⟨_, hp⟩
    · rw [hp]
      exact Finset.single_le_sum (f := M.charge) (fun s _ => (M.charge_pos s).le)
        (Finset.mem_univ p.1)
    · simpa [hp] using hQ
  let A : ℝ := ∑ i, a i
  let F : ℝ := ∑ i, D / (a i) ^ 2
  let P : ℝ := ∑ i, ∫ t, receiverChartPole (a i / 24) t
  have hF0 (i : ι) : 0 ≤ D / (a i) ^ 2 := div_nonneg hD (sq_nonneg _)
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ => hF0 i
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => integral_nonneg (receiverChartPole_nonneg _)
  refine ⟨∑ i, L i, F + B * Q * P, by positivity, ?_⟩
  intro l hl hLl E x z R c hc hcover v hv w hwm hw0 hwB hwR hw1
  let S := Λ.supercell l hl
  let U := radialCoreBall S z (R + 3 * A)
  let p (i : ι) (t : Phys) : ℝ := receiverChartPole (a i / 24) (z - c i + t)
  let G (t : Phys) : ℝ := ∑ i, p i t
  have hp0 (i : ι) (t : Phys) : 0 ≤ p i t := receiverChartPole_nonneg _ _
  have hpi (i : ι) : Integrable (p i) := by
    exact (measurePreserving_add_left (volume : Measure Phys) (z - c i)).integrable_comp_of_integrable
      (receiverChartPole_integrable _)
  have hGi : Integrable G := integrable_finsetSum _ fun i _ => hpi i
  have hG : ∫ t, G t = P := by
    rw [show (fun t => G t) = (fun t => ∑ i, p i t) from rfl,
      integral_finsetSum _ (fun i _ => hpi i)]
    exact Finset.sum_congr rfl fun i _ => integral_add_left_eq_self _ _
  have hUi : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  have hUv := countForm_nonneg U v
  have hvU := norm_sq_le_countForm hUi v
  have hreceiver : ∀ᵐ t : Phys, ∀ i : ι, ‖z + t - c i‖ < a i / 24 →
      -(D / (a i) ^ 2) * countForm (radialCoreBall S (c i) (2 * a i)) v ≤
        E.spectatorForm (greenProjection S (z + t)) v +
          centreCharge M (c i) / ‖z + t - c i‖ * ‖v‖ ^ 2 := by
    rw [ae_all_iff]
    intro i
    have hLi : L i ≤ l :=
      (Finset.single_le_sum (f := L) (fun j _ => Nat.zero_le (L j)) (Finset.mem_univ i)).trans hLl
    have h := (measurePreserving_add_left (volume : Measure Phys) z).quasiMeasurePreserving.ae
      (hL i l hl hLi E)
    filter_upwards [h] with t ht ht'
    exact (ht (c i) (hc i) ht').1 v (spectatorFormDomain_receiver E _ _ v hv)
  have hpoint : ∀ᵐ t : Phys,
      w t * (-F * countForm U v) - G t * (B * Q * countForm U v) ≤
        w t * E.spectatorForm (greenProjection S (z + t)) v := by
    filter_upwards [hreceiver] with t ht
    by_cases hz : w t = 0
    · simp only [hz, zero_mul, zero_sub, Left.neg_nonpos_iff]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => hp0 i t) (by positivity)
    have htr : ‖t‖ < R := lt_of_not_ge fun hr => hz (hwR t hr)
    obtain ⟨i, htc⟩ := hcover t htr
    have haA : a i ≤ A := Finset.single_le_sum (f := a) (fun j _ => (ha j).le)
      (Finset.mem_univ i)
    have hsmall := countForm_mono (measurableSet_radialCoreBall S (c i) (2 * a i)) hUi
      (receiverCountBall_subset S htr.le htc.le (ha i).le haA) v
    have hFi : D / (a i) ^ 2 ≤ F :=
      Finset.single_le_sum (fun j _ => hF0 j) (Finset.mem_univ i)
    have hcc := mul_le_mul hFi hsmall (countForm_nonneg _ v) hF
    have hlower := ht i htc
    have hpform : p i t = 1 / ‖z + t - c i‖ := by
      have heq : z - c i + t = z + t - c i := by abel
      change receiverChartPole _ (z - c i + t) = _
      rw [heq, receiverChartPole, indicator_of_mem]
      simpa only [mem_ball, dist_zero_right] using htc
    have hpG : p i t ≤ G t :=
      Finset.single_le_sum (fun j _ => hp0 j t) (Finset.mem_univ i)
    have hleft := mul_le_mul_of_nonneg_left hlower (hw0 t)
    have hcount := mul_le_mul_of_nonneg_left hcc (hw0 t)
    have hwt : w t ≤ B := (le_abs_self _).trans (hwB t)
    have hwp := mul_le_mul hwt (hQc (c i)) (centreCharge_nonneg M _) hB
    have hnorm := mul_le_mul hwp hvU (sq_nonneg ‖v‖) (mul_nonneg hB hQ)
    have hpay := mul_le_mul hpG hnorm (mul_nonneg (mul_nonneg (hw0 t) (centreCharge_nonneg M _)) (sq_nonneg _)) (Finset.sum_nonneg fun j _ => hp0 j t)
    rw [hpform] at hpay
    simp only [div_eq_mul_inv, one_mul] at hleft hcount hpay
    linear_combination hleft + hcount + hpay
  have hwI := integrable_receiverWeight hwm ⟨B, hwB⟩ ⟨R, hwR⟩
  have h := integral_mono_ae ((hwI.mul_const (-F * countForm U v)).sub (hGi.mul_const _))
    (E.integrable_receiverAverage_spectatorForm hv z hwm ⟨B, hwB⟩ ⟨R, hwR⟩) hpoint
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hwI.mul_const _) (hGi.mul_const _), integral_mul_const,
    integral_mul_const, hw1, one_mul, hG] at h
  convert h using 1
  ring


open private exists_cube_add_latticeVector greenLatticeVector_add from
  ThermalCrystals.Ground.TransportNuclearPotential

private theorem receiverChartSeparated_translate {Λ : Lattice} {M : NeutralMotif Λ}
    {c : Phys} {a : ℝ} (hc : ChartSeparated M c a) (n : Fin 3 → ℤ) :
    ChartSeparated M (c + greenLatticeVector Λ n) a := by
  rintro ⟨s, m⟩
  have hshift :
      crystalNucleus M ⟨s, m - n⟩ + greenLatticeVector Λ n = crystalNucleus M ⟨s, m⟩ := by
    change (M.site s + greenLatticeVector Λ (m - n)) + greenLatticeVector Λ n =
      M.site s + greenLatticeVector Λ m
    rw [add_assoc, ← greenLatticeVector_add, sub_add_cancel]
  rw [← hshift]
  rcases hc ⟨s, m - n⟩ with he | h
  · exact Or.inl (congrArg (· + greenLatticeVector Λ n) he)
  · exact Or.inr (by rwa [add_sub_add_right_eq_sub])

/-- The local count bound for normalized nonnegative receiver packets of a
fixed support radius and uniform amplitude. A finite cover of the padded
primitive cell, translated as a whole, works at every observation centre.
No geometry or exceptional set is required of the original tag. -/
theorem compactReceiverPacket_lower {Λ : Lattice} (M : NeutralMotif Λ)
    (R B : ℝ) (hB : 0 ≤ B) :
    ∃ R' ≥ R, ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (x z : Phys)
      (v : ColumnSpace (Λ.supercell l hl) (spectators M l)),
      SpectatorFormDomain E (greenProjection (Λ.supercell l hl) x) v →
      ∀ w : Phys → ℝ, Measurable w → (∀ t, 0 ≤ w t) → (∀ t, |w t| ≤ B) →
      (∀ t, R ≤ ‖t‖ → w t = 0) → (∫ t, w t) = 1 →
      -K * countForm (radialCoreBall (Λ.supercell l hl) z R') v ≤
        ∫ t, w t * E.spectatorForm (greenProjection (Λ.supercell l hl) (z + t)) v := by
  classical
  let T := fromCoord Λ '' Icc (0 : Fin 3 → ℝ) 1
  have hT : IsCompact T := isCompact_Icc.image (continuous_fromCoord Λ)
  obtain ⟨H, hHT⟩ := hT.isBounded.subset_closedBall (0 : Phys)
  choose a ha hsep using exists_chartSeparated M
  obtain ⟨s, hcover⟩ := (isCompact_closedBall (0 : Phys) (H + R)).elim_finite_subcover
    (fun c : Phys => ball c (a c / 24)) (fun _ => isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y, mem_ball_self (div_pos (ha y) (by norm_num))⟩)
  let a' (i : ↥s) := a i.val
  obtain ⟨L₀, K, hK, hlow⟩ :=
    compactReceiverPacket_lower_of_charts (M := M) a' (fun i => ha i.val) B hB
  have ha' : 0 ≤ ∑ i, a' i := Finset.sum_nonneg fun i _ => (ha i.val).le
  refine ⟨R + 3 * ∑ i, a' i, by linarith, L₀, K, hK, ?_⟩
  intro l hl hL E x z v hv w hwm hw0 hwB hwR hw1
  obtain ⟨q, hq, n, hz⟩ := exists_cube_add_latticeVector (Λ := Λ) z
  let c (i : ↥s) := i.val + greenLatticeVector Λ n
  refine hlow l hl hL E x z R c
    (fun i => receiverChartSeparated_translate (hsep i.val) n) ?_ v hv w hwm hw0 hwB hwR hw1
  intro t ht
  have hqH : ‖fromCoord Λ q‖ ≤ H := by
    simpa only [mem_closedBall, dist_zero_right] using hHT ⟨q, hq, rfl⟩
  have hqt : fromCoord Λ q + t ∈ closedBall (0 : Phys) (H + R) := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add hqH ht.le)
  obtain ⟨ci, hci, hcit⟩ := mem_iUnion₂.mp (hcover hqt)
  refine ⟨⟨ci, hci⟩, ?_⟩
  have htrans : z + t - c ⟨ci, hci⟩ = fromCoord Λ q + t - ci := by
    dsimp [c]
    rw [hz]
    abel
  rw [htrans]
  simpa only [a', mem_ball, dist_eq_norm] using hcit

end ThermalCrystals.Ground
