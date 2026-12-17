import ThermalCrystals.Ground.OneHoleCompactReceiverPacket
import ThermalCrystals.Ground.OneHoleRadialReceiverBase

/-! # Signed receiver comparison on a fixed spectator section

The same radial base works for either sign. The zero-mass perturbation
extracts just the receiver-dependent tag potential, with no kinetic,
spectator-potential, or ground-energy term. -/

noncomputable section

open MeasureTheory Set Filter

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Subtracting the radial base from any positive receiver packet bounds
the negative of its zero-mass tag-potential pairing. The original receiver
is fixed before all observation centres, packets, and form-domain vectors.
The allowed perturbations include both signs of a bounded derivative packet
whenever the corresponding shifted radial base dominates it. -/
theorem signedReceiverPacket_tagPairing_le {Λ : Lattice} (M : NeutralMotif Λ)
    {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) (R B : ℝ) (hB : 0 ≤ B) :
    ∃ R' ≥ R, ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl), ∀ᵐ y : Phys, ∀ z : Phys,
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
      ∀ d : Phys → ℝ, Measurable d → (∃ D, ∀ t, |d t| ≤ D) →
      (∃ r, ∀ t, r ≤ ‖t‖ → d t = 0) → (∫ t, d t) = 0 →
      (∀ t, 0 ≤ η (z + t - y) + d t) → (∀ t, |η (z + t - y) + d t| ≤ B) →
      (∀ t, R ≤ ‖t‖ → η (z + t - y) + d t = 0) →
      let S := Λ.supercell l hl;
      -(∫ p, (∫ t, d t * tagPotential M l hl E.cell.green
           (greenProjection S (z + t)) p.2.2) * ‖v p‖ ^ 2 ∂columnMeasure S (spectators M l)) ≤
        E.spectatorForm (greenProjection S y) v +
          nuclearTruncField M l hl b (greenProjection S y) * ‖v‖ ^ 2 +
          K * countForm (radialCoreBall S z R') v := by
  obtain ⟨R', hRR, L₀, K, hK, hlow⟩ := compactReceiverPacket_lower M R B hB
  obtain ⟨hm, hbB, hbR⟩ := nuclearForm_smear_weight hη
  refine ⟨R', hRR, L₀, K, hK, fun l hl hL E => ?_⟩
  filter_upwards [E.radialReceiver_spectatorForm_le hη] with y hy
  intro z v hv d hdm hdB hdR hd0 hpos hsup hvan S
  let g (t : Phys) := η (z + t - y)
  have hgm : Measurable g := hm.comp ((measurable_const.add measurable_id).sub_const y)
  have hgi : Integrable g := by
    have heq : g = (η ∘ fun t => (z - y) + t) := by
      funext t
      dsimp [g]
      congr 1
      abel
    rw [heq]
    exact (measurePreserving_add_left (volume : Measure Phys) (z - y)).integrable_comp_of_integrable
      hη.integrable
  have hgt : ∫ t, g t = 1 := by
    have heq : ∫ t, g t = ∫ t, η t := by
      rw [← integral_add_left_eq_self η (z - y)]
      congr 1
      funext t
      dsimp [g]
      congr 1
      abel
    exact heq.trans hη.mass_one
  have hdi := integrable_receiverWeight hdm hdB hdR
  have hpacket := hlow l hl hL E y z v hv (fun t => g t + d t)
    (hgm.add hdm) hpos hsup hvan (by rw [integral_add hgi hdi, hgt, hd0, add_zero])
  let f (t : Phys) := E.spectatorForm (greenProjection S (z + t)) v
  have hmove : (fun t => g t * f t) =
      (fun t => η t * E.spectatorForm (greenProjection S (y + t)) v) ∘
        (fun t => (z - y) + t) := by
    funext t
    dsimp [g, f]
    rw [show z + t - y = z - y + t by abel, show y + (z - y + t) = z + t by abel]
  have hbasei := E.integrable_receiverAverage_spectatorForm hv y hm hbB hbR
  have hbaseIz : Integrable (fun t => g t * f t) := by
    rw [hmove]
    exact (measurePreserving_add_left (volume : Measure Phys) (z - y)).integrable_comp_of_integrable
      hbasei
  have hdIz := E.integrable_receiverAverage_spectatorForm hv z hdm hdB hdR
  have hbase : ∫ t, g t * f t ≤ E.spectatorForm (greenProjection S y) v +
      nuclearTruncField M l hl b (greenProjection S y) * ‖v‖ ^ 2 := by
    rw [hmove]
    have heq := integral_add_left_eq_self (μ := (volume : Measure Phys))
      (fun s => η s * E.spectatorForm (greenProjection S (y + s)) v) (z - y)
    exact heq.le.trans ((hy v hv).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (radialReceiverNuclearCorrection_le hη le_rfl y) (sq_nonneg ‖v‖))))
  change -K * countForm (radialCoreBall S z R') v ≤ ∫ t, (g t + d t) * f t at hpacket
  simp only [add_mul] at hpacket
  rw [integral_add hbaseIz hdIz] at hpacket
  have hpert := E.integral_receiverAverage_spectatorForm hv z hdm hdB hdR
  rw [hd0, zero_mul, zero_mul, zero_add, add_zero] at hpert
  change ∫ t, d t * f t = _ at hpert
  rw [hpert] at hpacket
  linarith only [hpacket, hbase]

end ThermalCrystals.Ground
