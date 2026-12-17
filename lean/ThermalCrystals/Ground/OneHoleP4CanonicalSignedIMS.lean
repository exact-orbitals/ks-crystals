import ThermalCrystals.Ground.OneHoleOccupiedTagChart
import ThermalCrystals.Ground.OneHoleOccupiedTagAntisymmetry

/-! # The signed occupied fourth-moment estimate at the canonical tag -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic OneHoleOccupiedField SpectatorSymbol Transport
open private countWeight_bounds integrable_norm_sq from ThermalCrystals.Ground.SpectatorForm
open private quotient from ThermalCrystals.Ground.GenericMultiplierPeriodicSymbol

private theorem electronField_tagJoin {S : Lattice} {N n : ℕ} (hN : N = n+1)
    {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear) (θ : Cell)
    (p : Cell × Fin 2) (q : SectorConfig n) :
    neutralField S G η (List.ofFn fun i => ((-1 : ℝ), (tagJoin hN (p,q) i).1)) θ =
      neutralField S G η ((List.ofFn fun i => ((-1 : ℝ), (q i).1)) ++ [((-1 : ℝ), p.1)]) θ := by
  subst N
  rw [List.ofFn_succ]
  have h0 : (tagJoin (rfl : n+1=n+1) (p,q) 0).1 = p.1 := by simp [tagJoin_apply]
  have hs (i : Fin n) : (tagJoin (rfl : n+1=n+1) (p,q) i.succ).1 = (q i).1 := by
    simp [tagJoin_apply]
  simp only [h0, hs]
  let A := [((-1 : ℝ), p.1)]
  let B := List.ofFn fun i => ((-1 : ℝ), (q i).1)
  change neutralField S G η (A ++ B) θ = neutralField S G η (B ++ A) θ
  rw [neutralField_superpose S hG, neutralField_superpose S hG, Pi.add_apply, Pi.add_apply, add_comm]

private theorem tagJoin_oneTagSpectatorSlot {N n : ℕ} (hN : N=n+1)
    (p : Cell × Fin 2) (q : SectorConfig n) (i : Fin n) :
    tagJoin hN (p,q) (oneTagSpectatorSlot hN i) = q i := by
  simp [tagJoin_apply, oneTagSpectatorSlot]

/-- Canonical-tag signed p=4 estimate in the full occupied configuration.
The two spectator Fubini identities are discharged using the actual gated
ket. The field symbol is supplied with its physical directional readout
and permutation invariance; the only geometry needed here is that the
original tag ball fits the chart and the cutoff vanishes on an open shell. -/
theorem evenMoment_canonical_signed_receiver_ims (pwr : ℕ) {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {b : ℝ} (hη : GreenSmear b η.profile) (t : ℝ) (ht : 0 < t) :
    ∃ a > (0 : ℝ), ∃ R' : ℝ, ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (k : ℕ) (_hk : E.weight k ≠ 0)
      (z u : Phys), ‖u‖ ≤ 1 → ∀ (σ : ℝ)
      (χ : Cell → ℝ) (Y : (Fin (M.q*l^3) → Cell) → ℝ)
      (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection (Λ.supercell l hl) x)))
      (hY : ContDiff ℝ 1 (lift (Λ.supercell l hl) Y)),
      (∀ q : Fin (M.q*l^3) → Cell, ∀ τ : Equiv.Perm (Fin (M.q*l^3)), Y (q ∘ τ) = Y q) →
      (∀ q : SectorConfig (M.q*l^3),
        ⟪neutralField (Λ.supercell l hl) E.cell.green η (List.ofFn fun j => ((-1 : ℝ), (q j).1))
          (greenProjection (Λ.supercell l hl) z), u⟫_ℝ = σ * Y (fun j => (q j).1)) →
      ChartFits (Λ.supercell l hl) t →
      ∀ ε > (0 : ℝ),
      (∀ θ ∉ radialCoreBall (Λ.supercell l hl) z t, χ θ = 0) →
      (∃ O : Set Phys, IsOpen O ∧
        (∀ y : Phys, t ≤ ‖y-z‖ → ‖y-z‖ ≤ t+ε → y ∈ O) ∧
        (∀ y ∈ O, χ (greenProjection (Λ.supercell l hl) y) = 0)) →
      let S := Λ.supercell l hl;
      let hN := particles_succ M hl;
      let μ := fermionConfigMeasure S (M.q*l^3);
      let w := mult S (evenMomentGate pwr hχ hY (tagSlot hN) σ) (E.cell.ψ k);
      let v := fun q : SectorConfig (M.q*l^3) => fun i => q (oneTagSpectatorSlot hN i);
      a * (∫ q, (σ * Y (fun j => (q j).1)) * ‖w q‖ ^ 2 ∂μ) +
        (1/4 : ℝ) * ∑ j, ‖hardySectorGradient S w (tagSlot hN) j‖ ^ 2 ≤
        (1/2 : ℝ) * ∑ j, ∑ d, ‖mult S ((evenMomentGateFirst pwr hχ hY (tagSlot hN) σ).d j d) (E.cell.ψ k)‖ ^ 2 +
          C * ‖w‖ ^ 2 + K * (∫ q, (1+taggedCount (radialCoreBall S z R') (v q)) ^ 2 * ‖w q‖ ^ 2 ∂μ) := by
  obtain ⟨a', ha', Rₚ', R'', L₀', K', hK', hR', hrecv⟩ :=
    signedReceiver_integrated_on_tagBall M η hη t ht.le
  obtain ⟨C', hC', hpay'⟩ := evenMoment_occupied_ims_pays_tagPole pwr M Rₚ' t hR' ht
  refine ⟨a', ha', R'', L₀', K', hK', C', hC', ?_⟩
  intro l hl hL E k hk z u hu σ χ Y hχ hY hperm hread hfit ε hε hout hshell S hN μ w v
  let g := evenMomentGate pwr hχ hY (tagSlot hN) σ
  let D := evenMomentGateFirst pwr hχ hY (tagSlot hN) σ
  let ν := (volume : Measure Phys).restrict (closedBall z t)
  let A (y : Phys) := occupiedTagColumn hN w (greenProjection S y)
  have hw : sectorMemH1 S w := (D.mult_H1 _ (E.cell.graph k).memH1).1
  have hanti := evenMoment_canonical_tagSlice_mem_fermionSpace pwr hN (E.member_fermion k) hχ hY hperm σ
  have hs : ∀ᵐ q ∂μ, (q (tagSlot hN)).1 ∉ radialCoreBall S z t → w q = 0 := by
    filter_upwards [mult_ae S g (E.cell.ψ k)] with q hq hθ
    change mult S g (E.cell.ψ k) q = 0
    rw [hq]
    have hg : g q = 0 := by
      change evenMomentSymbol pwr χ Y (tagSlot hN) σ (fun j => (q j).1) = 0
      simp only [evenMomentSymbol_eq_product, p4Symbol, hout _ hθ, zero_mul]
    simp [hg]
  obtain ⟨hpot, _⟩ := E.occupied_configuration_ims hk D
  obtain ⟨hp, HI⟩ := hpay' l hl E k hk z (tagSlot hN) σ χ Y hχ hY ε hε hout hshell
  obtain ⟨hdom, hSI, hPI, hSe, hPe⟩ :=
    occupiedTagBall_spectatorForm_and_pole E w hw Rₚ' t ht.le z hfit hanti hpot hs hp
  let F (q : SectorConfig (M.q*l^3)) := σ * Y (fun j => (q j).1)
  have hcont : Continuous Y := (quotient S (M.q*l^3)).isQuotientMap.continuous_iff.mpr hY.continuous
  have hFc : Continuous F :=
    continuous_const.mul (hcont.comp (continuous_pi fun j => continuous_fst.comp (continuous_apply j)))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
  have hFi : Integrable (fun q => F q * ‖w q‖ ^ 2) μ :=
    (integrable_norm_sq w).bdd_mul hFc.aestronglyMeasurable (ae_of_all _ fun q => hB q (mem_univ q))
  obtain ⟨hfI, hfe⟩ := occupiedTagBall_weighted hN w ht.le hfit z hs F hFi
  have hfread (y : Phys) : tagSectionElectronPairing E η y z u (A y) =
      ∫ p, F (tagJoin hN ((greenProjection S y,p.2.1),p.2.2)) * ‖A y p‖ ^ 2
        ∂columnMeasure S (spectators M l) := by
    unfold tagSectionElectronPairing
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change ⟪neutralField S E.cell.green η
        ((List.ofFn fun i => ((-1 : ℝ), (p.2.2 i).1)) ++ [((-1 : ℝ), greenProjection S y)])
        (greenProjection S z), u⟫_ℝ * ‖A y p‖ ^ 2 =
        F (tagJoin hN ((greenProjection S y, p.2.1), p.2.2)) * ‖A y p‖ ^ 2
      rw [← electronField_tagJoin hN E.cell.green_eq η (greenProjection S z)
        (greenProjection S y,p.2.1) p.2.2, hread]
  let U := radialCoreBall S z R''
  let L (q : SectorConfig (M.q*l^3)) := (1+taggedCount U (v q))^2
  have hLm : Measurable L :=
    (((measurable_taggedCount (measurableSet_radialCoreBall S z R'')).comp
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (oneTagSpectatorSlot hN j))).const_add 1).pow_const 2
  have hLi : Integrable (fun q => L q * ‖w q‖ ^ 2) μ := by
    refine (integrable_norm_sq w).bdd_mul (c := (1 + (spectators M l : ℝ))^2)
      hLm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (countWeight_bounds U (v q)).2
  obtain ⟨hcI, hce⟩ := occupiedTagBall_weighted hN w ht.le hfit z hs L hLi
  have hcRead (y : Phys) : countForm (radialCoreBall S z R'') (A y) =
      ∫ p, L (tagJoin hN ((greenProjection S y,p.2.1),p.2.2)) * ‖A y p‖ ^ 2
        ∂columnMeasure S (spectators M l) := by
    unfold countForm
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    have hh : v (tagJoin hN ((greenProjection S y,p.2.1),p.2.2)) = p.2.2 :=
      funext fun j => tagJoin_oneTagSpectatorSlot hN _ _ j
    change (1 + taggedCount U p.2.2)^2 * ‖A y p‖ ^ 2 =
      (1 + taggedCount U (v (tagJoin hN ((greenProjection S y,p.2.1),p.2.2))))^2 * ‖A y p‖ ^ 2
    rw [hh]
  have hfI' : Integrable (fun y => tagSectionElectronPairing E η y z u (A y)) ν :=
    hfI.congr (ae_of_all _ fun y => (hfread y).symm)
  have hcI' : Integrable (fun y => countForm (radialCoreBall S z R'') (A y)) ν :=
    hcI.congr (ae_of_all _ fun y => (hcRead y).symm)
  have hfe' : (∫ y, tagSectionElectronPairing E η y z u (A y) ∂ν) =
      ∫ q, F q * ‖w q‖ ^ 2 ∂μ :=
    (integral_congr_ae (ae_of_all _ hfread)).trans hfe
  have hce' : (∫ y, countForm (radialCoreBall S z R'') (A y) ∂ν) =
      ∫ q, L q * ‖w q‖ ^ 2 ∂μ :=
    (integral_congr_ae (ae_of_all _ hcRead)).trans hce
  have HF := hrecv l hl hL E z u hu A hdom hfI' hSI hPI hcI'
  rw [hSe, hPe, hfe', hce'] at HF
  change a' * (∫ q, F q * ‖w q‖ ^ 2 ∂μ) +
      (1/4 : ℝ) * ∑ j, ‖hardySectorGradient S w (tagSlot hN) j‖ ^ 2 ≤
    (1/2 : ℝ) * ∑ j, ∑ d, ‖mult S (D.d j d) (E.cell.ψ k)‖ ^ 2 +
      C' * ‖w‖ ^ 2 + K' * ∫ q, L q * ‖w q‖ ^ 2 ∂μ
  linear_combination HF + HI

end ThermalCrystals.Ground
