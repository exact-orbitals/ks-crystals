import ThermalCrystals.Ground.EmptyShellGreen
import ThermalCrystals.PhysicalSpectatorLocalDonorHamiltonian
import ThermalCrystals.GibbsFarField

/-! # Physical radial packet graph on an embedded shell -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open BlobBudget PhysicalBoundary PhysicalSpectator

/-- The spin-selected image of a physical shell about the receiver. -/
def shellPacketCore (S : Lattice) (z : Cell) (spin : Fin 2) (A : Set Phys) :
    Set (Cell × Fin 2) := {p | p.2 = spin ∧ z - p.1 ∈ greenProjection S '' A}

open private greenTileRep from ThermalCrystals.GreenSmearing
open private derivative_coeff from ThermalCrystals.PhysicalSpectatorLocalDonorHamiltonian

private theorem periodized_zero_off {S : Lattice} {A : Set Phys} {f : Phys → ℝ}
    (supp : Function.support f ⊆ A) {θ : Cell} (hθ : θ ∉ greenProjection S '' A) :
    periodizedSmear S f θ = 0 := by
  rw [← greenPeriodize_eq_periodizedSmear]
  unfold greenPeriodize
  have each (i : Fin 3 → ℤ) : f (greenTileRep S i θ) = 0 :=
    by_contra fun h => hθ ⟨_, supp h, greenProjection_greenTileRep S i θ⟩
  simp [each]

private theorem compact_packet_kinetic_formula (S : Lattice) {f : Phys → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (spin : Fin 2) (z : Cell) :
    let U := compactProfile S hf hc
    let D j := compactProfile S (jet_smooth (jet_smooth hf j) j) (jet_compact (jet_compact hc j) j)
    let G : DonorProfile := (-1/2 : ℂ) • ∑ j : Fin 3, D j
    let m := donorSpinLift S spin (donorTranslate U z)
    ∃ H : sectorMemH2 S (oneElectron S m),
      probeKinOp S m H = donorSpinLift S spin (donorTranslate G z) := by
  intro U D G m
  apply translated_packet_kinetic_graph
  intro k
  have freq j : coeff (D j) k = (-(S.momentum 0 k j : ℂ)^2) * coeff U k := by
    rw [show coeff (D j) k = _ from derivative_coeff S (jet_smooth hf j) (jet_compact hc j) j k,
      derivative_coeff S hf hc]
    linear_combination (S.momentum 0 k j : ℂ)^2 * coeff U k * Complex.I_sq
  let χ := UnitAddTorus.mFourier (-k)
  have sum (θ : Cell) : χ θ * G θ = (-1/2 : ℂ) * ∑ j, (χ θ * D j θ) := by
    simp [G, Finset.mul_sum]; ring
  change (∫ θ, χ θ * G θ ∂μcell) = _
  simp_rw [sum]
  have hi (j : Fin 3) : Integrable (fun θ => χ θ * D j θ) μcell :=
    (χ.continuous.mul (D j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hi j)]
  change (-1/2 : ℂ) * (∑ j, coeff (D j) k) = _
  simp_rw [freq]
  simp [Lattice.kin, Fin.sum_univ_three]
  ring

open private reflected_coeff from ThermalCrystals.PhysicalSpectatorLocalDonorGraph
open private norm_translated_compact from ThermalCrystals.PhysicalSpectatorLocalDonorHamiltonian

private theorem packet_energy (S : Lattice) {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {b : ℝ} (fit : b < greenInjectivityRadius S)
    (supp : Function.support ψ ⊆ closedBall 0 b) (spin : Fin 2) (z : Cell) :
    let f := donorSpinLift S spin (donorTranslate (compactProfile S hs hc) z)
    ∀ H : sectorMemH2 S (oneElectron S f), (inner ℂ f (probeKinOp S f H)).re =
      (1/2 : ℝ) * ∑ j : Fin 3, ∫ x, (packetAxisDerivative ψ j x)^2 := by
  intro f H
  let U := compactProfile S hs hc
  let d j := packetAxisDerivative ψ j
  let D j := compactProfile S (jet_smooth hs j) (jet_compact hc j)
  let m j := donorSpinLift S spin (donorTranslate (D j) z)
  let T : OneMode S →ₗᵢ[ℂ] SpaceSpinL2 S 1 :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_piUnique (fun _ : Fin 1 => spaceSpinMeasure S))
  have grad (j : Fin 3) : hardySectorGradient S (oneElectron S f) 0 j = -oneElectron S (m j) := by
    apply GibbsNonvacuity.eq_of_sectorCoeff S
    intro t n
    rw [sectorCoeff_hardySectorGradient S _ H.memH1]
    change _ = inner ℂ _ (-oneElectron S (m j))
    rw [inner_neg_right]
    change _ = -sectorCoeff S (oneElectron S (donorSpinLift S spin (donorTranslate (D j) z))) t n
    change sectorGradFactor S 0 j n * sectorCoeff S (oneElectron S (donorSpinLift S spin
      (donorTranslate U z))) t n = _
    rw [oneElectron_spin_coeff, oneElectron_spin_coeff, reflected_coeff, reflected_coeff,
      show coeff (D j) (-(n 0)) = _ from derivative_coeff S hs hc j _]
    have neg : S.momentum 0 (-(n 0)) = -S.momentum 0 (n 0) := by
      funext i
      simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    rw [neg]
    simp only [sectorGradFactor, Pi.neg_apply, Complex.ofReal_neg]
    ring
  have each j : ‖hardySectorGradient S (oneElectron S f) 0 j‖ ^ 2 = ∫ x, (d j x)^2 := by
    have supports : Function.support (d j) ⊆ closedBall 0 b := (subset_tsupport _).trans
      ((tsupport_fderiv_apply_subset (f := ψ) ℝ _).trans (closure_minimal supp isClosed_closedBall))
    have hnorm := norm_translated_compact S (jet_smooth hs j) (jet_compact hc j) fit supports spin z
    rw [grad, norm_neg, show oneElectron S (m j) = T (m j) from rfl, T.norm_map]
    exact (congrArg (· ^ 2) hnorm).trans (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _))
  have Htotal := hardySectorGradient_total S _ H.memH1
  rw [Fin.sum_univ_one, sectorKin_eq_inner_kinOp S _ _ H.memH1 H,
    ← oneElectron_probeKinOp S f H] at Htotal
  change _ = 2 * (inner ℂ (T f) (T _)).re at Htotal
  simp only [T.inner_map_map, each] at Htotal
  change _ = _ * ∑ j, ∫ x, (d j x)^2
  linarith

/-- A Euclidean unit profile transfers to the radial-density predicate.
The physical packet and its free Hamiltonian vanish off the same closed shell,
and the kinetic estimate is uniform in the lattice and the receiver. -/
theorem shellPacket_of_profile {b : ℝ} (hb : 0 < b) {A : Set Phys} (closed : IsClosed A)
    (inside : A ⊆ ball 0 b) {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (rad : ∀ x y : Phys, ‖x‖ = ‖y‖ → ψ x = ψ y) (supp : Function.support ψ ⊆ A)
    (unit : (∫ x, ψ x ^ 2) = 1) (S : Lattice) (fit : b < greenInjectivityRadius S)
    (spin : Fin 2) (z : Cell) :
    ∃ (f : OneMode S) (H : sectorMemH2 S (oneElectron S f)),
      IsRadialPacket S z b (fun x => ψ x ^ 2) f ∧ ‖f‖ = 1 ∧
      (∀ᵐ p ∂spaceSpinMeasure S, p ∉ shellPacketCore S z spin A → f p = 0) ∧
      (∀ᵐ p ∂spaceSpinMeasure S, p ∉ shellPacketCore S z spin A → probeKinOp S f H p = 0) ∧
      (inner ℂ f (probeKinOp S f H)).re =
        (1/2 : ℝ) * ∑ j : Fin 3, ∫ x, (packetAxisDerivative ψ j x)^2 := by
  let hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) b)
    (supp.trans (inside.trans ball_subset_closedBall))
  let U := compactProfile S hs hc
  let D j := compactProfile S (jet_smooth (jet_smooth hs j) j) (jet_compact (jet_compact hc j) j)
  let G : DonorProfile := (-1/2 : ℂ) • ∑ j : Fin 3, D j
  let f := donorSpinLift S spin (donorTranslate U z)
  obtain ⟨H, form⟩ := compact_packet_kinetic_formula S hs hc spin z
  have data : IsRadialPacket S z b (fun x => ψ x ^ 2) f := by
    apply isRadialPacket_of_periodizedSmear_rev S hb fit hs rad (supp.trans inside) unit spin z
    filter_upwards [donorSpinLift_ae S spin (donorTranslate U z)] with p hp
    change donorSpinLift S spin (donorTranslate U z) p = _
    rw [hp]
    split_ifs <;> simp [donorTranslate, U, compactProfile]
  have norm : ‖f‖ = 1 := by
    have val := donor_periodized_squared S hs hc fit (supp.trans (inside.trans ball_subset_closedBall))
    apply donorTranslate_unit
    simpa [U, compactProfile, Complex.norm_real, Real.norm_eq_abs, sq_abs] using val.trans unit
  refine ⟨f, H, data, norm, ?_, ?_, ?_⟩
  · filter_upwards [donorSpinLift_ae S spin (donorTranslate U z)] with p hp hout
    change donorSpinLift S spin (donorTranslate U z) p = _
    rw [hp]
    by_cases hspin : p.2 = spin
    · have off : z - p.1 ∉ greenProjection S '' A := fun h => hout ⟨hspin, h⟩
      simp [hspin, donorTranslate, U, compactProfile, periodized_zero_off supp off]
    · simp [hspin]
  · rw [form]
    filter_upwards [donorSpinLift_ae S spin (donorTranslate G z)] with p hp hout
    change donorSpinLift S spin (donorTranslate G z) p = _
    rw [hp]
    by_cases hspin : p.2 = spin
    · have off : z - p.1 ∉ greenProjection S '' A := fun h => hout ⟨hspin, h⟩
      have vanish (j : Fin 3) : D j (z-p.1) = 0 := by
        change ((periodizedSmear S (packetAxisDerivative (packetAxisDerivative ψ j) j) (z-p.1) : ℝ) : ℂ) = 0
        rw [periodized_zero_off _ off, Complex.ofReal_zero]
        exact (subset_tsupport _).trans ((tsupport_fderiv_apply_subset (f := packetAxisDerivative ψ j) ℝ _).trans
          ((tsupport_fderiv_apply_subset (f := ψ) ℝ _).trans (closure_minimal supp closed)))
      simp [hspin, donorTranslate, G, vanish]
    · simp [hspin]
  · exact packet_energy S hs hc fit (supp.trans (inside.trans ball_subset_closedBall)) spin z H

end ThermalCrystals.Ground
