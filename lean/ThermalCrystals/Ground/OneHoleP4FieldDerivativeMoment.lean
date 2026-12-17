import ThermalCrystals.Ground.OneHoleP4DerivativeCount
import ThermalCrystals.Ground.GenericMultiplierPeriodicSymbol
import ThermalCrystals.Ground.FieldWeightedJetWeights

/-! # Uniform second moment of the physical particle derivative price

The native derivative differentiates one electronic summand, not the
observation point and not the sum of all electron fields at once.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic SpectatorSymbol Transport FieldWeightedJets
open private singleElectronFieldLift singleElectronFieldLift_smooth
  singleElectronFieldLift_eq_neg_neutralField neutralField_electronCharges_eq_sum
  smearChart_singleton_second_partial_bound physPartial_comp_sub_left
  sum_inv_one_add_norm_pow_six_le_physGrid
  from ThermalCrystals.Ground.FieldWeightedJetWeights
open private toCoord_sub' from ThermalCrystals.Ground.TransportChart

/-- The physical Cartesian electronic field component on the full
configuration, with no frozen particle or chart restriction. -/
def p4ElectronicComponent (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (z : Phys)
    (d : Fin 3) {N : ℕ} (q : Fin N → Cell) : ℝ :=
  neutralField S G η (List.ofFn fun i => ((-1 : ℝ), q i)) (greenProjection S z) d

private theorem p4_electronic_component_eq_sum (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (z : Phys) (d : Fin 3) {N : ℕ}
    (q : Fin N → Cell) :
    p4ElectronicComponent S G η z d q =
      ∑ i, -neutralField S G η [(1, 0)] (cellPoint S z - q i) d :=
  neutralField_electronCharges_eq_sum S hG η (fun i => (q i, (0 : Fin 2))) z d

/-- The same physical component read through the original Cartesian lift. -/
private theorem p4_electronic_component_lift (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (z : Phys) (d : Fin 3) {N : ℕ}
    (x : Fin N → Phys) :
    lift S (p4ElectronicComponent S G η z d) x =
      ∑ i, singleElectronFieldLift S G η z d (x i) := by
  change p4ElectronicComponent S G η z d (fun i => greenProjection S (x i)) = _
  rw [p4_electronic_component_eq_sum S hG]
  exact Finset.sum_congr rfl fun i _ =>
    (singleElectronFieldLift_eq_neg_neutralField S hG η z (x i) d).symm

theorem p4_electronic_component_perm (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (z : Phys) (d : Fin 3) {N : ℕ}
    (q : Fin N → Cell) (τ : Equiv.Perm (Fin N)) :
    p4ElectronicComponent S G η z d (q ∘ τ) = p4ElectronicComponent S G η z d q := by
  rw [p4_electronic_component_eq_sum S hG, p4_electronic_component_eq_sum S hG]
  exact Equiv.sum_comp τ (fun i => -neutralField S G η [(1, 0)] (cellPoint S z - q i) d)

theorem p4_electronic_component_smooth (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (z : Phys) (d : Fin 3) (N : ℕ) :
    ContDiff ℝ 1 (lift S (p4ElectronicComponent S G η z d (N := N))) := by
  rw [show lift S (p4ElectronicComponent S G η z d (N := N)) =
      (fun x => ∑ i, singleElectronFieldLift S G η z d (x i)) from
    funext (p4_electronic_component_lift S hG η z d)]
  exact ContDiff.sum fun i _ =>
    ((singleElectronFieldLift_smooth S hG η z d).of_le (by simp)).comp (contDiff_apply ℝ _ i)

private theorem p4_electronic_derivative_eq (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (z : Phys) (d : Fin 3) {N : ℕ}
    (q : SectorConfig N) (i : Fin N) (j : Fin 3) :
    (first (p4_electronic_component_smooth S hG η z d N)).d i j q =
      -physPartial j (physPartial d (smearChart S G η [(1, 0)] 0))
        (z - chartPoint S z (q i).1) := by
  classical
  let x (k : Fin N) := chartPoint S z (q k).1
  let L := singleElectronFieldLift S G η z d
  have hx (k) : greenProjection S (x k) = (q k).1 := cellPoint_chartPoint S z (q k).1
  rw [first_eq_slot _ i j q x hx]
  have hf (v : Phys) : lift S (p4ElectronicComponent S G η z d) (Function.update x i v) =
      L v + ∑ k ∈ Finset.univ.erase i, L (x k) := by
    rw [p4_electronic_component_lift S hG]
    change (∑ k, L (Function.update x i v k)) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg (L v + ·) (Finset.sum_congr rfl fun k hk =>
      congrArg L (Function.update_of_ne (Finset.ne_of_mem_erase hk) v x))
  simp_rw [hf]
  rw [fderiv_add_const]
  change physPartial j L (x i) = _
  exact physPartial_comp_sub_left z (physPartial d (smearChart S G η [(1, 0)] 0)) j (x i)

/-- The exact configuration derivative price appearing in the all-particle
IMS bound, for one physical field component. -/
def p4ElectronicDerivativeWeight (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (z : Phys) (d : Fin 3) {N : ℕ}
    (q : SectorConfig N) : ℝ :=
  ∑ i, ∑ j : Fin 3, ((first (p4_electronic_component_smooth S hG η z d N)).d i j q)^2

private theorem p4_derivative_weight_bound (Λ : Lattice) (η : NeutralSmear)
    {δ b : ℝ} (hη : GreenSmear b η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hbδ : 2 * b ≤ δ) (d : Fin 3) :
    ∃ C ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}
      (hG : IsPeriodicGreen (Λ.supercell l hl) G) (_hFit : ChartFits (Λ.supercell l hl) (4*b))
      {N : ℕ} (z : Phys) (q : SectorConfig N),
      p4ElectronicDerivativeWeight (Λ.supercell l hl) hG η z d q ≤
        ∑ i, C / (1 + ‖chartPoint (Λ.supercell l hl) z (q i).1 - z‖)^6 := by
  choose C hC hest using fun j => smearChart_singleton_second_partial_bound Λ η hη hsep hbδ d j
  refine ⟨∑ j, (C j)^2, Finset.sum_nonneg fun j _ => sq_nonneg (C j), ?_⟩
  intro l hl G hG hFit N z q
  let S := Λ.supercell l hl
  unfold p4ElectronicDerivativeWeight
  refine Finset.sum_le_sum fun i _ => ?_
  let x := chartPoint S z (q i).1
  have hcoord : ∀ j, |toCoord S (z - x) j| ≤ 5 / 8 := by
    intro j
    have h := (mem_chartRegion_iff S z x).mp (chartPoint_mem_chartRegion S z (q i).1) j
    have habs : |toCoord S (x - z) j| ≤ 1 / 2 := abs_le.mpr ⟨h.1.le, h.2⟩
    have he : toCoord S (z - x) j = -toCoord S (x - z) j := by
      rw [toCoord_sub', toCoord_sub', Pi.sub_apply, Pi.sub_apply]
      ring
    rw [he, abs_neg]
    exact habs.trans (by norm_num)
  have hterm (j : Fin 3) : ((first (p4_electronic_component_smooth S hG η z d N)).d i j q)^2 ≤
      (C j)^2 / (1 + ‖x - z‖)^6 := by
    rw [p4_electronic_derivative_eq S hG, neg_sq, ← sq_abs]
    have h := pow_le_pow_left₀ (abs_nonneg _) (hest j l hl hG hFit (z - x) hcoord) 2
    simpa only [div_pow, ← pow_mul, Nat.reduceMul, norm_sub_rev x z] using h
  exact (Finset.sum_le_sum fun j _ => hterm j).trans_eq (Finset.sum_div ..).symm

/-- Every fixed positive integer ground-law moment of the exact Cartesian
derivative price used in signed-receiver IMS. The smear is any one satisfying the small-smear
geometry of the frozen chart inputs, and the centre is independent of
every tag and nucleus. -/
theorem oneHole_ground_derivative_power_payment {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) (e : ℕ)
    {δ b : ℝ} (hη : GreenSmear b η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hbδ : 2 * b ≤ δ) (d : Fin 3) :
    ∃ C ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (z : Phys),
        let D := p4ElectronicDerivativeWeight (Λ.supercell l hl) E.cell.green_eq η z d;
        Integrable (fun q => D q^(e+1)) E.configurationLaw ∧
          (∫ q, D q^(e+1) ∂E.configurationLaw) ≤ C := by
  obtain ⟨r, hr, B, hB, hcount⟩ := oneHole_derivative_count_power M e
  obtain ⟨C, hC, hd⟩ := p4_derivative_weight_bound Λ η hη hδ hsep hbδ d
  obtain ⟨w, hw0, hw, hcov⟩ := sum_inv_one_add_norm_pow_six_le_physGrid hr hC
  obtain ⟨L₀, hfit⟩ := chartFits_supercell Λ (4*b)
  refine ⟨(∑' j, w j)^(e+1) * B, mul_nonneg (pow_nonneg (tsum_nonneg hw0) _) hB, L₀, ?_⟩
  intro l hl hL E z D
  let S := Λ.supercell l hl
  let V (j : Fin 3 → ℤ) (q : SectorConfig (M.q*l^3)) :=
    taggedCount (radialCoreBall S (z + physGrid r j) r) q
  refine hcount w hw0 hw E (fun j => z + physGrid r j) D ?_ ?_ ?_
  · apply Continuous.measurable
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((first (p4_electronic_component_smooth S E.cell.green_eq η z d _)).d i j).continuous.pow 2
  · exact fun q => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  · intro q
    refine (hd l hl E.cell.green_eq (hfit l hl hL) z q).trans ((hcov S z q).1.trans ?_)
    have hBnd (j) : V j q ≤ ((M.q*l^3 : ℕ) : ℝ) := LocalBudget.taggedCount_le_card _ _
    have hV (j) : 0 ≤ V j q := LocalBudget.taggedCount_nonneg _ _
    apply (Summable.of_nonneg_of_le (fun j => mul_nonneg (hw0 j) (hV j))
      (fun j => mul_le_mul_of_nonneg_left (hBnd j) (hw0 j)) (hw.mul_right _)).tsum_le_tsum
    · exact fun j => mul_le_mul_of_nonneg_left (by linarith [hV j]) (hw0 j)
    · exact Summable.of_nonneg_of_le (fun j => mul_nonneg (hw0 j) (by linarith [hV j]))
        (fun j => mul_le_mul_of_nonneg_left (add_le_add le_rfl (hBnd j)) (hw0 j)) (hw.mul_right _)

end ThermalCrystals.Ground
