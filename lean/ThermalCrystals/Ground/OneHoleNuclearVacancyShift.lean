import ThermalCrystals.Ground.OneHoleNuclearResidualBudget
import ThermalCrystals.Ground.SpectatorFormDensity
import ThermalCrystals.SharedTaggedHessianAnchorTerms
import ThermalCrystals.GibbsNonvacuity.KatoResolvent

/-! # A shifted lower bound on the original one-hole sector

A replacement supported away from the original vacancy preserves a smaller
vacancy there, even when the observation site is occupied. Use the one-hole
lower bound on this replacement. The cost of the shift is a mass term.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate Transport
open private singleSliceColumn columnSlice_single hasSum_singleSlice
  GroundCell.singleSlice_operatorDomain from ThermalCrystals.Ground.SpectatorFormDensity
open private holeLower_not_mem_of_taggedCount from ThermalCrystals.Ground.TransportHoleLower

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

private theorem outside_counter {S : Lattice} {c : Phys} {a : ℝ} (ha : 0 < a)
    (fit : 2 * a < greenInjectivityRadius S) (x : Cell) (hx : x ∉ radialCoreBall S c (2 * a)) :
    (1 - (physicalCountProfile S c ha).val : C(Cell, ℝ)) x = 1 := by
  obtain ⟨h, h'⟩ := countProfile_le_window S c ha fit x
  have hoff : x ∉ countWindow S c a := hx
  rw [Set.indicator_of_notMem hoff] at h'
  rw [ContinuousMap.sub_apply, ContinuousMap.one_apply, le_antisymm h' h.1, sub_zero]

/-- The hole is required only at the original centre. Both orbitals may
meet the observation nucleus. This step uses no regularity of the potential. -/
theorem oneHoleNuclear_replacement_vacant {S : Lattice} {n : ℕ}
    (c : Phys) {a : ℝ} (ha : 0 < a) (fit : 2 * a < greenInjectivityRadius S)
    (f g : Mode S) (sf : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∈ radialCoreBall S c (2 * a) → f t = 0)
    (sg : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∈ radialCoreBall S c (2 * a) → g t = 0)
    (u : FermionSpace S n)
    (vac : ∀ᵐ q ∂fermionConfigMeasure S n,
      u.val q ≠ 0 → taggedCount (radialCoreBall S c (2 * a)) q = 0) :
    ∀ᵐ q ∂fermionConfigMeasure S n,
      (taggedReplacement S f g n u).val q ≠ 0 → taggedCount (radialCoreBall S c a) q = 0 := by
  let χ := (physicalCountProfile S c ha).val
  let ψ : C(Cell, ℝ) := 1 - χ
  let F : C(ℝ, ℝ) := ⟨fun x => (n : ℝ) - x, continuous_const.sub continuous_id⟩
  let B := countMultiplier S n ψ F
  let A := taggedReplacement S f g n
  have eval (q : SectorConfig n) : F (∑ i, ψ (q i).1) = ∑ i, χ (q i).1 := by
    change (n : ℝ) - (∑ i, (1 - χ (q i).1)) = _
    rw [Finset.sum_sub_distrib]
    simp
  have hzero : B u = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [countMultiplier_ae S ψ F u, vac,
      Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S n)] with q hb hq hz
    change (B u).val q = (F (∑ i, ψ (q i).1) : ℂ) * u.val q at hb
    change (B u).val q = (0 : SpaceSpinL2 S n) q
    change (0 : SpaceSpinL2 S n) q = (0 : ℂ) at hz
    rw [hb, hz]
    by_cases h : u.val q = 0
    · rw [h, mul_zero]
    · have hall (i : Fin n) : ψ (q i).1 = 1 :=
        outside_counter ha fit _ (holeLower_not_mem_of_taggedCount (hq h) i)
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp [F]
  have support (v : Mode S)
      (hv : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∈ radialCoreBall S c (2 * a) → v t = 0) :
      ∀ᵐ t ∂spaceSpinMeasure S, ψ t.1 ≠ 1 → v t = 0 := by
    filter_upwards [hv] with t ht h
    exact ht (by by_contra hn; exact h (outside_counter ha fit _ hn))
  have hcomm : A (B u) = B (A u) := by
    -- Generalize the particle count before opening the recursive replacement.
    have aux {r : ℕ} (w : FermionSpace S r) :
        taggedReplacement S f g r (countMultiplier S r ψ F w) =
          countMultiplier S r ψ F (taggedReplacement S f g r w) := by
      cases r with
      | zero => simp [taggedReplacement]
      | succ r => exact count_replacement_commutes S ψ F f g (support f sf) (support g sg) w
    exact aux u
  have hzero' : B (A u) = 0 := by rw [← hcomm, hzero, map_zero]
  have hz : ⇑(B (A u)).val =ᵐ[fermionConfigMeasure S n] fun _ => (0 : ℂ) := by
    rw [hzero']
    exact Lp.coeFn_zero ℂ 2 _
  filter_upwards [countMultiplier_ae S ψ F (A u), hz] with q hb hq hne
  change (B (A u)).val q = (F (∑ i, ψ (q i).1) : ℂ) * (A u).val q at hb
  rw [hq, eval] at hb
  have hsum : (∑ i, χ (q i).1) = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hb.symm).resolve_right hne)
  have hall (i : Fin n) : (q i).1 ∉ radialCoreBall S c a := by
    intro hi
    have hp : χ (q i).1 = 1 := countProfile_plateau S c ha fit _
      (image_mono (closedBall_subset_closedBall (by linarith : a ≤ 2 * (a / 2))) hi)
    have hle := Finset.single_le_sum (f := fun k => χ (q k).1)
      (fun k _ => (countProfile_le_window S c ha fit (q k).1).1.1) (Finset.mem_univ i)
    linarith
  rw [PhysicalBoundary.taggedCount_eq_sum]
  exact Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hall i) _

private theorem single_inner {S : Lattice} {n : ℕ} (u v : SpaceSpinL2 S n) :
    inner ℂ (singleSliceColumn u) (singleSliceColumn v) = inner ℂ u v := by
  rw [← (hasSum_inner_columnSlice (singleSliceColumn u) (singleSliceColumn v)).tsum_eq,
    tsum_eq_single 0]
  · simp [Fin.sum_univ_two, columnSlice_single]
  · intro k hk
    simp [columnSlice_single, hk]

/-- Apply the physical hole lower bound to one arbitrary graph slice. The
energy has already been subtracted from H and is not subtracted again. -/
theorem oneHoleNuclear_sector_hole_shift {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) {a D : ℝ}
    (floor : OneHoleLowerAt E c a D)
    (w H : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hw : w ∈ FermionSpace (Λ.supercell l hl) (spectators M l))
    (hd : sectorMemH2 (Λ.supercell l hl) w)
    (vac : ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      w q ≠ 0 → taggedCount (radialCoreBall (Λ.supercell l hl) c a) q = 0)
    (hH : ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      H q = sectorKinOp (Λ.supercell l hl) w hd q +
        ((holeCoulomb M l hl E.cell.green (cellPoint (Λ.supercell l hl) c) q -
          E.groundEnergy : ℝ) : ℂ) * w q) (lam : ℝ) :
    lam * ‖w‖ ≤ ‖H + ((lam + D : ℝ) : ℂ) • w‖ := by
  let S := Λ.supercell l hl
  let n := spectators M l
  let V q := holeCoulomb M l hl E.cell.green (cellPoint S c) q - E.groundEnergy
  have dom := GroundCell.singleSlice_operatorDomain E (cellPoint S c) hw hd
  have hole : HasHole S c a (singleSliceColumn w) := by
    apply ae_columnMeasure_iff.mpr
    intro k σ
    filter_upwards [columnSlice_ae (singleSliceColumn w) k σ, vac,
      Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S n)] with q hq hv hz
    change columnSlice (singleSliceColumn w) k σ q = singleSliceColumn w (k, σ, q) at hq
    rw [columnSlice_single] at hq
    change singleSliceColumn w (k, σ, q) ≠ 0 → taggedCount (radialCoreBall S c a) q = 0
    rw [← hq]
    split_ifs
    · exact hv
    · have hq₀ : (0 : SpaceSpinL2 S n) q = (0 : ℂ) := hz
      exact fun hne => (hne hq₀).elim
  have res : IsOneHoleSpectatorResidual E c (singleSliceColumn w) (singleSliceColumn H) := by
    refine ⟨dom, fun k σ => ?_⟩
    have aux : ∀ d : sectorMemH2 S (columnSlice (singleSliceColumn w) k σ),
        ∀ᵐ q ∂fermionConfigMeasure S n, columnSlice (singleSliceColumn H) k σ q =
          sectorKinOp S (columnSlice (singleSliceColumn w) k σ) d q +
            (V q : ℂ) * columnSlice (singleSliceColumn w) k σ q := by
      rw [columnSlice_single, columnSlice_single]
      by_cases h : k = 0 ∧ σ = 0
      · simp only [if_pos h]
        exact fun _ => hH
      · simp only [if_neg h]
        intro d
        rw [GibbsNonvacuity.kinOp_zero d]
        filter_upwards [Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S n)] with q hq
        have hq₀ : (0 : SpaceSpinL2 S n) q = (0 : ℂ) := hq
        exact hq₀.trans (by rw [hq₀, mul_zero, add_zero])
    exact aux (dom.memH2 k σ)
  have hlow := floor _ dom.toSpectatorFormDomain hole
  have hnorm : ‖singleSliceColumn w‖ ^ 2 = ‖w‖ ^ 2 :=
    (hasSum_norm_sq_columnSlice (singleSliceColumn w)).unique
      (hasSum_singleSlice w (fun u => ‖u‖ ^ 2) (by simp))
  rw [oneHoleNuclear_holeForm_eq_residual_pairing res, single_inner, hnorm] at hlow
  by_cases hz : w = 0
  · simp [hz]
  let Y := H + ((lam + D : ℝ) : ℂ) • w
  have hy : (inner ℂ w Y).re = (inner ℂ w H).re + (lam + D) * ‖w‖ ^ 2 := by
    have hsq : (inner ℂ w w).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
    unfold Y
    rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hsq]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    ‖w‖ * (lam * ‖w‖) = lam * ‖w‖ ^ 2 := by ring
    _ ≤ (inner ℂ w Y).re := by linarith only [hlow, hy]
    _ ≤ ‖w‖ * ‖Y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm w Y)

end ThermalCrystals.Ground
