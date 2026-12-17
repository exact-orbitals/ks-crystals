import ThermalCrystals.Ground.OneHoleOccupiedTagFubini

/-! # The physical tag-ball readout of the occupied section -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic Transport

open private ae_spaceSpin from ThermalCrystals.Ground.SpectatorFormSlice

/-- The tag chart preserves physical measure on a ball that fits in a
supercell chart. -/
theorem occupiedTagBall_preserving {S : Lattice} {t : ℝ} (ht : 0 ≤ t)
    (hfit : ChartFits S t) (z : Phys) :
    MeasurePreserving (greenProjection S) ((volume : Measure Phys).restrict (closedBall z t))
      ((cellMeasure S).restrict (radialCoreBall S z t)) := by
  have h := measurePreserving_displacement_window ht hfit z
  have hshift := (measurePreserving_add_right (volume : Measure Phys) (-z)).restrict_preimage
    (measurableSet_closedBall (x := (0 : Phys)) (ε := t))
  have hset : (fun y : Phys => y + -z) ⁻¹' closedBall 0 t = closedBall z t := by
    ext x
    simp [mem_closedBall, dist_eq_norm, sub_eq_add_neg]
  rw [hset] at hshift
  convert h.comp hshift using 1
  funext x
  change greenProjection S x = greenProjection S (x + -z + z)
  rw [add_assoc, neg_add_cancel, add_zero]

/-- A tag-supported ket yields a column that vanishes almost everywhere
off that tag set. The support fact is read from the joint configuration
measure, not assumed for individual representatives of the slices. -/
theorem occupiedTagColumn_support_ae {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    (w : SpaceSpinL2 S N) (U : Set Cell)
    (hw : ∀ᵐ q ∂fermionConfigMeasure S N, (q (tagSlot hN)).1 ∉ U → w q = 0) :
    ∀ᵐ x ∂cellMeasure S, x ∉ U → occupiedTagColumn hN w x = 0 := by
  have ha : ∀ᵐ p ∂(spaceSpinMeasure S).prod (fermionConfigMeasure S n),
      p.1.1 ∉ U → w (tagJoin hN p) = 0 := by
    filter_upwards [(measurePreserving_tagJoin S hN).quasiMeasurePreserving.ae hw] with p hp
    simpa only [tagJoin_tagSlot] using hp
  have hb := ae_spaceSpin S (Measure.ae_ae_of_ae_prod ha)
  filter_upwards [hb, occupiedTagColumn_slice_ae hN w, ae_tagSlice_coeFn S hN w] with x hx hcol hslice hxU
  have hz (σ : Fin 2) : tagSlice S hN w (x, σ) = 0 := by
    apply Lp.ext
    filter_upwards [hx σ, hslice σ, Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S n)] with q hq hs h0
    rw [hs, h0, hq hxU]
    rfl
  have H := hasSum_norm_sq_columnSlice (occupiedTagColumn hN w x)
  simp only [hcol, hz, ite_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at H
  have hzero : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
  have heq := H.unique hzero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp heq)

/-- Transfer the full-cell integral of a tag-supported readout to the
original physical ball. -/
theorem occupiedTagBall_integral {S : Lattice} {t : ℝ} (ht : 0 ≤ t) (hfit : ChartFits S t)
    (z : Phys) {F : Cell → ℝ} (hF : Integrable F (cellMeasure S))
    (hzero : ∀ᵐ θ ∂cellMeasure S, θ ∉ radialCoreBall S z t → F θ = 0) :
    Integrable (fun y => F (greenProjection S y)) ((volume : Measure Phys).restrict (closedBall z t)) ∧
      (∫ y in closedBall z t, F (greenProjection S y)) = ∫ θ, F θ ∂cellMeasure S := by
  have mp := occupiedTagBall_preserving ht hfit z
  let μ := (volume : Measure Phys).restrict (closedBall z t)
  let U := radialCoreBall S z t
  have hFr : Integrable F ((cellMeasure S).restrict U) := hF.restrict
  have hA : AEStronglyMeasurable F (Measure.map (greenProjection S) μ) := by
    rw [mp.map_eq]
    exact hFr.1
  refine ⟨mp.integrable_comp_of_integrable hFr, ?_⟩
  rw [← integral_map mp.measurable.aemeasurable hA, mp.map_eq]
  rw [← integral_indicator (measurableSet_radialCoreBall S z t)]
  apply integral_congr_ae
  filter_upwards [hzero] with θ hθ
  by_cases h : θ ∈ radialCoreBall S z t
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, hθ h]


/-- Read a weighted configuration density on the original physical tag
ball, provided the ket vanishes outside its projection. This applies to
the nuclear pole as well as to bounded readouts. -/
theorem occupiedTagBall_weighted {S : Lattice} {N n : ℕ} (hN : N = n+1) (w : SpaceSpinL2 S N)
    {t : ℝ} (ht : 0 ≤ t) (hfit : ChartFits S t) (z : Phys)
    (hw : ∀ᵐ q ∂fermionConfigMeasure S N,
      (q (tagSlot hN)).1 ∉ radialCoreBall S z t → w q = 0)
    (F : SectorConfig N → ℝ)
    (hF : Integrable (fun q => F q * ‖w q‖ ^ 2) (fermionConfigMeasure S N)) :
    let v := occupiedTagColumn hN w;
    let H := fun x => ∫ p, F (tagJoin hN ((x,p.2.1),p.2.2)) * ‖v x p‖ ^ 2 ∂columnMeasure S n;
    Integrable (fun y => H (greenProjection S y)) ((volume : Measure Phys).restrict (closedBall z t)) ∧
    (∫ y in closedBall z t, H (greenProjection S y)) =
      ∫ q, F q * ‖w q‖ ^ 2 ∂fermionConfigMeasure S N := by
  intro v H
  obtain ⟨_, hi, he⟩ := occupiedTagColumn_integral_weighted hN w F hF
  have hz : ∀ᵐ x ∂cellMeasure S, x ∉ radialCoreBall S z t → H x = 0 := by
    filter_upwards [occupiedTagColumn_support_ae hN w (radialCoreBall S z t) hw] with x hx hxU
    change (∫ p, F (tagJoin hN ((x,p.2.1),p.2.2)) *
      ‖occupiedTagColumn hN w x p‖ ^ 2 ∂columnMeasure S n) = 0
    rw [hx hxU, ← integral_zero (μ := columnMeasure S n) (G := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (columnMeasure S n)] with q hq
    rw [hq]
    simp
  obtain ⟨h, h'⟩ := occupiedTagBall_integral ht hfit z hi hz
  exact ⟨h, h'.trans he⟩

private theorem occupiedTagColumn_zeroSlice {S : Lattice} {n : ℕ} (k : ℕ) (σ : Fin 2) :
    columnSlice (0 : ColumnSpace S n) k σ = 0 := by
  apply Lp.ext
  filter_upwards [columnSlice_congr (Lp.coeFn_zero ℂ 2 (columnMeasure S n)) k σ,
    Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S n)] with q hq hzero
  rw [hzero]
  exact hq

private theorem occupiedTagColumn_zeroForm {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (x : Cell) :
    E.spectatorForm x 0 = 0 := by
  have hkin : columnKinForm (0 : ColumnSpace (Λ.supercell l hl) (spectators M l)) = 0 := by
    simp [columnKinForm, occupiedTagColumn_zeroSlice, sectorKin, sectorCoeff]
  have hC : E.columnCoulombForm x 0 = 0 := by
    unfold GroundCell.columnCoulombForm
    rw [← integral_zero (μ := columnMeasure (Λ.supercell l hl) (spectators M l)) (G := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (columnMeasure (Λ.supercell l hl) (spectators M l))] with p hp
    rw [hp]
    simp
  simp [GroundCell.spectatorForm, hkin, hC]

/-- The two Fubini identities for the canonical occupied ket on its
physical tag ball. The selected kinetic energy is removed once from the
full form and the original nuclear pole is a bounded-form density on the
same section. -/
theorem occupiedTagBall_spectatorForm_and_pole {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (w : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))
    (hw : sectorMemH1 (Λ.supercell l hl) w) (R t : ℝ) (ht : 0 ≤ t) (z : Phys)
    (hfit : ChartFits (Λ.supercell l hl) t)
    (hferm : ∀ᵐ x ∂cellMeasure (Λ.supercell l hl), ∀ σ : Fin 2,
      tagSlice (Λ.supercell l hl) (particles_succ M hl) w (x, σ) ∈
        FermionSpace (Λ.supercell l hl) (spectators M l))
    (hC : Integrable (fun q => star (w q) * ((coulomb M l hl E.cell.green q : ℂ) * w q))
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3))) :
    let S := Λ.supercell l hl;
    let hN := particles_succ M hl;
    let μ := fermionConfigMeasure S (M.q*l^3);
    let ν := (volume : Measure Phys).restrict (closedBall z t);
    let v := fun y => occupiedTagColumn hN w (greenProjection S y);
    (∀ᵐ q ∂μ, (q (tagSlot hN)).1 ∉ radialCoreBall S z t → w q = 0) →
    Integrable (fun q => nuclearTruncField M l hl R (q (tagSlot hN)).1 * ‖w q‖ ^ 2) μ →
    (∀ᵐ y ∂ν, SpectatorFormDomain E (greenProjection S y) (v y)) ∧
    Integrable (fun y => E.spectatorForm (greenProjection S y) (v y)) ν ∧
    Integrable (fun y => nuclearTruncField M l hl R (greenProjection S y) * ‖v y‖ ^ 2) ν ∧
    (∫ y, E.spectatorForm (greenProjection S y) (v y) ∂ν) =
      (formPair S (coulomb M l hl E.cell.green) w w).re - E.groundEnergy * ‖w‖ ^ 2 -
        (1/2 : ℝ) * ∑ j, ‖hardySectorGradient S w (tagSlot hN) j‖ ^ 2 ∧
    (∫ y, nuclearTruncField M l hl R (greenProjection S y) * ‖v y‖ ^ 2 ∂ν) =
      ∫ q, nuclearTruncField M l hl R (q (tagSlot hN)).1 * ‖w q‖ ^ 2 ∂μ := by
  intro S hN μ ν v hs hp
  obtain ⟨hd, hi, he⟩ := occupiedTagColumn_spectatorForm E w hw hferm hC
  have hz : ∀ᵐ x ∂cellMeasure S, x ∉ radialCoreBall S z t →
      E.spectatorForm x (occupiedTagColumn hN w x) = 0 := by
    filter_upwards [occupiedTagColumn_support_ae hN w (radialCoreBall S z t) hs] with x hx h
    rw [hx h, occupiedTagColumn_zeroForm]
  obtain ⟨hphys, hephys⟩ := occupiedTagBall_integral ht hfit z hi hz
  have hdom := (occupiedTagBall_preserving ht hfit z).quasiMeasurePreserving.ae (ae_restrict_of_ae hd)
  let F (q : SectorConfig (M.q*l^3)) := nuclearTruncField M l hl R (q (tagSlot hN)).1
  obtain ⟨hpI, hpE⟩ := occupiedTagBall_weighted hN w ht hfit z hs F hp
  simp only [F, tagJoin_tagSlot, integral_const_mul] at hpI hpE
  have hnorm (y : Phys) : (∫ p, ‖v y p‖ ^ 2 ∂columnMeasure S (spectators M l)) = ‖v y‖ ^ 2 := by
    have h := norm_sq_toLp (Lp.memLp (v y))
    rw [Lp.toLp_coeFn] at h
    exact h.symm
  change Integrable (fun y => nuclearTruncField M l hl R (greenProjection S y) *
    (∫ p, ‖v y p‖ ^ 2 ∂columnMeasure S (spectators M l))) ν at hpI
  change (∫ y, nuclearTruncField M l hl R (greenProjection S y) *
    (∫ p, ‖v y p‖ ^ 2 ∂columnMeasure S (spectators M l)) ∂ν) = _ at hpE
  simp_rw [hnorm] at hpI hpE
  exact ⟨hdom, hphys, hpI, hephys.trans he, hpE⟩

end ThermalCrystals.Ground
