import ThermalCrystals.Ground.OneHoleP4SignedIMS
import ThermalCrystals.Ground.SpectatorFormSlice
import ThermalCrystals.Ground.ColumnRellich
import ThermalCrystals.Ground.SpectatorFormDensityHardy
import ThermalCrystals.Ground.PhysicalConormalWindowChart

/-! # Disintegration of a localized ket at the canonical tag

The column carries one occupied level and both tag spins. The kinetic
split uses the Fourier first derivatives, without assuming the localized
ket belongs to the graph domain or is antisymmetric across the tag. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic
open private sliceEquiv measurePreserving_sliceEquiv from ThermalCrystals.Ground.ColumnRellich
open private lintegral_columnMeasure lp_norm_sq integrable_norm_sq from ThermalCrystals.Ground.SpectatorForm
open private memH1_of_coeff kin_by_first from ThermalCrystals.Ground.TwoHoleMultiplierIMS

section Sections

variable {S : Lattice} {N n : ℕ}

private def occupiedTagColumnFun (hN : N = n + 1) (w : SpaceSpinL2 S N)
    (x : Cell) (p : ColumnIndex n) : ℂ :=
  if p.1 = 0 then w (tagJoin hN ((x, p.2.1), p.2.2)) else 0

/-- Single-level column of an arbitrary localized ket at the canonical tag;
both physical spin slices are retained. -/
def occupiedTagColumn (hN : N = n + 1) (w : SpaceSpinL2 S N) (x : Cell) : ColumnSpace S n :=
  curryL2 (columnMeasure S n) (occupiedTagColumnFun hN w) x

private theorem occupiedTagColumnFun_measurable (hN : N = n + 1) (w : SpaceSpinL2 S N) (x : Cell) :
    Measurable (occupiedTagColumnFun hN w x) :=
  Measurable.ite (measurable_fst (measurableSet_singleton 0))
    ((Lp.stronglyMeasurable w).measurable.comp
      ((tagJoin hN).measurable.comp
        ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))) measurable_const

theorem occupiedTagColumn_ae (hN : N = n + 1) (w : SpaceSpinL2 S N) :
    ∀ᵐ x ∂cellMeasure S,
      ⇑(occupiedTagColumn hN w x) =ᵐ[columnMeasure S n] occupiedTagColumnFun hN w x := by
  filter_upwards [ae_memLp_tagSlice S hN w] with x hx
  have hm := occupiedTagColumnFun_measurable hN w x
  apply coeFn_curryL2
  apply (memLp_two_iff_lintegral hm.aestronglyMeasurable).2
  rw [lintegral_columnMeasure (hm.eNorm.pow_const 2),
    tsum_eq_single 0 (fun k hk => by simp [occupiedTagColumnFun, hk])]
  simp only [occupiedTagColumnFun, ite_true]
  exact ENNReal.sum_lt_top.mpr fun σ _ =>
    (memLp_two_iff_lintegral (hx σ).aestronglyMeasurable).1 (hx σ)

theorem occupiedTagColumn_slice_ae (hN : N = n + 1) (w : SpaceSpinL2 S N) :
    ∀ᵐ x ∂cellMeasure S, ∀ (k : ℕ) (σ : Fin 2),
      columnSlice (occupiedTagColumn hN w x) k σ = if k = 0 then tagSlice S hN w (x, σ) else 0 := by
  filter_upwards [occupiedTagColumn_ae hN w, ae_tagSlice_coeFn S hN w] with x hx ht k σ
  have hread := columnSlice_congr hx k σ
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    apply Lp.ext
    have hr : ⇑(columnSlice (occupiedTagColumn hN w x) k σ) =ᵐ[fermionConfigMeasure S n]
        fun q => w (tagJoin hN ((x, σ), q)) :=
      hread.mono fun _ h => by simpa only [occupiedTagColumnFun, hk, ite_true] using h
    exact hr.trans (ht σ).symm
  · rw [ite_eq_right hk]
    apply Lp.ext
    filter_upwards [hread, Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S n)] with q h1 h0
    rw [h0]
    change columnSlice (occupiedTagColumn hN w x) k σ q = 0
    simpa only [occupiedTagColumnFun, hk, ite_false] using h1

private theorem integrable_occupied_level {f : Fin 2 × (Fin n → Cell × Fin 2) → ℝ}
    (hf : Integrable f ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n))) :
    Integrable (fun p : ColumnIndex n => if p.1 = 0 then f p.2 else 0) (columnMeasure S n) := by
  have hmeas : AEStronglyMeasurable (fun p : ColumnIndex n => if p.1 = 0 then f p.2 else 0)
      (columnMeasure S n) := by
    have hp : AEStronglyMeasurable (f ∘ (Prod.snd : ColumnIndex n → _)) (columnMeasure S n) :=
      hf.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    refine (hp.indicator (measurable_fst (measurableSet_singleton (0 : ℕ)))).congr
      (ae_of_all _ fun p => ?_)
    by_cases hk : p.1 = 0
    · have hm : p ∈ ((Prod.fst : ColumnIndex n → ℕ) ⁻¹' {0}) := hk
      rw [Set.indicator_of_mem hm]
      change f p.2 = if p.1 = 0 then f p.2 else 0
      rw [ite_eq_left hk]
    · have hm : p ∉ ((Prod.fst : ColumnIndex n → ℕ) ⁻¹' {0}) := hk
      rw [Set.indicator_of_notMem hm]
      change 0 = if p.1 = 0 then f p.2 else 0
      rw [ite_eq_right hk]
  apply (integrable_prod_iff hmeas).2
  constructor
  · exact ae_of_all _ fun k => by by_cases hk : k = 0 <;> simp [hk, hf]
  · have h : (fun k : ℕ => ∫ p : Fin 2 × (Fin n → Cell × Fin 2), ‖if k = 0 then f p else 0‖
           ∂((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n))) =
         fun k => if k = 0 then ∫ p, ‖f p‖
           ∂((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n)) else 0 := by
      funext k
      by_cases hk : k = 0 <;> simp [hk]
    rw [h, integrable_count_iff]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk => by
      have hne : k ≠ 0 := fun he => hk (Finset.mem_singleton.mpr he)
      simp [hne]

/-- An absolutely integrable weighted density of the localized ket has
exactly the same integral on the tag column. The statement does not
require the observable to be bounded. -/
theorem occupiedTagColumn_integral_weighted (hN : N = n + 1) (w : SpaceSpinL2 S N)
    (F : SectorConfig N → ℝ)
    (hF : Integrable (fun q => F q * ‖w q‖ ^ 2) (fermionConfigMeasure S N)) :
    let v := occupiedTagColumn hN w;
    let W := fun (x : Cell) (p : ColumnIndex n) =>
      F (tagJoin hN ((x, p.2.1), p.2.2)) * ‖v x p‖ ^ 2;
    (∀ᵐ x ∂cellMeasure S, Integrable (W x) (columnMeasure S n)) ∧
    Integrable (fun x => ∫ p, W x p ∂columnMeasure S n) (cellMeasure S) ∧
    (∫ x, (∫ p, W x p ∂columnMeasure S n) ∂cellMeasure S) =
      ∫ q, F q * ‖w q‖ ^ 2 ∂fermionConfigMeasure S N := by
  intro v W
  let f (x : Cell) (p : Fin 2 × (Fin n → Cell × Fin 2)) :=
    F (tagJoin hN ((x, p.1), p.2)) * ‖w (tagJoin hN ((x, p.1), p.2))‖ ^ 2
  have hf : Integrable (Function.uncurry f)
      ((cellMeasure S).prod ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n))) :=
    (measurePreserving_sliceEquiv hN S).integrable_comp_of_integrable hF
  have hread : ∀ᵐ x ∂cellMeasure S, Integrable (W x) (columnMeasure S n) ∧
      (∫ p, W x p ∂columnMeasure S n) =
        ∫ z, f x z ∂((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n)) := by
    filter_upwards [occupiedTagColumn_ae hN w, hf.prod_right_ae] with x hx hi
    let g (p : ColumnIndex n) := if p.1 = 0 then f x p.2 else 0
    have hg : Integrable g (columnMeasure S n) := integrable_occupied_level hi
    have heq : g =ᵐ[columnMeasure S n] W x := by
      filter_upwards [hx] with p hp
      change (if p.1 = 0 then f x p.2 else 0) = _
      dsimp only [W, v]
      rw [hp]
      by_cases hk : p.1 = 0 <;> simp [occupiedTagColumnFun, hk, f]
    refine ⟨hg.congr heq, ?_⟩
    rw [← integral_congr_ae heq, integral_prod _ hg, integral_countable hg.integral_prod_left,
      tsum_eq_single 0]
    · simp [g, measureReal_def]
    · intro k hk
      simp [g, hk]
  refine ⟨hread.mono fun _ hx => hx.1, hf.integral_prod_left.congr (hread.mono fun _ hx => hx.2.symm), ?_⟩
  rw [integral_congr_ae (hread.mono fun _ hx => hx.2)]
  exact (integral_prod _ hf).symm.trans
    ((measurePreserving_sliceEquiv hN S).integral_comp' (fun q => F q * ‖w q‖ ^ 2))

/-- Mass disintegration for the canonical single-level column. -/
theorem occupiedTagColumn_mass (hN : N = n + 1) (w : SpaceSpinL2 S N) :
    Integrable (fun x => ‖occupiedTagColumn hN w x‖ ^ 2) (cellMeasure S) ∧
    (∫ x, ‖occupiedTagColumn hN w x‖ ^ 2 ∂cellMeasure S) = ‖w‖ ^ 2 := by
  have h := occupiedTagColumn_integral_weighted hN w (fun _ => 1)
    (by simpa only [one_mul] using integrable_norm_sq w)
  simp_rw [one_mul, ← lp_norm_sq] at h
  exact h.2

end Sections

section Kinetic

variable {S : Lattice} {N n : ℕ}

abbrev oneTagSpectatorSlot (hN : N = n + 1) (i : Fin n) : Fin N := Fin.cast hN.symm i.succ

theorem ae_tagSlice_H1_grad (hN : N = n + 1) (w : SpaceSpinL2 S N) (hw : sectorMemH1 S w) :
    ∀ᵐ x ∂cellMeasure S, ∀ σ : Fin 2,
      sectorMemH1 S (tagSlice S hN w (x, σ)) ∧
      ∀ i : Fin n, ∀ j : Fin 3,
        hardySectorGradient S (tagSlice S hN w (x, σ)) i j =
          tagSlice S hN (hardySectorGradient S w (oneTagSpectatorSlot hN i) j) (x, σ) := by
  have h (i : Fin n) (j : Fin 3) :=
    ae_sectorCoeff_tagSlice S hN (sectorGradFactor S i j)
      (φ := w) (ψ := hardySectorGradient S w (oneTagSpectatorSlot hN i) j) (by
        intro σ k s m
        rw [sectorCoeff_hardySectorGradient S w hw]
        congr 1)
  have hAll : ∀ᵐ x ∂cellMeasure S, ∀ i j, ∀ (σ : Fin 2) (s : SectorSpin n) (m : SectorFreq n),
      sectorCoeff S (tagSlice S hN (hardySectorGradient S w (oneTagSpectatorSlot hN i) j) (x, σ)) s m =
        sectorGradFactor S i j m * sectorCoeff S (tagSlice S hN w (x, σ)) s m := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact h i
  filter_upwards [hAll] with x hx σ
  have hs := memH1_of_coeff (tagSlice S hN w (x, σ)) _ (fun i j => hx i j σ)
  refine ⟨hs, fun i j => sector_ext_coeff S fun s m => ?_⟩
  rw [sectorCoeff_hardySectorGradient S _ hs, hx i j σ]

private theorem occupied_inner_self_re (v : SpaceSpinL2 S n) :
    (inner ℂ v v).re = ‖v‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- Fubini for the spectator kinetic form at the canonical tag. The tag's
own Cartesian gradient is not included in the section energy. -/
theorem occupiedTagColumn_kinetic (hN : N = n + 1) (w : SpaceSpinL2 S N) (hw : sectorMemH1 S w) :
    Integrable (fun x => columnKinForm (occupiedTagColumn hN w x)) (cellMeasure S) ∧
    (∫ x, columnKinForm (occupiedTagColumn hN w x) ∂cellMeasure S) =
      (sectorKin S w w).re -
        (1/2 : ℝ) * ∑ j, ‖hardySectorGradient S w (tagSlot hN) j‖ ^ 2 := by
  let T (i : Fin n) (j : Fin 3) := hardySectorGradient S w (oneTagSpectatorSlot hN i) j
  let P (i : Fin n) (j : Fin 3) (x : Cell) := ‖occupiedTagColumn hN (T i j) x‖ ^ 2
  have hs : (fun x => columnKinForm (occupiedTagColumn hN w x)) =ᵐ[cellMeasure S]
      fun x => (1/2 : ℝ) * ∑ i, ∑ j, P i j x := by
    have hh : ∀ᵐ x ∂cellMeasure S, ∀ i j k σ, columnSlice (occupiedTagColumn hN (T i j) x) k σ =
        if k = 0 then tagSlice S hN (T i j) (x, σ) else 0 := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      exact fun j => occupiedTagColumn_slice_ae hN (T i j)
    filter_upwards [occupiedTagColumn_slice_ae hN w, ae_tagSlice_H1_grad hN w hw, hh] with x hx h1 h2
    have hform (σ : Fin 2) : (sectorKin S (tagSlice S hN w (x, σ)) (tagSlice S hN w (x, σ))).re =
        (1/2 : ℝ) * ∑ i, ∑ j, ‖tagSlice S hN (T i j) (x, σ)‖ ^ 2 := by
      rw [kin_by_first (h1 σ).1 (h1 σ).1,
        show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      simp only [Complex.re_sum, (h1 σ).2, T, occupied_inner_self_re]
    have hmass (i : Fin n) (j : Fin 3) : P i j x = ∑ σ, ‖tagSlice S hN (T i j) (x, σ)‖ ^ 2 := by
      change ‖occupiedTagColumn hN (T i j) x‖ ^ 2 = _
      rw [← (hasSum_norm_sq_columnSlice (occupiedTagColumn hN (T i j) x)).tsum_eq]
      simp_rw [h2 i j]
      rw [tsum_eq_single 0]
      · simp
      · intro k hk
        simp [hk]
    unfold columnKinForm
    simp_rw [hx]
    rw [tsum_eq_single 0]
    · simp only [ite_true, hform, ← Finset.mul_sum, hmass]
      congr 1
      calc
        ∑ σ : Fin 2, ∑ i, ∑ j, ‖tagSlice S hN (T i j) (x, σ)‖ ^ 2 =
          ∑ i, ∑ σ : Fin 2, ∑ j, ‖tagSlice S hN (T i j) (x, σ)‖ ^ 2 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · intro k hk
      have hzero : sectorKin S (0 : SpaceSpinL2 S n) 0 = 0 := by
        simp [sectorKin, sectorCoeff]
      simp [hk, hzero]
  have hi (i : Fin n) (j : Fin 3) : Integrable (P i j) (cellMeasure S) :=
    (occupiedTagColumn_mass hN (T i j)).1
  have hsum : Integrable (fun x => ∑ i, ∑ j, P i j x) (cellMeasure S) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  refine ⟨(hsum.const_mul _).congr hs.symm, ?_⟩
  rw [integral_congr_ae hs, integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), P, (occupiedTagColumn_mass hN _).2]
  rw [kin_by_first hw hw, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  simp only [Complex.re_sum, occupied_inner_self_re]
  subst N
  rw [Fin.sum_univ_succ]
  simp only [T, oneTagSpectatorSlot, tagSlot, Fin.cast_eq_self]
  ring

end Kinetic


section PhysicalForm

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "S" => Λ.supercell l hl
local notation "hN" => particles_succ M hl
local notation "N" => M.q*l^3

private theorem occupiedTagged_coulomb_real (V : SectorConfig N → ℝ) (w : SpaceSpinL2 S N) (q : SectorConfig N) :
    (conj (w q) * ((V q : ℂ) * w q)).re = V q * ‖w q‖ ^ 2 := by
  rw [show conj (w q) * ((V q : ℂ) * w q) = (V q : ℂ) * (w q * conj (w q)) by ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]

/-- Full-cell identity for the actual spectator form on a single occupied
section. Only spectator antisymmetry and physical first derivatives are
required. The absolute Coulomb integrability is the one supplied by
the occupied form pairing. -/
theorem occupiedTagColumn_spectatorForm (E : GroundCell M l hl) (w : SpaceSpinL2 S N)
    (hw : sectorMemH1 S w)
    (hferm : ∀ᵐ z ∂cellMeasure S, ∀ σ : Fin 2,
      tagSlice S hN w (z, σ) ∈ FermionSpace S (spectators M l))
    (hV : Integrable (fun x => conj (w x) * ((coulomb M l hl E.cell.green x : ℂ) * w x))
      (fermionConfigMeasure S N)) :
    let v := occupiedTagColumn hN w;
    (∀ᵐ z ∂cellMeasure S, SpectatorFormDomain E z (v z)) ∧
    Integrable (fun z => E.spectatorForm z (v z)) (cellMeasure S) ∧
    (∫ z, E.spectatorForm z (v z) ∂cellMeasure S) =
      (formPair S (coulomb M l hl E.cell.green) w w).re - E.groundEnergy * ‖w‖ ^ 2 -
        (1/2 : ℝ) * ∑ j, ‖hardySectorGradient S w (tagSlot hN) j‖ ^ 2 := by
  intro v
  let V := coulomb M l hl E.cell.green
  have hVc : Integrable (fun q => (conj (w q) * ((V q : ℂ) * w q)).re) (fermionConfigMeasure S N) :=
    Complex.reCLM.integrable_comp hV
  have hVr : Integrable (fun q => V q * ‖w q‖ ^ 2) (fermionConfigMeasure S N) :=
    hVc.congr (ae_of_all _ (occupiedTagged_coulomb_real V w))
  obtain ⟨hva, hcI, hce⟩ := occupiedTagColumn_integral_weighted hN w V hVr
  obtain ⟨hkI, hke⟩ := occupiedTagColumn_kinetic hN w hw
  obtain ⟨hmI, hme⟩ := occupiedTagColumn_mass hN w
  have hd : ∀ᵐ z ∂cellMeasure S, SpectatorFormDomain E z (v z) := by
    filter_upwards [hva, hferm, occupiedTagColumn_slice_ae hN w, ae_tagSlice_H1_grad hN w hw]
      with z hC hA hv hH
    refine ⟨fun k σ => ?_, fun k σ => ?_, ?_, hC⟩
    · rw [hv k σ]
      by_cases hk : k = 0
      · simpa only [hk, ite_true] using hA σ
      · rw [ite_eq_right hk]
        exact (FermionSpace S (spectators M l)).zero_mem
    · rw [hv k σ]
      by_cases hk : k = 0
      · simpa only [hk, ite_true] using (hH σ).1
      · rw [ite_eq_right hk]
        exact sectorMemH1_zero
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      have hk' : k ≠ 0 := fun hk0 => hk (Finset.mem_singleton.mpr hk0)
      have hz (σ : Fin 2) : columnSlice (v z) k σ = 0 := by
        change columnSlice (occupiedTagColumn hN w z) k σ = 0
        rw [hv k σ, ite_eq_right hk']
      simp [hz, sectorKin, sectorCoeff]
  have hCI : Integrable (fun z => E.columnCoulombForm z (v z)) (cellMeasure S) := hcI
  have hKI : Integrable (fun z => columnKinForm (v z)) (cellMeasure S) := hkI
  have hMI : Integrable (fun z => E.groundEnergy * ‖v z‖ ^ 2) (cellMeasure S) := hmI.const_mul _
  have hS : Integrable (fun z => E.spectatorForm z (v z)) (cellMeasure S) := (hKI.add hCI).sub hMI
  refine ⟨hd, hS, ?_⟩
  change (∫ z, columnKinForm (v z) + E.columnCoulombForm z (v z) -
    E.groundEnergy * ‖v z‖ ^ 2 ∂cellMeasure S) = _
  have hsum : Integrable (fun z => columnKinForm (v z) + E.columnCoulombForm z (v z))
      (cellMeasure S) := hKI.add hCI
  rw [integral_sub hsum hMI, integral_add hKI hCI, integral_const_mul]
  change (∫ z, columnKinForm (occupiedTagColumn hN w z) ∂cellMeasure S) +
    (∫ z, E.columnCoulombForm z (v z) ∂cellMeasure S) -
    E.groundEnergy * (∫ z, ‖occupiedTagColumn hN w z‖ ^ 2 ∂cellMeasure S) = _
  rw [hke, hme]
  have hcol : (∫ z, E.columnCoulombForm z (v z) ∂cellMeasure S) =
      ∫ q, V q * ‖w q‖ ^ 2 ∂fermionConfigMeasure S N := hce
  rw [hcol]
  have hRe : (∫ q, conj (w q) * ((V q : ℂ) * w q) ∂fermionConfigMeasure S N).re =
      ∫ q, V q * ‖w q‖ ^ 2 ∂fermionConfigMeasure S N := by
    have hf : Integrable (fun q => conj (w q) * ((V q : ℂ) * w q)) (fermionConfigMeasure S N) := hV
    exact (integral_re hf).symm.trans (integral_congr_ae (ae_of_all _ (occupiedTagged_coulomb_real V w)))
  change _ = (formPair S V w w).re - _ - _
  rw [formPair, Complex.add_re, hRe]
  ring

end PhysicalForm

end ThermalCrystals.Ground
