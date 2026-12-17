import ThermalCrystals.Ground.EmptyShellForm
import ThermalCrystals.GibbsNonvacuity.CoulombKato
import ThermalCrystals.GibbsTrialCoulomb
import ThermalCrystals.SharedCountClassicalInputs
import ThermalCrystals.SharedCountCalibratedPoleCore
import ThermalCrystals.LocalBlobGatedWindow

/-!
# Empty-shell Green averages and Kato graph hypotheses

The empty-shell bound tests the ground energy of a `GroundCell` on localized spectator pieces with a
radial one-electron packet inserted in an empty shell around a nucleus-free receiver `z`.

`EmptyShellForm.lean` reduced that bound (`GroundCell.shell_form_lower`) to three Coulomb/Green
inputs at the tagged receiver potential `taggedCoulomb M l hl E.cell.green z`:

1. `hU` (`integrable_taggedCoulomb_mul_norm_sq`): integrability of `taggedCoulomb · |w|²` on the
   spectator `H²` graph domain, proved unconditionally for every `z : Cell`;
2. `hY` (`GroundCell.shell_hY`): square-integrability of `V · insertMode (F.f α) (mult (F.χ α) w)`,
   proved unconditionally from `GibbsNonvacuity.tag_memLp` and `periodicGreen_memLp_two`;
3. `hpack` (`packet_coulomb_average_le`): the single-packet radial
   Coulomb average inequality on a smear-independent full-measure set of receivers `z`
   (`ae_goodGreenReceiver`) clearing the supercell nuclei by `r` (`NucleusFreeReceiver`),
   combining the one-sided Newton split (`greenPointSplitRep_exists`) with supercell neutrality
   (`nuclear_charge_total`) to yield the unconditional form bound
   `GroundCell.ae_shell_form_lower'`.

This file also provides the packet and geometry bridges
(`nucleusFreeReceiver_of_crystalNucleus`, `exists_supercell_injectivity_gt`) connecting these inputs to
the radial shell construction and the final empty-shell form assembly.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped InnerProductSpace ENNReal ComplexConjugate ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator GateKinetic

private local instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance

private local instance : μcell.IsNegInvariant :=
  ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

/-! ### Measure and torus helpers -/

private theorem vol_pos' (S : Lattice) : 0 < S.vol := abs_pos.mpr S.det_ne_zero

theorem ae_cellMeasure_iff (S : Lattice) {P : Cell → Prop} :
    (∀ᵐ θ ∂cellMeasure S, P θ) ↔ ∀ᵐ θ ∂μcell, P θ :=
  Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (vol_pos' S))

private theorem integral_cellMeasure_sub_right (S : Lattice) (F : Cell → ℝ) (z : Cell) :
    (∫ x, F (x - z) ∂cellMeasure S) = ∫ ζ, F ζ ∂cellMeasure S := by
  simp only [cellMeasure, integral_smul_measure, integral_sub_right_eq_self F z]

private theorem integral_cellMeasure_sub_left (S : Lattice) (F : Cell → ℝ) (z : Cell) :
    (∫ x, F (z - x) ∂cellMeasure S) = ∫ ζ, F ζ ∂cellMeasure S := by
  simp only [cellMeasure, integral_smul_measure, integral_sub_left_eq_self F μcell z]

private theorem μcell_singleton_zero : μcell ({0} : Set Cell) = 0 := by
  by_contra hn
  exact (measure_ne_top μcell Set.univ)
    (Set.infinite_univ.meas_eq_top ⟨μcell ({0} : Set Cell), hn, fun x _ => le_of_eq (by simp)⟩)

private theorem ae_ne_zero_μcell : ∀ᵐ θ ∂μcell, θ ≠ (0 : Cell) :=
  compl_mem_ae_iff.mpr μcell_singleton_zero

private theorem forall_of_ae_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : α → Prop} (h : ∀ᵐ a ∂(Measure.count : Measure α), P a) (a : α) : P a := by
  by_contra ha
  have h0 : (Measure.count : Measure α) {x | ¬ P x} = 0 := ae_iff.mp h
  have h1 : (1 : ℝ≥0∞) ≤ (Measure.count : Measure α) {x | ¬ P x} := by
    rw [← Measure.count_singleton' (measurableSet_singleton a)]
    exact measure_mono (Set.singleton_subset_iff.mpr ha)
  exact one_ne_zero (nonpos_iff_eq_zero.mp (h1.trans h0.le))

private theorem ae_spaceSpinMeasure_of_ae_cell (S : Lattice) {P : Cell × Fin 2 → Prop}
    (h : ∀ σ : Fin 2, ∀ᵐ x ∂cellMeasure S, P (x, σ)) :
    ∀ᵐ p ∂spaceSpinMeasure S, P p := by
  rw [ae_iff]
  have hsub : {p : Cell × Fin 2 | ¬ P p} ⊆
      ⋃ σ : Fin 2, toMeasurable (cellMeasure S) {x | ¬ P (x, σ)} ×ˢ ({σ} : Set (Fin 2)) := by
    rintro ⟨x, σ⟩ hp
    exact Set.mem_iUnion.2 ⟨σ, Set.mk_mem_prod (subset_toMeasurable _ _ hp) rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null fun σ => ?_)
  rw [Measure.prod_prod, measure_toMeasurable, ae_iff.1 (h σ), zero_mul]

private theorem integral_spaceSpinMeasure (S : Lattice) {F : Cell × Fin 2 → ℝ}
    (hF : Integrable F (spaceSpinMeasure S)) :
    (∫ p, F p ∂spaceSpinMeasure S) = ∫ x, (∑ σ : Fin 2, F (x, σ)) ∂cellMeasure S := by
  rw [spaceSpinMeasure, integral_prod _ hF]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_fintype .of_finite]
  simp [measureReal_def]

/-! ### Exact Coulomb split at `tagJoin` and `q ∘ Fin.cast hN` -/

/-- The `N`-electron conducting-Ewald Coulomb energy with the tagged electron (slot `0`) at
position `z : Cell` and the spectators at `q`. Independent of the tag's spin. -/
def taggedCoulomb {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (z : Cell) (q : Fin (spectators M l) → Cell × Fin 2) : ℝ :=
  coulomb M l hl G (tagJoin (particles_succ M hl) ((z, 0), q))

/-- The spectator-only part of `coulomb`: spectator–spectator pairs minus spectator–nucleus
attractions. -/
def spectatorCoulomb {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (q : Fin (spectators M l) → Cell × Fin 2) : ℝ :=
  letI := M.fintypeSite
  (∑ k : Fin (spectators M l), ∑ m ∈ Finset.Iio k, G ((q k).1 - (q m).1)) -
    (∑ k : Fin (spectators M l), ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * G ((q k).1 - nucleusCell M l hl j a))

theorem tagJoin_head_tail {N n : ℕ} (hN : N = n + 1) (q : Fin (n + 1) → Cell × Fin 2) :
    tagJoin hN (q 0, q ∘ Fin.succ) = q ∘ Fin.cast hN := by
  funext i
  rw [tagJoin_apply]
  dsimp only [Function.comp_apply]
  cases Fin.cast hN i using Fin.cases with
  | zero => rfl
  | succ m => rfl

theorem coulomb_tagJoin_eq_taggedCoulomb {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (p : Cell × Fin 2) (q : Fin (spectators M l) → Cell × Fin 2) :
    coulomb M l hl G (tagJoin (particles_succ M hl) (p, q)) = taggedCoulomb M l hl G p.1 q := by
  classical
  let _ := M.fintypeSite
  have hfst : ∀ i, (tagJoin (particles_succ M hl) (p, q) i).1 =
      (tagJoin (particles_succ M hl) ((p.1, 0), q) i).1 := fun i => by
    simp only [tagJoin_apply]
    cases Fin.cast (particles_succ M hl) i using Fin.cases with
    | zero => rfl
    | succ m => rfl
  unfold taggedCoulomb coulomb
  simp only [hfst]

theorem taggedCoulomb_split {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (z : Cell) (q : Fin (spectators M l) → Cell × Fin 2) :
    letI := M.fintypeSite
    taggedCoulomb M l hl G z q =
      (∑ k : Fin (spectators M l), G ((q k).1 - z)) -
        (∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G (z - nucleusCell M l hl j a)) +
        spectatorCoulomb M l hl G q := by
  classical
  let _ := M.fintypeSite
  let hN := particles_succ M hl
  let n := spectators M l
  let e : Fin (M.q * l ^ 3) ≃ Fin (n + 1) := finCongr hN
  let c' : Fin (n + 1) → Cell × Fin 2 := Fin.cons (z, 0) q
  have hc : ∀ i : Fin (M.q * l ^ 3), (tagJoin hN ((z, 0), q) i).1 = (c' (e i)).1 := fun i => by
    rw [tagJoin_apply]; rfl
  have hpair :
      (∑ i : Fin (M.q * l ^ 3), ∑ j ∈ Finset.Iio i, G ((c' (e i)).1 - (c' (e j)).1)) =
        (∑ k : Fin n, G ((q k).1 - z)) +
          ∑ k : Fin n, ∑ m ∈ Finset.Iio k, G ((q k).1 - (q m).1) := by
    have hflt : ∀ i : Fin (M.q * l ^ 3),
        (∑ j ∈ Finset.Iio i, G ((c' (e i)).1 - (c' (e j)).1)) =
          ∑ j : Fin (M.q * l ^ 3), if j < i then G ((c' (e i)).1 - (c' (e j)).1) else 0 := by
      intro i
      rw [← Finset.sum_filter]
      congr 1; ext j; simp
    simp_rw [hflt]
    rw [← Equiv.sum_comp e.symm (fun i =>
      ∑ j : Fin (M.q * l ^ 3), if j < i then G ((c' (e i)).1 - (c' (e j)).1) else 0)]
    have hinner : ∀ i' : Fin (n + 1),
        (∑ j : Fin (M.q * l ^ 3),
          if j < e.symm i' then G ((c' (e (e.symm i'))).1 - (c' (e j)).1) else 0) =
        ∑ j' : Fin (n + 1), if j' < i' then G ((c' i').1 - (c' j').1) else 0 := by
      intro i'
      rw [← Equiv.sum_comp e.symm (fun j =>
        if j < e.symm i' then G ((c' (e (e.symm i'))).1 - (c' (e j)).1) else 0)]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hlt : (e.symm j' < e.symm i') ↔ j' < i' := Iff.rfl
      simp only [e.apply_symm_apply, hlt]
    simp_rw [hinner]
    rw [Fin.sum_univ_succ]
    have hz0 : (∑ j' : Fin (n + 1), if j' < (0 : Fin (n + 1)) then
        G ((c' 0).1 - (c' j').1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j' _ => ?_
      simp
    rw [hz0, zero_add]
    have hsucc : ∀ k : Fin n,
        (∑ j' : Fin (n + 1), if j' < Fin.succ k then
          G ((c' (Fin.succ k)).1 - (c' j').1) else 0) =
        G ((q k).1 - z) + ∑ m ∈ Finset.Iio k, G ((q k).1 - (q m).1) := by
      intro k
      rw [Fin.sum_univ_succ]
      simp only [Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff, c', Fin.cons_succ, Fin.cons_zero]
      congr 1
      rw [← Finset.sum_filter]
      congr 1; ext m; simp
    simp_rw [hsucc, Finset.sum_add_distrib]
  have hnuc :
      (∑ i : Fin (M.q * l ^ 3), ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          M.charge a * G ((c' (e i)).1 - nucleusCell M l hl j a)) =
        (∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G (z - nucleusCell M l hl j a)) +
          ∑ k : Fin n, ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
            M.charge a * G ((q k).1 - nucleusCell M l hl j a) := by
    rw [← Equiv.sum_comp e.symm (fun i =>
      ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G ((c' (e i)).1 - nucleusCell M l hl j a))]
    simp only [e.apply_symm_apply]
    rw [Fin.sum_univ_succ]
    simp only [c', Fin.cons_zero, Fin.cons_succ]
  unfold taggedCoulomb coulomb spectatorCoulomb
  dsimp only [nucleusCell] at hnuc ⊢
  simp only [hc, hpair, hnuc]
  ring

theorem coulomb_cast_split {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (q : Fin (spectators M l + 1) → Cell × Fin 2) :
    letI := M.fintypeSite
    coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) =
      (∑ k : Fin (spectators M l), G ((q (Fin.succ k)).1 - (q 0).1)) -
        (∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G ((q 0).1 - nucleusCell M l hl j a)) +
        spectatorCoulomb M l hl G (q ∘ Fin.succ) := by
  rw [← tagJoin_head_tail (particles_succ M hl) q, coulomb_tagJoin_eq_taggedCoulomb,
    taggedCoulomb_split]
  rfl

/-! ### Kato `L²` / `L¹` bounds: unconditional discharge of `hU` and `hY` -/

private theorem qmp_one_shift (S : Lattice) (a : Cell) :
    QuasiMeasurePreserving (fun x : Cell × Fin 2 => x.1 - a) (spaceSpinMeasure S) μcell := by
  have h : MeasurePreserving (fun p : Cell => p + -a) μcell μcell :=
    measurePreserving_add_right μcell (-a)
  have hp : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) (cellMeasure S) :=
    Measure.quasiMeasurePreserving_fst
  have p : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) μcell :=
    ⟨measurable_fst.aemeasurable, hp.absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩
  simpa only [sub_eq_add_neg, Function.comp_def] using h.quasiMeasurePreserving.comp p

private theorem qmp_const_sub (S : Lattice) (a : Cell) :
    QuasiMeasurePreserving (fun x : Cell × Fin 2 => a - x.1) (spaceSpinMeasure S) μcell := by
  have h : MeasurePreserving (fun p : Cell => a + -p) μcell μcell :=
    (measurePreserving_add_left μcell a).comp (Measure.measurePreserving_neg μcell)
  have hp : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) (cellMeasure S) :=
    Measure.quasiMeasurePreserving_fst
  have p : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) μcell :=
    ⟨measurable_fst.aemeasurable, hp.absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩
  simpa only [sub_eq_add_neg, Function.comp_def] using h.quasiMeasurePreserving.comp p

private theorem qmp_eval_sub (S : Lattice) {m : ℕ} (i : Fin m) (a : Cell) :
    QuasiMeasurePreserving (fun x : Fin m → Cell × Fin 2 => (x i).1 - a)
      (fermionConfigMeasure S m) μcell :=
  (qmp_one_shift S a).comp
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => spaceSpinMeasure S) i)

private theorem qmp_pair_diff (S : Lattice) {m : ℕ} (i j : Fin m) (hne : j ≠ i) :
    QuasiMeasurePreserving (fun x : Fin m → Cell × Fin 2 => (x i).1 - (x j).1)
      (fermionConfigMeasure S m) μcell := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
    let f := fun t : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => t.1.1 - (t.2 k).1
    have hf : QuasiMeasurePreserving f
        ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) μcell :=
      QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun y => qmp_one_shift S (y k).1)
    exact hf.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => spaceSpinMeasure S) i).quasiMeasurePreserving

theorem memLp_green_sub_const_mul {S : Lattice} {m : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (i : Fin m) (a : Cell)
    (Φ : SpaceSpinL2 S m) (hΦ : sectorMemH2 S Φ) :
    MemLp (fun x => (G ((x i).1 - a) : ℂ) * Φ x) 2 (fermionConfigMeasure S m) := by
  let G' := evenGreen hG
  have hG'm : Measurable (fun θ => (G' θ : ℂ)) :=
    Complex.measurable_ofReal.comp (evenGreen_measurable hG)
  have hG'2 : MemLp (fun θ => (G' θ : ℂ)) 2 μcell :=
    ((periodicGreen_memLp_two hG).ae_eq (evenGreen_ae hG).symm).ofReal
  have hm := GibbsNonvacuity.tag_memLp S i (fun _ => a) measurable_const (fun _ _ => rfl)
    (fun θ => (G' θ : ℂ)) hG'm hG'2 Φ hΦ
  refine hm.ae_eq ?_
  filter_upwards [(qmp_eval_sub S i a).ae_eq_comp (evenGreen_ae hG)] with x hx
  have hx' : G' ((x i).1 - a) = G ((x i).1 - a) := hx
  change (G' ((x i).1 - a) : ℂ) * Φ x = (G ((x i).1 - a) : ℂ) * Φ x
  rw [hx']

theorem memLp_green_pair_mul {S : Lattice} {m : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (i j : Fin m) (hne : j ≠ i)
    (Φ : SpaceSpinL2 S m) (hΦ : sectorMemH2 S Φ) :
    MemLp (fun x => (G ((x i).1 - (x j).1) : ℂ) * Φ x) 2 (fermionConfigMeasure S m) := by
  let G' := evenGreen hG
  have hG'm : Measurable (fun θ => (G' θ : ℂ)) :=
    Complex.measurable_ofReal.comp (evenGreen_measurable hG)
  have hG'2 : MemLp (fun θ => (G' θ : ℂ)) 2 μcell :=
    ((periodicGreen_memLp_two hG).ae_eq (evenGreen_ae hG).symm).ofReal
  have hτm : Measurable (fun x : Fin m → Cell × Fin 2 => (x j).1) :=
    measurable_fst.comp (measurable_pi_apply j)
  have hτ : ∀ (x : Fin m → Cell × Fin 2) (θ : Cell),
      (Function.update x i (θ, (x i).2) j).1 = (x j).1 := fun x θ => by
    rw [Function.update_of_ne hne]
  have hm := GibbsNonvacuity.tag_memLp S i (fun x => (x j).1) hτm hτ
    (fun θ => (G' θ : ℂ)) hG'm hG'2 Φ hΦ
  refine hm.ae_eq ?_
  filter_upwards [(qmp_pair_diff S i j hne).ae_eq_comp (evenGreen_ae hG)] with x hx
  have hx' : G' ((x i).1 - (x j).1) = G ((x i).1 - (x j).1) := hx
  change (G' ((x i).1 - (x j).1) : ℂ) * Φ x = (G ((x i).1 - (x j).1) : ℂ) * Φ x
  rw [hx']

private theorem integrable_mul_norm_sq_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V : α → ℝ} (Φ : Lp ℂ 2 μ) (hV : MemLp (fun x => (V x : ℂ) * Φ x) 2 μ) :
    Integrable (fun x => V x * ‖Φ x‖ ^ 2) μ := by
  refine ((L2.integrable_inner (𝕜 := ℂ) Φ (hV.toLp _)).re).congr ?_
  filter_upwards [hV.coeFn_toLp] with x hx
  change (inner ℂ (Φ x) (hV.toLp _ x)).re = _
  rw [hx, show (V x : ℂ) * Φ x = (V x : ℂ) • Φ x from rfl, inner_smul_right,
    Complex.re_ofReal_mul]
  change V x * RCLike.re (inner ℂ (Φ x) (Φ x)) = _
  rw [inner_self_eq_norm_sq (𝕜 := ℂ) (Φ x)]

theorem integrable_spectatorCoulomb_mul_norm_sq {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hw : sectorMemH2 (Λ.supercell l hl) w) :
    Integrable (fun q => spectatorCoulomb M l hl G q * ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
  classical
  let _ := M.fintypeSite
  have hpair : Integrable
      (fun q => (∑ k : Fin (spectators M l), ∑ m ∈ Finset.Iio k,
        G ((q k).1 - (q m).1)) * ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
    simp_rw [Finset.sum_mul]
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun m hm => ?_
    exact integrable_mul_norm_sq_of_memLp w
      (memLp_green_pair_mul hG k m (Finset.mem_Iio.mp hm).ne w hw)
  have hnuc : Integrable
      (fun q => (∑ k : Fin (spectators M l), ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
        M.charge a * G ((q k).1 - nucleusCell M l hl j a)) * ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
    simp_rw [Finset.sum_mul]
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun a _ => ?_
    simp_rw [mul_assoc]
    exact (integrable_mul_norm_sq_of_memLp w
      (memLp_green_sub_const_mul hG k (nucleusCell M l hl j a) w hw)).const_mul (M.charge a)
  refine (hpair.sub hnuc).congr (Eventually.of_forall fun q => ?_)
  simp only [Pi.sub_apply, spectatorCoulomb]
  ring

/-- `taggedCoulomb · |w|²` is integrable on the spectator `H²` graph domain for **every**
receiver `z : Cell` (discharging `hU` of `GroundCell.shell_form_lower`). -/
theorem integrable_taggedCoulomb_mul_norm_sq {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (z : Cell) (w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hw : sectorMemH2 (Λ.supercell l hl) w) :
    Integrable (fun q => taggedCoulomb M l hl G z q * ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
  classical
  let _ := M.fintypeSite
  have hel : Integrable
      (fun q => (∑ k : Fin (spectators M l), G ((q k).1 - z)) * ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun k _ =>
      integrable_mul_norm_sq_of_memLp w (memLp_green_sub_const_mul hG k z w hw)
  have hnorm : Integrable (fun q => ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  have hconst : Integrable
      (fun q => (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
        M.charge a * G (z - nucleusCell M l hl j a)) * ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) :=
    hnorm.const_mul _
  have hspec := integrable_spectatorCoulomb_mul_norm_sq (M := M) hG w hw
  refine ((hel.sub hconst).add hspec).congr (Eventually.of_forall fun q => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, taggedCoulomb_split]
  ring

theorem memLp_coulomb_cast_mul {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (Φ : SpaceSpinL2 (Λ.supercell l hl) (spectators M l + 1))
    (hΦ : sectorMemH2 (Λ.supercell l hl) Φ) :
    MemLp (fun q => (coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) : ℂ) * Φ q) 2
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l + 1)) := by
  classical
  let _ := M.fintypeSite
  let μ := fermionConfigMeasure (Λ.supercell l hl) (spectators M l + 1)
  have h1 : MemLp (fun q => ((∑ k : Fin (spectators M l),
      G ((q (Fin.succ k)).1 - (q 0).1) : ℝ) : ℂ) * Φ q) 2 μ := by
    have heq : (fun q => ((∑ k : Fin (spectators M l),
        G ((q (Fin.succ k)).1 - (q 0).1) : ℝ) : ℂ) * Φ q) =
        fun q => ∑ k : Fin (spectators M l), (G ((q (Fin.succ k)).1 - (q 0).1) : ℂ) * Φ q := by
      funext q; push_cast; rw [Finset.sum_mul]
    rw [heq]
    exact memLp_finsetSum _ fun k _ =>
      memLp_green_pair_mul hG (Fin.succ k) 0 (Fin.succ_ne_zero k).symm Φ hΦ
  have h2 : MemLp (fun q => ((∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * G ((q 0).1 - nucleusCell M l hl j a) : ℝ) : ℂ) * Φ q) 2 μ := by
    have heq : (fun q => ((∑ j : Fin 3 → Fin l, ∑ a : M.Site,
        M.charge a * G ((q 0).1 - nucleusCell M l hl j a) : ℝ) : ℂ) * Φ q) =
        fun q => ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          (M.charge a : ℂ) * ((G ((q 0).1 - nucleusCell M l hl j a) : ℂ) * Φ q) := by
      funext q; push_cast; simp_rw [Finset.sum_mul, mul_assoc]
    rw [heq]
    exact memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun a _ =>
      (memLp_green_sub_const_mul hG 0 (nucleusCell M l hl j a) Φ hΦ).const_mul _
  have h3a : MemLp (fun q => ((∑ k : Fin (spectators M l), ∑ m ∈ Finset.Iio k,
      G ((q (Fin.succ k)).1 - (q (Fin.succ m)).1) : ℝ) : ℂ) * Φ q) 2 μ := by
    have heq : (fun q => ((∑ k : Fin (spectators M l), ∑ m ∈ Finset.Iio k,
        G ((q (Fin.succ k)).1 - (q (Fin.succ m)).1) : ℝ) : ℂ) * Φ q) =
        fun q => ∑ k : Fin (spectators M l), ∑ m ∈ Finset.Iio k,
          (G ((q (Fin.succ k)).1 - (q (Fin.succ m)).1) : ℂ) * Φ q := by
      funext q; push_cast; simp_rw [Finset.sum_mul]
    rw [heq]
    exact memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun m hm =>
      memLp_green_pair_mul hG (Fin.succ k) (Fin.succ m)
        (Fin.succ_injective _ |>.ne (Finset.mem_Iio.mp hm).ne) Φ hΦ
  have h3b : MemLp (fun q => ((∑ k : Fin (spectators M l), ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * G ((q (Fin.succ k)).1 - nucleusCell M l hl j a) : ℝ) : ℂ) * Φ q) 2 μ := by
    have heq : (fun q => ((∑ k : Fin (spectators M l), ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
        M.charge a * G ((q (Fin.succ k)).1 - nucleusCell M l hl j a) : ℝ) : ℂ) * Φ q) =
        fun q => ∑ k : Fin (spectators M l), ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          (M.charge a : ℂ) * ((G ((q (Fin.succ k)).1 - nucleusCell M l hl j a) : ℂ) * Φ q) := by
      funext q; push_cast; simp_rw [Finset.sum_mul, mul_assoc]
    rw [heq]
    exact memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun j _ =>
      memLp_finsetSum _ fun a _ =>
        (memLp_green_sub_const_mul hG (Fin.succ k) (nucleusCell M l hl j a) Φ hΦ).const_mul _
  refine ((h1.sub h2).add (h3a.sub h3b)).ae_eq (Eventually.of_forall fun q => ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [coulomb_cast_split]
  dsimp only [spectatorCoulomb, Function.comp_apply]
  push_cast
  ring

theorem shell_hY_of_isPeriodicGreen {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    {L : (Fin (spectators M l) → Cell × Fin 2) → ℝ} {c : ℝ}
    (F : ShellFamily (Λ.supercell l hl) (spectators M l) L c)
    (w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hw : sectorMemH2 (Λ.supercell l hl) w) (α : F.ι) :
    ∃ Y : SpaceSpinL2 (Λ.supercell l hl) (spectators M l + 1),
      Y =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (spectators M l + 1)]
        fun q => (coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) : ℂ) *
          insertMode _ _ (F.f α) (mult _ (F.χ α) w) q := by
  obtain ⟨hu, _⟩ := GateKinetic.graph_mult (Λ.supercell l hl) (F.D α) w hw
  obtain ⟨hΨ, _⟩ := insertMode_graph (Λ.supercell l hl) (F.f α) (F.f_graph α)
    (mult _ (F.χ α) w) hu
  have hm := memLp_coulomb_cast_mul hG _ hΨ
  exact ⟨hm.toLp _, hm.coeFn_toLp⟩

/-- Unconditional discharge of the `hY` hypothesis of `GroundCell.shell_form_lower`. -/
theorem GroundCell.shell_hY {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl)
    {L : (Fin (spectators M l) → Cell × Fin 2) → ℝ} {c : ℝ}
    (F : ShellFamily (Λ.supercell l hl) (spectators M l) L c)
    (w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hw : sectorMemH2 (Λ.supercell l hl) w) (α : F.ι) :
    ∃ Y : SpaceSpinL2 (Λ.supercell l hl) (spectators M l + 1),
      Y =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (spectators M l + 1)]
        fun q => (coulomb M l hl E.cell.green (q ∘ Fin.cast (particles_succ M hl)) : ℂ) *
          insertMode _ _ (F.f α) (mult _ (F.χ α) w) q :=
  shell_hY_of_isPeriodicGreen E.cell.green_eq F w hw α

/-! ### Radial smear averages `(E)` and `(N)` and universal `GoodGreenReceiver` set -/

/-- Every physical lift of `θ : Cell` on lattice `S` has Euclidean norm at least `r`. -/
def TorusDistGe (S : Lattice) (r : ℝ) (θ : Cell) : Prop :=
  ∀ v : Phys, greenProjection S v = θ → r ≤ ‖v‖

theorem TorusDistGe.mono {S : Lattice} {r a₀ : ℝ} (hle : r ≤ a₀) {θ : Cell}
    (h : TorusDistGe S a₀ θ) : TorusDistGe S r θ :=
  fun v hv => hle.trans (h v hv)

theorem TorusDistGe.ne_zero {S : Lattice} {r : ℝ} (hr : 0 < r) {θ : Cell}
    (h : TorusDistGe S r θ) : θ ≠ 0 := by
  rintro rfl
  have h0 : greenProjection S 0 = 0 := by
    change toCell (S.A⁻¹.mulVec 0) = 0
    rw [Matrix.mulVec_zero]
    rfl
  linarith [h 0 h0, norm_zero (E := Phys)]

/-- Receiver `z` is at torus distance at least `a₀` from every supercell nucleus. -/
def NucleusFreeReceiver {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (a₀ : ℝ) (z : Cell) : Prop :=
  ∀ (j : Fin 3 → Fin l) (s : M.Site),
    TorusDistGe (Λ.supercell l hl) a₀ (z - nucleusCell M l hl j s)

theorem NucleusFreeReceiver.mono {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {r a₀ : ℝ} (hle : r ≤ a₀) {z : Cell} (h : NucleusFreeReceiver M l hl a₀ z) :
    NucleusFreeReceiver M l hl r z :=
  fun j s => (h j s).mono hle

/-- Universal (smear-independent) regularity of `z` with respect to the Green representative `G`:
for every radial smear `(r, ρ)` and every nucleus `(j, s)` at torus distance `≥ r` from `z`, the
nuclear average equals `G (z - R) + pointShortMass ρ / S.vol`. -/
def GoodGreenReceiver {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (z : Cell) : Prop :=
  ∀ {r : ℝ} {ρ : Phys → ℝ}, GreenSmear r ρ →
    ∀ (j : Fin 3 → Fin l) (s : M.Site),
      TorusDistGe (Λ.supercell l hl) r (z - nucleusCell M l hl j s) →
      smearPotential (Λ.supercell l hl) G ρ (z - nucleusCell M l hl j s) =
        G (z - nucleusCell M l hl j s) + pointShortMass ρ / (Λ.supercell l hl).vol

theorem greenPeriodize_neg_of_radial (S : Lattice) {ρ : Phys → ℝ}
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → ρ x = ρ y) (θ : Cell) :
    greenPeriodize S ρ (-θ) = greenPeriodize S ρ θ := by
  simp only [greenPeriodize_eq_periodizedSmear]
  obtain ⟨v, rfl⟩ := toCell_surjective θ
  have hneg : -toCell v = toCell (-v) := by funext i; simp [toCell]
  rw [hneg, periodizedSmear_toCell, periodizedSmear_toCell,
    ← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  change ρ (fromCoord S (-v + fun i => (((-m) i : ℤ) : ℝ))) =
    ρ (fromCoord S (v + fun i => (m i : ℝ)))
  have hvec : (-v + fun i : Fin 3 => (((-m) i : ℤ) : ℝ)) = -(v + fun i => (m i : ℝ)) := by
    funext i; simp; ring
  have hcoord : fromCoord S (-v + fun i => (((-m) i : ℤ) : ℝ)) =
      -fromCoord S (v + fun i => (m i : ℝ)) := by
    rw [hvec]
    simp only [fromCoord, Matrix.mulVec_neg, WithLp.toLp_neg]
  rw [hcoord]
  exact hrad _ _ (norm_neg _)

theorem smearPotential_congr_ae (S : Lattice) {G G' : Cell → ℝ} (h : G =ᵐ[μcell] G')
    (ρ : Phys → ℝ) (θ : Cell) :
    smearPotential S G ρ θ = smearPotential S G' ρ θ := by
  unfold smearPotential greenPhysicalConvolution
  have hmp : MeasurePreserving (fun ζ : Cell => θ + -ζ) μcell μcell :=
    (measurePreserving_add_left μcell θ).comp (Measure.measurePreserving_neg μcell)
  refine integral_congr_ae ((ae_cellMeasure_iff S).mpr
    ((hmp.quasiMeasurePreserving.ae_eq_comp h).mono fun ζ hζ => ?_))
  have hζ' : G (θ + -ζ) = G' (θ + -ζ) := hζ
  dsimp only
  rw [sub_eq_add_neg, hζ']

theorem integral_greenPeriodize_electronic (S : Lattice) (G : Cell → ℝ) (ρ : Phys → ℝ)
    (y z : Cell) :
    (∫ x, G (y - x) * greenPeriodize S ρ (x - z) ∂cellMeasure S) =
      smearPotential S G ρ (y - z) := by
  have h := integral_cellMeasure_sub_right S
    (fun ζ => G ((y - z) - ζ) * greenPeriodize S ρ ζ) z
  simpa only [sub_sub_sub_cancel_right, smearPotential, greenPhysicalConvolution,
    cellMeasure] using h

theorem integral_greenPeriodize_nuclear (S : Lattice) (G : Cell → ℝ) {ρ : Phys → ℝ}
    (hrad : ∀ u v : Phys, ‖u‖ = ‖v‖ → ρ u = ρ v) (z R : Cell) :
    (∫ x, G (x - R) * greenPeriodize S ρ (x - z) ∂cellMeasure S) =
      smearPotential S G ρ (z - R) := by
  have h1 : ∀ x : Cell, greenPeriodize S ρ (x - z) = greenPeriodize S ρ (z - x) := fun x => by
    rw [← greenPeriodize_neg_of_radial S hrad (z - x), neg_sub]
  simp_rw [h1]
  have h := integral_cellMeasure_sub_left S
    (fun ζ => G ((z - R) - ζ) * greenPeriodize S ρ ζ) z
  simpa only [sub_sub_sub_cancel_left, smearPotential, greenPhysicalConvolution,
    cellMeasure] using h

theorem greenPeriodize_pointShort_eq_zero {S : Lattice} {r : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear r ρ) {θ : Cell} (hd : TorusDistGe S r θ) :
    greenPeriodize S (pointShort ρ) θ = 0 := by
  rw [greenPeriodize_eq_periodizedSmear]
  obtain ⟨v, rfl⟩ := toCell_surjective θ
  rw [periodizedSmear_toCell]
  have hz : ∀ m : Fin 3 → ℤ,
      pointShort ρ (fromCoord S (v + fun i => (m i : ℝ))) = 0 := fun m => by
    apply pointShort_zero_outside newtonEnclosedMassLaw hρ
    apply hd
    change toCell (toCoord S (fromCoord S (v + fun i => (m i : ℝ)))) = toCell v
    rw [toCoord_fromCoord]
    exact toCell_add_int v m
  exact (tsum_congr fun m => hz m).trans tsum_zero

/-- Almost every torus point `z` is a `GoodGreenReceiver`, with a full-measure set independent of
the smear radius and profile. -/
theorem ae_goodGreenReceiver {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) :
    ∀ᵐ z ∂cellMeasure (Λ.supercell l hl), GoodGreenReceiver M l hl G z := by
  let _ := M.fintypeSite
  rw [ae_cellMeasure_iff]
  obtain ⟨Ĝ, hrep⟩ := greenPointSplitRep_exists hG
  have hall : ∀ᵐ z ∂μcell, ∀ (j : Fin 3 → Fin l) (s : M.Site),
      G (z - nucleusCell M l hl j s) = Ĝ (z - nucleusCell M l hl j s) := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro s
    exact (measurePreserving_sub_right μcell
      (nucleusCell M l hl j s)).quasiMeasurePreserving.ae_eq_comp hrep.1
  filter_upwards [hall] with z hz r ρ hρ j s hd
  have h0 := hrep.2 r ρ hρ _ (hd.ne_zero hρ.radius_pos)
  rw [← hz j s, greenPeriodize_pointShort_eq_zero hρ hd] at h0
  linarith

theorem ae_electronic_smearPotential_le {S : Lattice} {n : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (z : Cell) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) :
    ∀ᵐ q ∂fermionConfigMeasure S n, ∀ k : Fin n,
      smearPotential S G ρ ((q k).1 - z) ≤
        G ((q k).1 - z) + pointShortMass ρ / S.vol := by
  obtain ⟨Ĝ, hrep⟩ := greenPointSplitRep_exists hG
  have hθ : ∀ᵐ θ ∂μcell, θ ≠ 0 ∧ G θ = Ĝ θ := ae_ne_zero_μcell.and hrep.1
  rw [ae_all_iff]; intro k
  filter_upwards [(qmp_eval_sub S k z).ae hθ] with q ⟨hne, heq⟩
  have hsplit := hrep.2 r ρ hρ ((q k).1 - z) hne
  have hnn : 0 ≤ greenPeriodize S (pointShort ρ) ((q k).1 - z) :=
    greenPeriodize_nonneg
      (fun y hy => (pointShort_bounds newtonEnclosedMassLaw hρ hy).1) hne
  linarith

/-! ### Radial packets and packet/geometry bridges -/

/-- `f : OneMode S` has radial spatial probability density `ρ` (`GreenSmear r ρ`) centred at `z`:
for `cellMeasure S`-a.e. `x`, `∑ σ : Fin 2, ‖f (x, σ)‖ ^ 2 = greenPeriodize S ρ (x - z)`. -/
def IsRadialPacket (S : Lattice) (z : Cell) (r : ℝ) (ρ : Phys → ℝ) (f : OneMode S) : Prop :=
  GreenSmear r ρ ∧
    ∀ᵐ x ∂cellMeasure S, (∑ σ : Fin 2, ‖f (x, σ)‖ ^ 2) = greenPeriodize S ρ (x - z)

theorem greenSmear_sq {r : ℝ} {ψ : Phys → ℝ} (hr : 0 < r) (hψ : ContDiff ℝ ∞ ψ)
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → ψ x = ψ y)
    (hsupp : Function.support ψ ⊆ ball 0 r) (hunit : (∫ y, ψ y ^ 2) = 1) :
    GreenSmear r (fun y => ψ y ^ 2) where
  radius_pos := hr
  smooth := hψ.pow 2
  radial x y hxy := by rw [hrad x y hxy]
  nonneg x := sq_nonneg (ψ x)
  support_ball := by
    intro x hx
    exact hsupp fun h0 => hx (by simp [h0])
  integrable := by
    refine (hψ.pow 2).continuous.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) ?_
    intro x hx
    exact ball_subset_closedBall (hsupp fun h0 => hx (by simp [h0]))
  mass_one := hunit

theorem periodizedSmear_sq_eq_greenPeriodize (S : Lattice) {ψ : Phys → ℝ} {r : ℝ}
    (hr : r < greenInjectivityRadius S) (hsupp : Function.support ψ ⊆ closedBall 0 r)
    (θ : Cell) :
    (periodizedSmear S ψ θ) ^ 2 = greenPeriodize S (fun y => ψ y ^ 2) θ := by
  classical
  rw [greenPeriodize_eq_periodizedSmear]
  obtain ⟨v, rfl⟩ := toCell_surjective θ
  simp only [periodizedSmear_toCell]
  let x (m : Fin 3 → ℤ) := fromCoord S (v + fun i => (m i : ℝ))
  let u (m : Fin 3 → ℤ) := ψ (x m)
  have distinct {m n : Fin 3 → ℤ} (hm : u m ≠ 0) (hn : u n ≠ 0) : m = n := by
    by_contra h
    have e : x m - x n = greenLatticeVector S (m - n) := by
      change fromCoord S _ - fromCoord S _ = fromCoord S _
      simp only [fromCoord, ← WithLp.toLp_sub, ← Matrix.mulVec_sub]
      congr 1; ext i; simp; rfl
    have lower := (greenInjectivityRadius_spec S).2.2 (m - n) (sub_ne_zero.mpr h)
    rw [← e, ← dist_eq_norm] at lower
    have h₁ := mem_closedBall.mp (hsupp hm)
    have h₂ := mem_closedBall.mp (hsupp hn)
    linarith [dist_triangle_right (x m) (x n) 0]
  change (∑' m, u m) ^ 2 = ∑' m, u m ^ 2
  by_cases hit : ∃ m, u m ≠ 0
  · obtain ⟨m, hm⟩ := hit
    have out (n : Fin 3 → ℤ) (hn : n ≠ m) : u n = 0 := by_contra fun h => hn (distinct h hm)
    rw [tsum_eq_single m out, tsum_eq_single m (fun n hn => by rw [out n hn]; norm_num)]
  · push Not at hit
    simp [hit]

theorem isRadialPacket_of_periodizedSmear_rev (S : Lattice) {r : ℝ} {ψ : Phys → ℝ}
    (hr : 0 < r) (hfit : r < greenInjectivityRadius S) (hψ : ContDiff ℝ ∞ ψ)
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → ψ x = ψ y)
    (hsupp : Function.support ψ ⊆ ball 0 r) (hunit : (∫ y, ψ y ^ 2) = 1)
    (s₀ : Fin 2) (z : Cell) (f : OneMode S)
    (hf : ∀ᵐ p ∂spaceSpinMeasure S,
      f p = if p.2 = s₀ then (periodizedSmear S ψ (z - p.1) : ℂ) else 0) :
    IsRadialPacket S z r (fun y => ψ y ^ 2) f := by
  have hsm := greenSmear_sq hr hψ hrad hsupp hunit
  refine ⟨hsm, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hf] with x hx
  have hx' : ∀ σ : Fin 2,
      f (x, σ) = if σ = s₀ then (periodizedSmear S ψ (z - x) : ℂ) else 0 :=
    forall_of_ae_count hx
  have hsum : (∑ σ : Fin 2, ‖f (x, σ)‖ ^ 2) = (periodizedSmear S ψ (z - x)) ^ 2 := by
    have hterm : ∀ σ : Fin 2,
        ‖f (x, σ)‖ ^ 2 = if σ = s₀ then (periodizedSmear S ψ (z - x)) ^ 2 else 0 := fun σ => by
      rw [hx' σ]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum, periodizedSmear_sq_eq_greenPeriodize S hfit (hsupp.trans ball_subset_closedBall),
    ← greenPeriodize_neg_of_radial S hsm.radial (z - x), neg_sub]

theorem nucleusFreeReceiver_of_crystalNucleus {Λ : Lattice} (M : NeutralMotif Λ)
    (l : ℕ) (hl : 1 ≤ l) {a₀ : ℝ} {y : Phys}
    (hy : ∀ (s : M.Site) (n : Fin 3 → ℤ), a₀ ≤ ‖y - crystalNucleus M ⟨s, n⟩‖) :
    NucleusFreeReceiver M l hl a₀ (greenProjection (Λ.supercell l hl) y) := by
  intro j s v hv
  let S := Λ.supercell l hl
  let d : Phys := (y - M.nuclearPosition l j s) - v
  have hcoord_sub : ∀ a b : Phys, toCoord S (a - b) = toCoord S a - toCoord S b := fun a b => by
    simp only [toCoord, ← Matrix.mulVec_sub]; rfl
  have hcell_sub : ∀ a b : Fin 3 → ℝ, toCell (a - b) = toCell a - toCell b := fun a b => by
    funext i; simp [toCell]
  have hd0 : toCell (toCoord S d) = 0 := by
    dsimp only [d]
    rw [hcoord_sub, hcoord_sub, hcell_sub, hcell_sub]
    change (greenProjection S y - nucleusCell M l hl j s) - greenProjection S v = 0
    rw [hv, sub_self]
  choose m hm using fun i : Fin 3 =>
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrFun hd0 i)
  have hdm : toCoord S d = fun i => (m i : ℝ) := by
    funext i
    have hmi := hm i
    rw [zsmul_one] at hmi
    exact hmi.symm
  have hd_eq : d = fromCoord S (fun i => (m i : ℝ)) := by
    rw [← fromCoord_toCoord S d, hdm]
  have hneg : fromCoord S (fun i => ((-m) i : ℝ)) = -d := by
    rw [hd_eq]
    ext k
    simp [fromCoord, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have hv_eq : v = y - crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * (-m) i⟩ := by
    rw [← nuclearPosition_sub_fromCoord M l hl j s (-m), hneg]
    dsimp only [d]
    abel
  rw [hv_eq]
  exact hy s _

theorem greenInjectivityRadius_le_supercell (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) :
    greenInjectivityRadius Λ ≤ greenInjectivityRadius (Λ.supercell l hl) := by
  rw [BlobBudget.window_supercell_injectivity Λ l hl]
  exact le_mul_of_one_le_left (greenInjectivityRadius_spec Λ).1.le (by exact_mod_cast hl)

theorem exists_supercell_injectivity_gt (Λ : Lattice) (R : ℝ) :
    ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      R < greenInjectivityRadius (Λ.supercell l hl) := by
  refine ⟨⌈R / greenInjectivityRadius Λ⌉₊ + 1, fun l hl hL => ?_⟩
  have hpos := (greenInjectivityRadius_spec Λ).1
  rw [BlobBudget.window_supercell_injectivity Λ l hl, ← div_lt_iff₀ hpos]
  exact (Nat.le_ceil _).trans_lt (by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hL))

/-! ### Single-packet radial Coulomb average (`packet_coulomb_average_le`) -/

theorem IsRadialPacket.ae_norm_sq_le {S : Lattice} {z : Cell} {r : ℝ} {ρ : Phys → ℝ}
    {f : OneMode S} (hf : IsRadialPacket S z r ρ f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ p ∂spaceSpinMeasure S, ‖f p‖ ^ 2 ≤ B := by
  let P : C(Cell, ℝ) :=
    ⟨fun x => greenPeriodize S ρ (x - z),
      (greenPeriodize_continuous S hf.1.smooth hf.1.hasCompactSupport').comp
        (continuous_id.sub continuous_const)⟩
  refine ⟨‖P‖, norm_nonneg P, ae_spaceSpinMeasure_of_ae_cell S fun σ => ?_⟩
  filter_upwards [hf.2] with x hx
  have h1 : ‖f (x, σ)‖ ^ 2 ≤ ∑ τ : Fin 2, ‖f (x, τ)‖ ^ 2 :=
    Finset.single_le_sum (f := fun τ => ‖f (x, τ)‖ ^ 2)
      (fun τ _ => sq_nonneg _) (Finset.mem_univ σ)
  have h2 : P x ≤ ‖P‖ :=
    (le_abs_self (P x)).trans (by simpa [Real.norm_eq_abs] using P.norm_coe_le_norm x)
  exact h1.trans (hx.trans_le h2)

theorem IsRadialPacket.norm_sq_eq_one {S : Lattice} {z : Cell} {r : ℝ} {ρ : Phys → ℝ}
    {f : OneMode S} (hf : IsRadialPacket S z r ρ f) :
    (∫ p, ‖f p‖ ^ 2 ∂spaceSpinMeasure S) = 1 := by
  have hf_int : Integrable (fun p => ‖f p‖ ^ 2) (spaceSpinMeasure S) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [integral_spaceSpinMeasure S hf_int, integral_congr_ae hf.2,
    integral_cellMeasure_sub_right]
  simp only [greenPeriodize_eq_periodizedSmear]
  exact (periodizedSmear_mass S hf.1.smooth hf.1.hasCompactSupport').trans hf.1.mass_one

private theorem integrable_spaceSpin_fst (S : Lattice) {g : Cell → ℝ}
    (hg : Integrable g (cellMeasure S)) :
    Integrable (fun p : Cell × Fin 2 => g p.1) (spaceSpinMeasure S) := by
  simpa only [spaceSpinMeasure, mul_one] using
    hg.mul_prod (Integrable.of_finite : Integrable (fun _ : Fin 2 => (1 : ℝ)) Measure.count)

private theorem integrable_spaceSpin_sub_right (S : Lattice) {G' : Cell → ℝ}
    (hG' : Integrable G' μcell) (R : Cell) :
    Integrable (fun p : Cell × Fin 2 => G' (p.1 - R)) (spaceSpinMeasure S) := by
  have hG'c : Integrable G' (cellMeasure S) := hG'.smul_measure ENNReal.ofReal_ne_top
  have hmp : MeasurePreserving (fun x : Cell => x + -R) (cellMeasure S) (cellMeasure S) :=
    (measurePreserving_add_right μcell (-R)).smul_measure (ENNReal.ofReal S.vol)
  have hsub : Integrable (fun x : Cell => G' (x - R)) (cellMeasure S) :=
    (memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hG'c).comp_measurePreserving hmp)).congr
      (Eventually.of_forall fun x => by dsimp only [Function.comp_apply]; rw [← sub_eq_add_neg])
  exact integrable_spaceSpin_fst S hsub

private theorem integrable_spaceSpin_const_sub (S : Lattice) {G' : Cell → ℝ}
    (hG' : Integrable G' μcell) (y : Cell) :
    Integrable (fun p : Cell × Fin 2 => G' (y - p.1)) (spaceSpinMeasure S) := by
  have hG'c : Integrable G' (cellMeasure S) := hG'.smul_measure ENNReal.ofReal_ne_top
  have hmp : MeasurePreserving (fun x : Cell => y + -x) (cellMeasure S) (cellMeasure S) :=
    ((measurePreserving_add_left μcell y).comp
      (Measure.measurePreserving_neg μcell)).smul_measure (ENNReal.ofReal S.vol)
  have hsub : Integrable (fun x : Cell => G' (y - x)) (cellMeasure S) :=
    (memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hG'c).comp_measurePreserving hmp)).congr
      (Eventually.of_forall fun x => by dsimp only [Function.comp_apply]; rw [← sub_eq_add_neg])
  exact integrable_spaceSpin_fst S hsub

private theorem IsRadialPacket.integrable_mul_norm_sq {S : Lattice} {z : Cell} {r : ℝ}
    {ρ : Phys → ℝ} {f : OneMode S} (hf : IsRadialPacket S z r ρ f)
    {K : Cell × Fin 2 → ℝ} (hK : Integrable K (spaceSpinMeasure S)) :
    Integrable (fun p => K p * ‖f p‖ ^ 2) (spaceSpinMeasure S) := by
  obtain ⟨B, _, hB⟩ := hf.ae_norm_sq_le
  have hfm : AEStronglyMeasurable (fun p => ‖f p‖ ^ 2) (spaceSpinMeasure S) :=
    (Lp.aestronglyMeasurable f).norm.pow 2
  refine (hK.bdd_mul (c := B) hfm ?_).congr
    (Eventually.of_forall fun p => mul_comm _ _)
  filter_upwards [hB] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hp

theorem IsRadialPacket.integrable_electronic_slice {S : Lattice} {z : Cell} {r : ℝ}
    {ρ : Phys → ℝ} {f : OneMode S} (hf : IsRadialPacket S z r ρ f)
    {G' : Cell → ℝ} (hG' : Integrable G' μcell) (y : Cell) :
    Integrable (fun p : Cell × Fin 2 => G' (y - p.1) * ‖f p‖ ^ 2) (spaceSpinMeasure S) :=
  hf.integrable_mul_norm_sq (integrable_spaceSpin_const_sub S hG' y)

theorem IsRadialPacket.integral_electronic {S : Lattice} {z : Cell} {r : ℝ}
    {ρ : Phys → ℝ} {f : OneMode S} (hf : IsRadialPacket S z r ρ f)
    {G' : Cell → ℝ} (hG' : Integrable G' μcell) (y : Cell) :
    (∫ p, G' (y - p.1) * ‖f p‖ ^ 2 ∂spaceSpinMeasure S) = smearPotential S G' ρ (y - z) := by
  rw [integral_spaceSpinMeasure S (hf.integrable_electronic_slice hG' y)]
  simp_rw [← Finset.mul_sum]
  have hcongr : (fun x => G' (y - x) * ∑ σ : Fin 2, ‖f (x, σ)‖ ^ 2) =ᵐ[cellMeasure S]
      fun x => G' (y - x) * greenPeriodize S ρ (x - z) := by
    filter_upwards [hf.2] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr, integral_greenPeriodize_electronic]

theorem IsRadialPacket.integrable_nuclear_slice {S : Lattice} {z : Cell} {r : ℝ}
    {ρ : Phys → ℝ} {f : OneMode S} (hf : IsRadialPacket S z r ρ f)
    {G' : Cell → ℝ} (hG' : Integrable G' μcell) (R : Cell) :
    Integrable (fun p : Cell × Fin 2 => G' (p.1 - R) * ‖f p‖ ^ 2) (spaceSpinMeasure S) :=
  hf.integrable_mul_norm_sq (integrable_spaceSpin_sub_right S hG' R)

theorem IsRadialPacket.integral_nuclear {S : Lattice} {z : Cell} {r : ℝ}
    {ρ : Phys → ℝ} {f : OneMode S} (hf : IsRadialPacket S z r ρ f)
    {G' : Cell → ℝ} (hG' : Integrable G' μcell) (R : Cell) :
    (∫ p, G' (p.1 - R) * ‖f p‖ ^ 2 ∂spaceSpinMeasure S) = smearPotential S G' ρ (z - R) := by
  rw [integral_spaceSpinMeasure S (hf.integrable_nuclear_slice hG' R)]
  simp_rw [← Finset.mul_sum]
  have hcongr : (fun x => G' (x - R) * ∑ σ : Fin 2, ‖f (x, σ)‖ ^ 2) =ᵐ[cellMeasure S]
      fun x => G' (x - R) * greenPeriodize S ρ (x - z) := by
    filter_upwards [hf.2] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr, integral_greenPeriodize_nuclear S G' hf.1.radial]

theorem IsRadialPacket.integrable_electronic_prod {S : Lattice} {n : ℕ} {z : Cell} {r : ℝ}
    {ρ : Phys → ℝ} {f : OneMode S} (hf : IsRadialPacket S z r ρ f)
    {G' : Cell → ℝ} (hG'm : Measurable G') (hG'1 : Integrable G' μcell)
    (k : Fin n) (u : SpaceSpinL2 S n) :
    Integrable
      (fun p : (Cell × Fin 2) × (Fin n → Cell × Fin 2) =>
        G' ((p.2 k).1 - p.1.1) * (‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2))
      ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) := by
  let μ₁ := spaceSpinMeasure S
  let μ_n := fermionConfigMeasure S n
  let F₀ : (Cell × Fin 2) × (Fin n → Cell × Fin 2) → ℝ :=
    fun p => G' ((p.2 k).1 - p.1.1) * ‖u p.2‖ ^ 2
  have hu_norm : Integrable (fun q => ‖u q‖ ^ 2) μ_n :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have hF₀_meas : AEStronglyMeasurable F₀ (μ₁.prod μ_n) := by
    have hm1 : Measurable (fun p : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => G' ((p.2 k).1 - p.1.1)) :=
      hG'm.comp (by fun_prop)
    have hm2 : AEStronglyMeasurable
        (fun p : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => ‖u p.2‖ ^ 2) (μ₁.prod μ_n) :=
      ((Lp.aestronglyMeasurable u).norm.pow 2).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact hm1.aestronglyMeasurable.mul hm2
  have hF₀_int : Integrable F₀ (μ₁.prod μ_n) := by
    rw [integrable_prod_iff' hF₀_meas]
    refine ⟨Eventually.of_forall fun q =>
      (integrable_spaceSpin_const_sub S hG'1 (q k).1).mul_const (‖u q‖ ^ 2), ?_⟩
    let C₀ : ℝ := ∫ ζ, (∑ _σ : Fin 2, ‖G' ζ‖) ∂cellMeasure S
    have hslice : ∀ q : Fin n → Cell × Fin 2,
        (∫ p₁, ‖F₀ (p₁, q)‖ ∂μ₁) = C₀ * ‖u q‖ ^ 2 := fun q => by
      have hpt : (fun p₁ : Cell × Fin 2 => ‖F₀ (p₁, q)‖) =
          fun p₁ => ‖G' ((q k).1 - p₁.1)‖ * ‖u q‖ ^ 2 := by
        funext p₁
        dsimp only [F₀]
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      rw [hpt, integral_mul_const]
      congr 1
      rw [integral_spaceSpinMeasure S (integrable_spaceSpin_const_sub S hG'1.norm (q k).1)]
      exact integral_cellMeasure_sub_left S (fun ζ => ∑ _σ : Fin 2, ‖G' ζ‖) (q k).1
    simp_rw [hslice]
    exact hu_norm.const_mul C₀
  obtain ⟨B, _, hB⟩ := hf.ae_norm_sq_le
  have hf_meas : AEStronglyMeasurable
      (fun p : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => ‖f p.1‖ ^ 2) (μ₁.prod μ_n) :=
    ((Lp.aestronglyMeasurable f).norm.pow 2).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  refine (hF₀_int.bdd_mul (c := B) hf_meas ?_).congr (Eventually.of_forall fun p => ?_)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp
  · dsimp only [F₀]
    ring

/-- **Single-packet Coulomb average inequality.** Inserting a radial packet `f` (`IsRadialPacket`)
centred at a `GoodGreenReceiver` `z` that clears all supercell nuclei by `r` (`NucleusFreeReceiver`)
has expected Coulomb energy at most `∫ taggedCoulomb z · |u|²`. -/
theorem packet_coulomb_average_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    {z : Cell} (hzGood : GoodGreenReceiver M l hl G z)
    {r : ℝ} {ρ : Phys → ℝ} {f : OneMode (Λ.supercell l hl)}
    (hf : IsRadialPacket (Λ.supercell l hl) z r ρ f)
    (hzNuc : NucleusFreeReceiver M l hl r z)
    (u : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hu : sectorMemH2 (Λ.supercell l hl) u)
    (Y : SpaceSpinL2 (Λ.supercell l hl) (spectators M l + 1))
    (hY : Y =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (spectators M l + 1)]
      fun q => (coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) : ℂ) *
        insertMode (Λ.supercell l hl) (spectators M l) f u q) :
    (inner ℂ (insertMode (Λ.supercell l hl) (spectators M l) f u) Y).re ≤
      ∫ q, taggedCoulomb M l hl G z q * ‖u q‖ ^ 2
        ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l) := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  let n := spectators M l
  let μ₁ := spaceSpinMeasure S
  let μ_n := fermionConfigMeasure S n
  let μ_succ := fermionConfigMeasure S (n + 1)
  let G' := evenGreen hG
  have hG'm : Measurable G' := evenGreen_measurable hG
  have hG'1 : Integrable G' μcell := hG.1.congr (evenGreen_ae hG).symm
  let m : ℝ := pointShortMass ρ / S.vol
  have hf_norm : Integrable (fun p => ‖f p‖ ^ 2) μ₁ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hu_norm : Integrable (fun q => ‖u q‖ ^ 2) μ_n :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  -- Step 1: express Re ⟪Ψ, Y⟫ as a real configuration integral on Fin (n + 1)
  let Ψ := insertMode S n f u
  have hinner : (inner ℂ Ψ Y).re =
      ∫ q, coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) *
        (‖f (q 0)‖ ^ 2 * ‖u (q ∘ Fin.succ)‖ ^ 2) ∂μ_succ := by
    rw [L2.inner_def]
    change RCLike.re (∫ q, inner ℂ (Ψ q) (Y q) ∂μ_succ) = _
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) Ψ Y)]
    refine integral_congr_ae ?_
    filter_upwards [hY, insertMode_ae S f u] with q hYq hΨq
    change (inner ℂ (Ψ q) (Y q)).re = _
    rw [hYq, show (coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) : ℂ) * Ψ q =
      (coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) : ℂ) • Ψ q from rfl,
      inner_smul_right, Complex.re_ofReal_mul]
    change coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) *
      RCLike.re (inner ℂ (Ψ q) (Ψ q)) = _
    rw [inner_self_eq_norm_sq (𝕜 := ℂ) (Ψ q), hΨq, norm_mul, mul_pow]
  -- Step 2: pull back to μ₁.prod μ_n and expand coulomb_cast_split
  have hd := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) (0 : Fin (n + 1))
  let F_raw : (Cell × Fin 2) × (Fin n → Cell × Fin 2) → ℝ := fun p =>
    ((∑ k : Fin n, G ((p.2 k).1 - p.1.1)) -
      (∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G (p.1.1 - nucleusCell M l hl j a)) +
      spectatorCoulomb M l hl G p.2) * (‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2)
  have hpull : (inner ℂ Ψ Y).re = ∫ p, F_raw p ∂(μ₁.prod μ_n) := by
    rw [hinner, ← hd.integral_comp' F_raw]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [Function.comp_apply, F_raw]
    rw [coulomb_cast_split]
    rfl
  -- Step 3: replace G by G' a.e. in electronic and nuclear terms
  let T₁' : (Cell × Fin 2) × (Fin n → Cell × Fin 2) → ℝ := fun p =>
    ∑ k : Fin n, G' ((p.2 k).1 - p.1.1) * (‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2)
  let T₂' : (Cell × Fin 2) × (Fin n → Cell × Fin 2) → ℝ := fun p =>
    ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      ((M.charge a * (G' (p.1.1 - nucleusCell M l hl j a) * ‖f p.1‖ ^ 2)) * ‖u p.2‖ ^ 2)
  let T₃ : (Cell × Fin 2) × (Fin n → Cell × Fin 2) → ℝ := fun p =>
    ‖f p.1‖ ^ 2 * (spectatorCoulomb M l hl G p.2 * ‖u p.2‖ ^ 2)
  have hae_el : ∀ᵐ p ∂(μ₁.prod μ_n), ∀ k : Fin n,
      G ((p.2 k).1 - p.1.1) = G' ((p.2 k).1 - p.1.1) := by
    rw [ae_all_iff]; intro k
    have hqmp : QuasiMeasurePreserving
        (fun p : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => (p.2 k).1 - p.1.1)
        (μ₁.prod μ_n) μcell :=
      QuasiMeasurePreserving.prod_of_left (by fun_prop)
        (ae_of_all _ fun p₂ => qmp_const_sub S (p₂ k).1)
    exact hqmp.ae_eq_comp (evenGreen_ae hG).symm
  have hae_nuc : ∀ᵐ p ∂(μ₁.prod μ_n), ∀ (j : Fin 3 → Fin l) (a : M.Site),
      G (p.1.1 - nucleusCell M l hl j a) = G' (p.1.1 - nucleusCell M l hl j a) := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro a
    exact ((qmp_one_shift S (nucleusCell M l hl j a)).comp
      Measure.quasiMeasurePreserving_fst).ae_eq_comp (evenGreen_ae hG).symm
  have hF_ae : F_raw =ᵐ[μ₁.prod μ_n] fun p => T₁' p - T₂' p + T₃ p := by
    filter_upwards [hae_el, hae_nuc] with p hel hnuc
    have hel' : (∑ k : Fin n, G ((p.2 k).1 - p.1.1)) = ∑ k : Fin n, G' ((p.2 k).1 - p.1.1) :=
      Finset.sum_congr rfl fun k _ => hel k
    have hnuc' : (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
        M.charge a * G (p.1.1 - nucleusCell M l hl j a)) =
        ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          M.charge a * G' (p.1.1 - nucleusCell M l hl j a) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        congrArg (M.charge a * ·) (hnuc j a)
    dsimp only [F_raw, T₁', T₂', T₃]
    rw [hel', hnuc']
    simp only [sub_mul, add_mul, Finset.sum_mul, mul_assoc]
    ring
  have hT₁_int : Integrable T₁' (μ₁.prod μ_n) :=
    integrable_finsetSum _ fun k _ => hf.integrable_electronic_prod hG'm hG'1 k u
  have hT₂_int : Integrable T₂' (μ₁.prod μ_n) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      ((hf.integrable_nuclear_slice hG'1 (nucleusCell M l hl j a)).const_mul
        (M.charge a)).mul_prod hu_norm
  have hspec_int : Integrable (fun q => spectatorCoulomb M l hl G q * ‖u q‖ ^ 2) μ_n :=
    integrable_spectatorCoulomb_mul_norm_sq hG u hu
  have hT₃_int : Integrable T₃ (μ₁.prod μ_n) :=
    hf_norm.mul_prod hspec_int
  have hT₁₂_int : Integrable (fun p => T₁' p - T₂' p) (μ₁.prod μ_n) := hT₁_int.sub hT₂_int
  have hsplit_int : (inner ℂ Ψ Y).re =
      (∫ p, T₁' p ∂(μ₁.prod μ_n)) - (∫ p, T₂' p ∂(μ₁.prod μ_n)) +
        (∫ p, T₃ p ∂(μ₁.prod μ_n)) := by
    rw [hpull, integral_congr_ae hF_ae,
      integral_add hT₁₂_int hT₃_int, integral_sub hT₁_int hT₂_int]
  -- Step 4a: electronic term bound
  have hel_each_int : ∀ k : Fin n,
      Integrable (fun q => G ((q k).1 - z) * ‖u q‖ ^ 2) μ_n := fun k =>
    integrable_mul_norm_sq_of_memLp u (memLp_green_sub_const_mul hG k z u hu)
  have hel_bound : (∫ p, T₁' p ∂(μ₁.prod μ_n)) ≤
      (∫ q, (∑ k : Fin n, G ((q k).1 - z)) * ‖u q‖ ^ 2 ∂μ_n) +
        (n : ℝ) * (m * ∫ q, ‖u q‖ ^ 2 ∂μ_n) := by
    rw [integral_finsetSum _ fun k _ => hf.integrable_electronic_prod hG'm hG'1 k u]
    have hk_le : ∀ k : Fin n,
        (∫ p, G' ((p.2 k).1 - p.1.1) * (‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2) ∂(μ₁.prod μ_n)) ≤
          (∫ q, G ((q k).1 - z) * ‖u q‖ ^ 2 ∂μ_n) + m * ∫ q, ‖u q‖ ^ 2 ∂μ_n := by
      intro k
      have hprod_k := hf.integrable_electronic_prod hG'm hG'1 k u
      have hslice_eq : ∀ q : Fin n → Cell × Fin 2,
          (∫ p₁, G' ((q k).1 - p₁.1) * (‖f p₁‖ ^ 2 * ‖u q‖ ^ 2) ∂μ₁) =
            smearPotential S G ρ ((q k).1 - z) * ‖u q‖ ^ 2 := fun q => by
        simp_rw [← mul_assoc]
        rw [integral_mul_const, hf.integral_electronic hG'1,
          smearPotential_congr_ae S (evenGreen_ae hG)]
      rw [integral_prod_symm _ hprod_k, integral_congr_ae (Eventually.of_forall hslice_eq)]
      have hsm_int : Integrable (fun q => smearPotential S G ρ ((q k).1 - z) * ‖u q‖ ^ 2) μ_n :=
        hprod_k.integral_prod_right.congr (Eventually.of_forall hslice_eq)
      have hrhs_int : Integrable (fun q => (G ((q k).1 - z) + m) * ‖u q‖ ^ 2) μ_n := by
        simp_rw [add_mul]
        exact (hel_each_int k).add (hu_norm.const_mul m)
      calc (∫ q, smearPotential S G ρ ((q k).1 - z) * ‖u q‖ ^ 2 ∂μ_n)
          ≤ ∫ q, (G ((q k).1 - z) + m) * ‖u q‖ ^ 2 ∂μ_n := by
            refine integral_mono_ae hsm_int hrhs_int ?_
            filter_upwards [ae_electronic_smearPotential_le hG z hf.1] with q hq
            exact mul_le_mul_of_nonneg_right (hq k) (sq_nonneg _)
        _ = (∫ q, G ((q k).1 - z) * ‖u q‖ ^ 2 ∂μ_n) + m * ∫ q, ‖u q‖ ^ 2 ∂μ_n := by
            simp_rw [add_mul]
            rw [integral_add (hel_each_int k) (hu_norm.const_mul m), integral_const_mul]
    calc (∑ k : Fin n, ∫ p, G' ((p.2 k).1 - p.1.1) * (‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2) ∂(μ₁.prod μ_n))
        ≤ ∑ k : Fin n, ((∫ q, G ((q k).1 - z) * ‖u q‖ ^ 2 ∂μ_n) + m * ∫ q, ‖u q‖ ^ 2 ∂μ_n) :=
          Finset.sum_le_sum fun k _ => hk_le k
      _ = (∫ q, (∑ k : Fin n, G ((q k).1 - z)) * ‖u q‖ ^ 2 ∂μ_n) +
            (n : ℝ) * (m * ∫ q, ‖u q‖ ^ 2 ∂μ_n) := by
          rw [Finset.sum_add_distrib, ← integral_finsetSum _ fun k _ => hel_each_int k,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          simp_rw [← Finset.sum_mul]
          rfl
  -- Step 4b: nuclear term evaluation
  have hnuc_eq : (∫ p, T₂' p ∂(μ₁.prod μ_n)) =
      (∫ q, (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
        M.charge a * G (z - nucleusCell M l hl j a)) * ‖u q‖ ^ 2 ∂μ_n) +
        ((n : ℝ) + 1) * (m * ∫ q, ‖u q‖ ^ 2 ∂μ_n) := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      ((hf.integrable_nuclear_slice hG'1 (nucleusCell M l hl j a)).const_mul
        (M.charge a)).mul_prod hu_norm]
    have hja : ∀ (j : Fin 3 → Fin l) (a : M.Site),
        (∫ p, (M.charge a * (G' (p.1.1 - nucleusCell M l hl j a) * ‖f p.1‖ ^ 2)) * ‖u p.2‖ ^ 2
          ∂(μ₁.prod μ_n)) =
          (M.charge a * G (z - nucleusCell M l hl j a)) * (∫ q, ‖u q‖ ^ 2 ∂μ_n) +
            M.charge a * (m * ∫ q, ‖u q‖ ^ 2 ∂μ_n) := by
      intro j a
      rw [integral_prod_mul (μ := μ₁) (ν := μ_n)
          (fun p₁ : Cell × Fin 2 => M.charge a * (G' (p₁.1 - nucleusCell M l hl j a) * ‖f p₁‖ ^ 2))
          (fun p₂ : Fin n → Cell × Fin 2 => ‖u p₂‖ ^ 2),
        integral_const_mul, hf.integral_nuclear hG'1,
        smearPotential_congr_ae S (evenGreen_ae hG), hzGood hf.1 j a (hzNuc j a)]
      ring
    have hinner_sum : ∀ j : Fin 3 → Fin l,
        (∫ p, ∑ a : M.Site,
          (M.charge a * (G' (p.1.1 - nucleusCell M l hl j a) * ‖f p.1‖ ^ 2)) * ‖u p.2‖ ^ 2
          ∂(μ₁.prod μ_n)) =
        (∑ a : M.Site, M.charge a * G (z - nucleusCell M l hl j a)) * (∫ q, ‖u q‖ ^ 2 ∂μ_n) +
          (∑ a : M.Site, M.charge a) * (m * ∫ q, ‖u q‖ ^ 2 ∂μ_n) := fun j => by
      rw [integral_finsetSum _ fun a _ =>
        ((hf.integrable_nuclear_slice hG'1 (nucleusCell M l hl j a)).const_mul
          (M.charge a)).mul_prod hu_norm]
      rw [Finset.sum_congr rfl fun a _ => hja j a,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun j _ => hinner_sum j,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have hcharge : (∑ _j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a) = (n : ℝ) + 1 := by
      rw [nuclear_charge_total M l, particles_succ M hl]
      push_cast
      rfl
    rw [hcharge, integral_const_mul]
  -- Step 4c: spectator term evaluation
  have hspec_eq : (∫ p, T₃ p ∂(μ₁.prod μ_n)) =
      ∫ q, spectatorCoulomb M l hl G q * ‖u q‖ ^ 2 ∂μ_n := by
    rw [integral_prod_mul (μ := μ₁) (ν := μ_n)
        (fun p₁ : Cell × Fin 2 => ‖f p₁‖ ^ 2)
        (fun p₂ : Fin n → Cell × Fin 2 => spectatorCoulomb M l hl G p₂ * ‖u p₂‖ ^ 2),
      hf.norm_sq_eq_one, one_mul]
  -- Step 5: recombine and cancel the background mean shift by supercell neutrality
  have hel_sum_int : Integrable (fun q => (∑ k : Fin n, G ((q k).1 - z)) * ‖u q‖ ^ 2) μ_n := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun k _ => hel_each_int k
  have hnuc_const_int : Integrable
      (fun q => (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
        M.charge a * G (z - nucleusCell M l hl j a)) * ‖u q‖ ^ 2) μ_n :=
    hu_norm.const_mul _
  have hel_sub_nuc_int : Integrable
      (fun q => (∑ k : Fin n, G ((q k).1 - z)) * ‖u q‖ ^ 2 -
        (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          M.charge a * G (z - nucleusCell M l hl j a)) * ‖u q‖ ^ 2) μ_n :=
    hel_sum_int.sub hnuc_const_int
  have hrecomb :
      (∫ q, (∑ k : Fin n, G ((q k).1 - z)) * ‖u q‖ ^ 2 ∂μ_n) -
        (∫ q, (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          M.charge a * G (z - nucleusCell M l hl j a)) * ‖u q‖ ^ 2 ∂μ_n) +
        (∫ q, spectatorCoulomb M l hl G q * ‖u q‖ ^ 2 ∂μ_n) =
      ∫ q, taggedCoulomb M l hl G z q * ‖u q‖ ^ 2 ∂μ_n := by
    rw [← integral_sub hel_sum_int hnuc_const_int,
      ← integral_add hel_sub_nuc_int hspec_int]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [taggedCoulomb_split]
    ring
  have hm_nonneg : 0 ≤ m * ∫ q, ‖u q‖ ^ 2 ∂μ_n :=
    mul_nonneg (div_nonneg (pointShortMass_nonneg newtonEnclosedMassLaw hf.1) (vol_pos' S).le)
      (integral_nonneg fun q => sq_nonneg _)
  linarith

/-! ### Unconditional empty-shell form bound (`GroundCell.ae_shell_form_lower'`) -/

/-- Internal checkpoint reduction stating the single-packet radial Coulomb average bound at a
regular nucleus-free receiver (`packet_coulomb_average_le`). -/
def PacketCoulombAverage : Prop :=
  ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
    ∀ {z : Cell}, GoodGreenReceiver M l hl G z →
    ∀ {r : ℝ} {ρ : Phys → ℝ} {f : OneMode (Λ.supercell l hl)},
      IsRadialPacket (Λ.supercell l hl) z r ρ f →
      NucleusFreeReceiver M l hl r z →
      ∀ (u : SpaceSpinL2 (Λ.supercell l hl) (spectators M l)),
        sectorMemH2 (Λ.supercell l hl) u →
        ∀ (Y : SpaceSpinL2 (Λ.supercell l hl) (spectators M l + 1)),
          (Y =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (spectators M l + 1)]
            fun q => (coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) : ℂ) *
              insertMode (Λ.supercell l hl) (spectators M l) f u q) →
          (inner ℂ (insertMode (Λ.supercell l hl) (spectators M l) f u) Y).re ≤
            ∫ q, taggedCoulomb M l hl G z q * ‖u q‖ ^ 2
              ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)

theorem packetCoulombAverage : PacketCoulombAverage := @packet_coulomb_average_le

/-- Pointwise empty-shell spectator form lower bound at a `GoodGreenReceiver` `z`, reduced to
`PacketCoulombAverage` (with `hU` and `hY` already discharged unconditionally). -/
theorem GroundCell.shell_form_lower_of_packet_average {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (havg : PacketCoulombAverage)
    {z : Cell} (hzGood : GoodGreenReceiver M l hl E.cell.green z)
    {L : (Fin (spectators M l) → Cell × Fin 2) → ℝ} {c : ℝ}
    (F : ShellFamily (Λ.supercell l hl) (spectators M l) L c)
    {r : F.ι → ℝ} {ρ : F.ι → Phys → ℝ}
    (hrad : ∀ α, IsRadialPacket (Λ.supercell l hl) z (r α) (ρ α) (F.f α))
    (hzNuc : ∀ α, NucleusFreeReceiver M l hl (r α) z)
    (w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hwF : w ∈ FermionSpace (Λ.supercell l hl) (spectators M l))
    (hw : sectorMemH2 (Λ.supercell l hl) w)
    (hL : Integrable (fun q => L q * ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l))) :
    -(2 * c) * ∫ q, L q * ‖w q‖ ^ 2
        ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l) ≤
      (inner ℂ w (sectorKinOp (Λ.supercell l hl) w hw)).re +
        (∫ q, taggedCoulomb M l hl E.cell.green z q * ‖w q‖ ^ 2
          ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) -
        E.groundEnergy * ‖w‖ ^ 2 :=
  E.shell_form_lower F (taggedCoulomb M l hl E.cell.green z) w hwF hw
    (integrable_taggedCoulomb_mul_norm_sq E.cell.green_eq z w hw) hL
    (E.shell_hY F w hw)
    (fun α Y hY => havg E.cell.green_eq hzGood (hrad α) (hzNuc α) _
      (GateKinetic.graph_mult _ (F.D α) w hw).1 Y hY)

/-- Universal `∀ᵐ z` empty-shell spectator form lower bound on a `GroundCell`, reduced to
`PacketCoulombAverage` (with `hU`, `hY`, and `∀ᵐ z, GoodGreenReceiver` already discharged). -/
theorem GroundCell.ae_shell_form_lower_of_packet_average {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (havg : PacketCoulombAverage) :
    ∀ᵐ z ∂cellMeasure (Λ.supercell l hl),
      ∀ {a₀ : ℝ}, NucleusFreeReceiver M l hl a₀ z →
      ∀ {L : (Fin (spectators M l) → Cell × Fin 2) → ℝ} {c : ℝ}
        (F : ShellFamily (Λ.supercell l hl) (spectators M l) L c)
        {r : F.ι → ℝ} {ρ : F.ι → Phys → ℝ},
        (∀ α, IsRadialPacket (Λ.supercell l hl) z (r α) (ρ α) (F.f α)) →
        (∀ α, r α ≤ a₀) →
        ∀ (w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l)),
          w ∈ FermionSpace (Λ.supercell l hl) (spectators M l) →
          ∀ (hw : sectorMemH2 (Λ.supercell l hl) w),
          Integrable (fun q => L q * ‖w q‖ ^ 2)
            (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) →
          -(2 * c) * ∫ q, L q * ‖w q‖ ^ 2
              ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l) ≤
            (inner ℂ w (sectorKinOp (Λ.supercell l hl) w hw)).re +
              (∫ q, taggedCoulomb M l hl E.cell.green z q * ‖w q‖ ^ 2
                ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) -
              E.groundEnergy * ‖w‖ ^ 2 := by
  filter_upwards [ae_goodGreenReceiver M l hl E.cell.green_eq] with z hzGood
    a₀ hzNuc L c F r ρ hrad hrle w hwF hw hL
  exact E.shell_form_lower_of_packet_average havg hzGood F hrad
    (fun α => hzNuc.mono (hrle α)) w hwF hw hL

/-- **Universal `∀ᵐ z` empty-shell spectator form bound on a ground cell**, with the full-measure
set of receivers `z` independent of the shell family, smear radii, and spectator vector `w`. -/
theorem GroundCell.ae_shell_form_lower' {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) :
    ∀ᵐ z ∂cellMeasure (Λ.supercell l hl),
      ∀ {a₀ : ℝ}, NucleusFreeReceiver M l hl a₀ z →
      ∀ {L : (Fin (spectators M l) → Cell × Fin 2) → ℝ} {c : ℝ}
        (F : ShellFamily (Λ.supercell l hl) (spectators M l) L c)
        {r : F.ι → ℝ} {ρ : F.ι → Phys → ℝ},
        (∀ α, IsRadialPacket (Λ.supercell l hl) z (r α) (ρ α) (F.f α)) →
        (∀ α, r α ≤ a₀) →
        ∀ (w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l)),
          w ∈ FermionSpace (Λ.supercell l hl) (spectators M l) →
          ∀ (hw : sectorMemH2 (Λ.supercell l hl) w),
          Integrable (fun q => L q * ‖w q‖ ^ 2)
            (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) →
          -(2 * c) * ∫ q, L q * ‖w q‖ ^ 2
              ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l) ≤
            (inner ℂ w (sectorKinOp (Λ.supercell l hl) w hw)).re +
              (∫ q, taggedCoulomb M l hl E.cell.green z q * ‖w q‖ ^ 2
                ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) -
              E.groundEnergy * ‖w‖ ^ 2 :=
  E.ae_shell_form_lower_of_packet_average packetCoulombAverage

end ThermalCrystals.Ground
