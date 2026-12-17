import ThermalCrystals.SharedCountCalibratedPlacement
import ThermalCrystals.SharedCountSignedReadouts

/-!
# Slater marginals of the calibrated trial and the left side of `Interactions`

For each crowded placement chart, an accepted old inside list `z` and an
exterior list `b`, the prepared inside factor of `GibbsIntegratedWindowTrial.multDensity`
is a fixed-spin lift (`fixedSpinTrial`) of a real normalized Slater determinant
(`boxSlater`) over `maskRows`.

1. **Spin factorization and single-mask Slater marginals** (`PhysicalBoundary`):
   integrating any spatial weight against `‖(fixedSpinTrial old f y : ℂ)‖^2` on
   `fermionConfigMeasure S k` factors out the normalized symmetric spin state and
   leaves the spatial integral against `f^2`. For continuous orbitals `u`, one-body
   and unordered-pair potentials are integrable without assuming orthonormality,
   and under `cellMeasure S`-orthonormality evaluate to the sum of orbital squares
   and half the ordered `boxPairDensity`.
2. **Join decomposition of the Ewald energy** (`PhysicalBoundary`): for any even
   periodic kernel `Ge`, `coulomb M l hl Ge (chamberJoin e (y', b))` splits at
   every configuration into inside pairs, `chamberPotential` on the inside
   positions, and the interior-independent `exteriorCoulomb` on `b`.
3. **Mask mixtures and `GibbsIntegratedWindowTrial.Interactions`** (`BlobBudget`
   and `PhysicalBoundary.CalibratedWindow`): summing over all `WindowOutcome (n + 2)`
   with the trial probabilities collapses on `E` to the active Fourier allocation's
   `moment`, identifying the outcome-weighted inside-pair plus `chamberPotential`
   integral with the left side of `GibbsIntegratedWindowTrial.Interactions` for
   every `μcell`-integrable kernel `G'`, and transferring the `Interactions`
   upper bound across any `G' =ᵐ[μcell] G` (in particular `evenGreen`).
-/

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal ComplexConjugate

namespace ThermalCrystals.PhysicalBoundary

private theorem norm_sq_fixedSpinTrial {k : ℕ} (old : Fin k → Fin 2)
    (f : (Fin k → Cell) → ℝ) (y : SectorConfig k) :
    ‖(fixedSpinTrial old f y : ℂ)‖ ^ 2 = (fixedSpinTrial old f y) ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Spatial integrability of a fixed-spin trial.** Pulling a spatial weight `W`
back from `Measure.pi (fun _ => cellMeasure S)` to `fermionConfigMeasure S k`
against `‖(fixedSpinTrial old f y : ℂ)‖^2` preserves integrability. -/
theorem fixedSpinTrial_spatial_integrable {k : ℕ} (S : Lattice) (old : Fin k → Fin 2)
    (f W : (Fin k → Cell) → ℝ)
    (hWf : Integrable (fun x => W x * (f x) ^ 2) (Measure.pi (fun _ : Fin k => cellMeasure S))) :
    Integrable (fun y : SectorConfig k => W (fun i => (y i).1) * ‖(fixedSpinTrial old f y : ℂ)‖ ^ 2)
      (fermionConfigMeasure S k) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Cell (Fin 2) (Fin k)
  let μ := Measure.pi (fun _ : Fin k => cellMeasure S)
  let ν := Measure.pi (fun _ : Fin k => (Measure.count : Measure (Fin 2)))
  have mp : MeasurePreserving e (fermionConfigMeasure S k) (μ.prod ν) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  have hm_spin : Measurable (fun v : (Fin k → Cell) × (Fin k → Fin 2) => (symmetricSpin old v.2) ^ 2) :=
    ((measurable_of_countable (symmetricSpin old)).comp measurable_snd).pow_const 2
  have hle_spin (v : (Fin k → Cell) × (Fin k → Fin 2)) : ‖(symmetricSpin old v.2) ^ 2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← symmetricSpin_normalized old]
    exact Finset.single_le_sum (fun s _ => sq_nonneg (symmetricSpin old s)) (Finset.mem_univ v.2)
  have hprod : Integrable
      (fun v : (Fin k → Cell) × (Fin k → Fin 2) => (W v.1 * (f v.1) ^ 2) * (symmetricSpin old v.2) ^ 2)
      (μ.prod ν) :=
    (hWf.comp_fst ν).mul_bdd hm_spin.aestronglyMeasurable (ae_of_all _ hle_spin)
  have hcomp : Integrable
      ((fun v : (Fin k → Cell) × (Fin k → Fin 2) => (W v.1 * (f v.1) ^ 2) * (symmetricSpin old v.2) ^ 2) ∘ e)
      (fermionConfigMeasure S k) :=
    (mp.integrable_comp_emb e.measurableEmbedding).mpr hprod
  refine hcomp.congr (ae_of_all _ fun y => ?_)
  dsimp only [Function.comp_apply]
  have h1 : (e y).1 = fun i => (y i).1 := rfl
  have h2 : (e y).2 = fun i => (y i).2 := rfl
  rw [h1, h2, norm_sq_fixedSpinTrial, fixedSpinTrial]
  ring

/-- **Spatial integral of a fixed-spin trial.** Summing the spins of `fixedSpinTrial`
leaves the spatial integral against `f^2` under physical volume on every particle. -/
theorem fixedSpinTrial_spatial_integral {k : ℕ} (S : Lattice) (old : Fin k → Fin 2)
    (f W : (Fin k → Cell) → ℝ) :
    (∫ y : SectorConfig k, W (fun i => (y i).1) * ‖(fixedSpinTrial old f y : ℂ)‖ ^ 2
      ∂fermionConfigMeasure S k) =
      ∫ x : Fin k → Cell, W x * (f x) ^ 2 ∂Measure.pi (fun _ : Fin k => cellMeasure S) := by
  simp_rw [norm_sq_fixedSpinTrial]
  let e := MeasurableEquiv.arrowProdEquivProdArrow Cell (Fin 2) (Fin k)
  let μ := Measure.pi (fun _ : Fin k => cellMeasure S)
  have count : Measure.pi (fun _ : Fin k => (Measure.count : Measure (Fin 2))) = Measure.count :=
    Measure.ext_of_singleton fun _ => by simp
  have mp : MeasurePreserving e (fermionConfigMeasure S k) (μ.prod Measure.count) := by
    rw [← count]
    exact measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  rw [← mp.symm.integral_comp' (fun y => W (fun i => (y i).1) * (fixedSpinTrial old f y) ^ 2)]
  have hfun : (fun v : (Fin k → Cell) × (Fin k → Fin 2) =>
      W (fun i => (e.symm v i).1) * (fixedSpinTrial old f (e.symm v)) ^ 2) =
      fun v => (W v.1 * (f v.1) ^ 2) * (symmetricSpin old v.2) ^ 2 := by
    funext v
    change W v.1 * (symmetricSpin old v.2 * f v.1) ^ 2 = _
    ring
  rw [hfun, integral_prod_mul (fun x => W x * (f x) ^ 2) (fun s => (symmetricSpin old s) ^ 2),
    integral_count, symmetricSpin_normalized, mul_one]

private theorem continuous_boxSlater_sq {k : ℕ} (u : Fin k → C(Cell, ℝ)) :
    Continuous (fun x : Fin k → Cell => (boxSlater (fun r => (u r : Cell → ℝ)) x) ^ 2) := by
  have hc : Continuous (fun x : Fin k → Cell => boxSlater (fun r => (u r : Cell → ℝ)) x) := by
    unfold boxSlater
    simp only [Matrix.det_apply', Matrix.of_apply]
    fun_prop
  exact hc.pow 2

private theorem integrable_mul_boxSlater_sq {k : ℕ} (S : Lattice) (u : Fin k → C(Cell, ℝ))
    {W : (Fin k → Cell) → ℝ}
    (hW : Integrable W (Measure.pi (fun _ : Fin k => cellMeasure S))) :
    Integrable (fun x : Fin k → Cell => W x * (boxSlater (fun r => (u r : Cell → ℝ)) x) ^ 2)
      (Measure.pi (fun _ : Fin k => cellMeasure S)) := by
  let φ : C(Fin k → Cell, ℝ) := ⟨_, continuous_boxSlater_sq u⟩
  exact hW.mul_bdd φ.continuous.aestronglyMeasurable (ae_of_all _ fun x => φ.norm_coe_le_norm x)

/-- **Integrability of a fixed-spin Slater determinant.** Holds for any continuous
rows without assuming orthonormality. -/
theorem fixedSpinSlater_sq_integrable {k : ℕ} (S : Lattice) (old : Fin k → Fin 2)
    (u : Fin k → C(Cell, ℝ)) :
    Integrable (fun y : SectorConfig k =>
        ‖(fixedSpinTrial old (boxSlater (fun r => (u r : Cell → ℝ))) y : ℂ)‖ ^ 2)
      (fermionConfigMeasure S k) := by
  have h1 : Integrable (fun x : Fin k → Cell =>
      (1 : ℝ) * (boxSlater (fun r => (u r : Cell → ℝ)) x) ^ 2)
      (Measure.pi (fun _ : Fin k => cellMeasure S)) :=
    integrable_mul_boxSlater_sq S u (integrable_const (1 : ℝ))
  simpa only [one_mul] using fixedSpinTrial_spatial_integrable S old
    (boxSlater (fun r => (u r : Cell → ℝ))) (fun _ => 1) h1

private theorem integrable_coord_slater {k : ℕ} (S : Lattice) (u : Fin k → C(Cell, ℝ))
    {g : Cell → ℝ} (hg : Integrable g (cellMeasure S)) (i : Fin k) :
    Integrable (fun x : Fin k → Cell => g (x i) * (boxSlater (fun r => (u r : Cell → ℝ)) x) ^ 2)
      (Measure.pi (fun _ : Fin k => cellMeasure S)) := by
  cases k with
  | zero => exact i.elim0
  | succ m =>
    let μ := cellMeasure S
    have hpull : Integrable (fun x : Fin (m + 1) → Cell => g (x i))
        (Measure.pi (fun _ : Fin (m + 1) => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) i).integrable_comp_of_integrable
        (hg.comp_fst (Measure.pi (fun _ : Fin m => μ)))
    exact integrable_mul_boxSlater_sq S u hpull

/-- **One-body integrability against a fixed-spin Slater determinant**, without
orthonormality of the rows. -/
theorem fixedSpinSlater_one_integrable {k : ℕ} (S : Lattice) (old : Fin k → Fin 2)
    (u : Fin k → C(Cell, ℝ)) {g : Cell → ℝ} (hg : Integrable g (cellMeasure S)) :
    Integrable (fun y : SectorConfig k =>
        (∑ i : Fin k, g (y i).1) *
          ‖(fixedSpinTrial old (boxSlater (fun r => (u r : Cell → ℝ))) y : ℂ)‖ ^ 2)
      (fermionConfigMeasure S k) := by
  apply fixedSpinTrial_spatial_integrable S old (boxSlater (fun r => (u r : Cell → ℝ)))
    (fun x => ∑ i : Fin k, g (x i))
  simp_rw [Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => integrable_coord_slater S u hg i

/-- **One-body marginal of an orthonormal fixed-spin Slater determinant.** -/
theorem fixedSpinSlater_one {k : ℕ} (S : Lattice) (old : Fin k → Fin 2)
    (u : Fin k → C(Cell, ℝ))
    (horth : ∀ r r' : Fin k, (∫ θ, u r θ * u r' θ ∂cellMeasure S) = if r = r' then 1 else 0)
    {g : Cell → ℝ} (hg : Integrable g (cellMeasure S)) :
    (∫ y : SectorConfig k,
        (∑ i : Fin k, g (y i).1) *
          ‖(fixedSpinTrial old (boxSlater (fun r => (u r : Cell → ℝ))) y : ℂ)‖ ^ 2
      ∂fermionConfigMeasure S k) =
      ∫ θ, g θ * (∑ r : Fin k, (u r θ) ^ 2) ∂cellMeasure S := by
  rw [fixedSpinTrial_spatial_integral S old (boxSlater (fun r => (u r : Cell → ℝ)))
    (fun x => ∑ i : Fin k, g (x i))]
  have hu : ∀ r : Fin k, MemLp (u r : Cell → ℝ) 2 (cellMeasure S) :=
    fun r => (u r).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact signed_slater_one_all (cellMeasure S) (fun r => (u r : Cell → ℝ)) hu horth g
    (integrable_coord_slater S u hg)

private theorem integrable_pair_coord_slater {n : ℕ} (S : Lattice)
    (u : Fin (n + 2) → C(Cell, ℝ)) {K : Cell × Cell → ℝ}
    (hK : Integrable K ((cellMeasure S).prod (cellMeasure S)))
    (i j : Fin (n + 2)) (hij : i ≠ j) :
    Integrable (fun x : Fin (n + 2) → Cell =>
        K (x i, x j) * (boxSlater (fun r => (u r : Cell → ℝ)) x) ^ 2)
      (Measure.pi (fun _ : Fin (n + 2) => cellMeasure S)) := by
  classical
  let μ := cellMeasure S
  let ν := Measure.pi (fun _ : Fin n => μ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Cell) 0
  let d := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Cell) 0
  let r : (Fin (n + 2) → Cell) ≃ᵐ (Cell × Cell) × (Fin n → Cell) :=
    (d.trans ((MeasurableEquiv.refl Cell).prodCongr e)).trans MeasurableEquiv.prodAssoc.symm
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  have hd := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) 0
  have hr : MeasurePreserving r (Measure.pi (fun _ : Fin (n + 2) => μ)) ((μ.prod μ).prod ν) :=
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ ν)).comp
      (((MeasurePreserving.id μ).prod he).comp hd)
  have h01_pull : Integrable (fun x : Fin (n + 2) → Cell => K (x 0, x 1))
      (Measure.pi (fun _ : Fin (n + 2) => μ)) := by
    have hcomp := hr.integrable_comp_of_integrable (hK.comp_fst ν)
    exact hcomp.congr (ae_of_all _ fun _ => rfl)
  have one : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_ne_one.symm
  let α := Equiv.swap i 0
  have ha : α j ≠ 0 := fun h => hij.symm (α.injective (h.trans (Equiv.swap_apply_left i 0).symm))
  let σ := (Equiv.swap (α j) 1) * α
  have si : σ i = 0 := by
    change Equiv.swap (α j) 1 (Equiv.swap i 0 i) = 0
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha.symm one.symm]
  have sj : σ j = 1 := Equiv.swap_apply_left _ _
  have perm : MeasurePreserving (fun x : Fin (n + 2) → Cell => x ∘ σ.symm)
      (Measure.pi (fun _ : Fin (n + 2) => μ)) (Measure.pi (fun _ : Fin (n + 2) => μ)) :=
    measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) σ (MeasurableEquiv.refl _)
      (fun _ => MeasurePreserving.id _)
  have hij_pull : Integrable (fun x : Fin (n + 2) → Cell => K (x i, x j))
      (Measure.pi (fun _ : Fin (n + 2) => μ)) := by
    have hcomp := perm.integrable_comp_of_integrable h01_pull
    refine hcomp.congr (ae_of_all _ fun x => ?_)
    change K (x (σ.symm 0), x (σ.symm 1)) = K (x i, x j)
    have si' : σ.symm 0 = i := by rw [← si, σ.symm_apply_apply]
    have sj' : σ.symm 1 = j := by rw [← sj, σ.symm_apply_apply]
    rw [si', sj']
  exact integrable_mul_boxSlater_sq S u hij_pull

/-- **Pair integrability against a fixed-spin Slater determinant**, without
orthonormality of the rows. -/
theorem fixedSpinSlater_pair_integrable {n : ℕ} (S : Lattice) (old : Fin (n + 2) → Fin 2)
    (u : Fin (n + 2) → C(Cell, ℝ)) {K : Cell × Cell → ℝ}
    (hK : Integrable K ((cellMeasure S).prod (cellMeasure S))) :
    Integrable (fun y : SectorConfig (n + 2) =>
        (∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, K ((y i).1, (y k).1)) *
          ‖(fixedSpinTrial old (boxSlater (fun r => (u r : Cell → ℝ))) y : ℂ)‖ ^ 2)
      (fermionConfigMeasure S (n + 2)) := by
  apply fixedSpinTrial_spatial_integrable S old (boxSlater (fun r => (u r : Cell → ℝ)))
    (fun x => ∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, K (x i, x k))
  simp_rw [Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ => ?_
  exact integrable_finsetSum _ fun k hk =>
    integrable_pair_coord_slater S u hK i k (Finset.mem_Iio.mp hk).ne'

/-- **Unordered pair marginal of an orthonormal fixed-spin Slater determinant.** -/
theorem fixedSpinSlater_pairs {n : ℕ} (S : Lattice) (old : Fin (n + 2) → Fin 2)
    (u : Fin (n + 2) → C(Cell, ℝ))
    (horth : ∀ r r' : Fin (n + 2), (∫ θ, u r θ * u r' θ ∂cellMeasure S) = if r = r' then 1 else 0)
    {K : Cell × Cell → ℝ} (hK : Integrable K ((cellMeasure S).prod (cellMeasure S))) :
    (∫ y : SectorConfig (n + 2),
        (∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, K ((y i).1, (y k).1)) *
          ‖(fixedSpinTrial old (boxSlater (fun r => (u r : Cell → ℝ))) y : ℂ)‖ ^ 2
      ∂fermionConfigMeasure S (n + 2)) =
      (∫ Z : Cell × Cell, K Z * boxPairDensity (fun r θ => u r θ) Z.1 Z.2
        ∂(cellMeasure S).prod (cellMeasure S)) / 2 := by
  let μ := cellMeasure S
  rw [fixedSpinTrial_spatial_integral S old (boxSlater (fun r => (u r : Cell → ℝ)))
    (fun x => ∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, K (x i, x k))]
  have hu : ∀ r : Fin (n + 2), MemLp (u r : Cell → ℝ) 2 μ :=
    fun r => (u r).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hpairs := signed_slater_pairs μ (fun r => (u r : Cell → ℝ)) hu horth
    (fun z y => K (z, y)) (fun i j hij => integrable_pair_coord_slater S u hK i j hij)
  let φ : C(Cell × Cell, ℝ) := ⟨fun Z => boxPairDensity (fun r θ => u r θ) Z.1 Z.2, by
    unfold boxPairDensity
    fun_prop⟩
  have hKφ : Integrable (fun Z : Cell × Cell => K Z * boxPairDensity (fun r θ => u r θ) Z.1 Z.2)
      (μ.prod μ) :=
    hK.mul_bdd φ.continuous.aestronglyMeasurable (ae_of_all _ fun Z => φ.norm_coe_le_norm Z)
  rw [integral_prod _ hKφ]
  change (∫ x, (∑ i, ∑ k ∈ Finset.Iio i, K (x i, x k)) *
      boxSlater (fun r => (u r : Cell → ℝ)) x ^ 2 ∂Measure.pi (fun _ => μ)) =
    (∫ z, ∫ y, K (z, y) * ((∑ r, (u r z) ^ 2) * (∑ r, (u r y) ^ 2) - (∑ r, u r z * u r y) ^ 2)
      ∂μ ∂μ) / 2
  linarith [hpairs]

/-! ### Pointwise join decomposition of the Ewald energy for an even Green kernel -/

private theorem pair_sum_symm' {N : ℕ} (F : Fin N → Fin N → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j ∈ Finset.Iio i, F i j = ((∑ i, ∑ j, F i j) - ∑ i, F i i) / 2 := by
  classical
  have split (i : Fin N) :
      ∑ j, F i j = ∑ j ∈ Finset.Iio i, F i j + F i i + ∑ j ∈ Finset.Ioi i, F i j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i)]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun j => ¬ j < i) (fun j => j = i)]
    have e1 : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
    have e2 : (Finset.univ.filter fun j => ¬ j < i).filter (fun j => j = i) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => h ▸ ⟨lt_irrefl _, rfl⟩⟩
    have e3 : (Finset.univ.filter fun j => ¬ j < i).filter (fun j => ¬ j = i) = Finset.Ioi i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2),
        fun h => ⟨not_lt.mpr h.le, (ne_of_lt h).symm⟩⟩
    rw [e1, e2, e3, Finset.sum_singleton]
    ring
  have swap : ∑ i, ∑ j ∈ Finset.Ioi i, F i j = ∑ i, ∑ j ∈ Finset.Iio i, F i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩)
      (fun p hp => by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi, Finset.mem_Iio] at hp ⊢
        exact hp)
      (fun p hp => by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi, Finset.mem_Iio] at hp ⊢
        exact hp)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => hF _ _)
  simp_rw [split, Finset.sum_add_distrib, swap]
  ring

private theorem chamberJoin_apply {N n m : ℕ} (e : Fin n ⊕ Fin m ≃ Fin N)
    (y' : SectorConfig n) (b : SectorConfig m) (a : Fin n ⊕ Fin m) :
    chamberJoin e (y', b) (e a) = Sum.elim y' b a := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e _ (e a) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases a <;> rfl

/-- The interior-independent part of the Ewald energy on an exterior configuration `b`:
unordered exterior electron pairs minus clamped nuclear attractions of the exterior electrons. -/
def exteriorCoulomb {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ)
    {m : ℕ} (b : SectorConfig m) : ℝ :=
  letI := M.fintypeSite
  let S := Λ.supercell l hl
  (∑ k : Fin m, ∑ k' ∈ Finset.Iio k, G ((b k).1 - (b k').1)) -
    (∑ k : Fin m, ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * G ((b k).1 - toCell (toCoord S (M.nuclearPosition l j a))))

/-- **Pointwise join decomposition of `coulomb` for an even Green kernel.**
For every chart `e : Fin n ⊕ Fin m ≃ Fin (M.q * l^3)` and every even kernel `Ge`,
the Ewald energy at `chamberJoin e (y', b)` splits into unordered inside pairs,
`chamberPotential` evaluated at the inside positions, and `exteriorCoulomb` on `b`. -/
theorem coulomb_chamberJoin_eq {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {Ge : Cell → ℝ} (heven : ∀ θ, Ge (-θ) = Ge θ) {n m : ℕ}
    (e : Fin n ⊕ Fin m ≃ Fin (M.q * l ^ 3)) (y' : SectorConfig n) (b : SectorConfig m) :
    coulomb M l hl Ge (chamberJoin e (y', b)) =
      (∑ i : Fin n, ∑ k ∈ Finset.Iio i, Ge ((y' i).1 - (y' k).1)) +
      (∑ i : Fin n, BlobBudget.chamberPotential M hl Ge b (y' i).1) +
      exteriorCoulomb M l hl Ge b := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  let x := chamberJoin e (y', b)
  let nuc (q : Cell × Fin 2) : ℝ :=
    ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * Ge (q.1 - toCell (toCoord S (M.nuclearPosition l j a)))
  have hsym_x (p q : Fin (M.q * l ^ 3)) : Ge ((x p).1 - (x q).1) = Ge ((x q).1 - (x p).1) := by
    rw [← heven, neg_sub]
  have hsym_y (i k : Fin n) : Ge ((y' i).1 - (y' k).1) = Ge ((y' k).1 - (y' i).1) := by
    rw [← heven, neg_sub]
  have hsym_b (k k' : Fin m) : Ge ((b k).1 - (b k').1) = Ge ((b k').1 - (b k).1) := by
    rw [← heven, neg_sub]
  have hcross (i : Fin n) (k : Fin m) : Ge ((y' i).1 - (b k).1) = Ge ((b k).1 - (y' i).1) := by
    rw [← heven, neg_sub]
  have hpairs_x : (∑ p : Fin (M.q * l ^ 3), ∑ q ∈ Finset.Iio p, Ge ((x p).1 - (x q).1)) =
      ((∑ p, ∑ q, Ge ((x p).1 - (x q).1)) - ∑ p, Ge ((x p).1 - (x p).1)) / 2 :=
    pair_sum_symm' _ hsym_x
  have hpairs_y : (∑ i : Fin n, ∑ k ∈ Finset.Iio i, Ge ((y' i).1 - (y' k).1)) =
      ((∑ i, ∑ k, Ge ((y' i).1 - (y' k).1)) - ∑ i, Ge ((y' i).1 - (y' i).1)) / 2 :=
    pair_sum_symm' _ hsym_y
  have hpairs_b : (∑ k : Fin m, ∑ k' ∈ Finset.Iio k, Ge ((b k).1 - (b k').1)) =
      ((∑ k, ∑ k', Ge ((b k).1 - (b k').1)) - ∑ k, Ge ((b k).1 - (b k).1)) / 2 :=
    pair_sum_symm' _ hsym_b
  have hdouble : (∑ p : Fin (M.q * l ^ 3), ∑ q : Fin (M.q * l ^ 3), Ge ((x p).1 - (x q).1)) =
      (∑ i : Fin n, ∑ k : Fin n, Ge ((y' i).1 - (y' k).1)) +
      2 * (∑ i : Fin n, ∑ k : Fin m, Ge ((b k).1 - (y' i).1)) +
      (∑ k : Fin m, ∑ k' : Fin m, Ge ((b k).1 - (b k').1)) := by
    rw [← Equiv.sum_comp e (fun p => ∑ q, Ge ((x p).1 - (x q).1))]
    simp_rw [← Equiv.sum_comp e (fun q => Ge (_ - (x q).1))]
    simp only [x, chamberJoin_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simp_rw [hcross]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (f := fun (k : Fin m) (i : Fin n) => Ge ((b k).1 - (y' i).1))]
    ring
  have hdiag : (∑ p : Fin (M.q * l ^ 3), Ge ((x p).1 - (x p).1)) =
      (∑ i : Fin n, Ge ((y' i).1 - (y' i).1)) + (∑ k : Fin m, Ge ((b k).1 - (b k).1)) := by
    rw [← Equiv.sum_comp e (fun p => Ge ((x p).1 - (x p).1))]
    simp only [x, chamberJoin_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hnuc : (∑ p : Fin (M.q * l ^ 3), nuc (x p)) =
      (∑ i : Fin n, nuc (y' i)) + (∑ k : Fin m, nuc (b k)) := by
    rw [← Equiv.sum_comp e (fun p => nuc (x p))]
    simp only [x, chamberJoin_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hpot : (∑ i : Fin n, BlobBudget.chamberPotential M hl Ge b (y' i).1) =
      (∑ i : Fin n, ∑ k : Fin m, Ge ((b k).1 - (y' i).1)) - ∑ i : Fin n, nuc (y' i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [BlobBudget.chamberPotential, nuc, S]
  change (∑ p : Fin (M.q * l ^ 3), ∑ q ∈ Finset.Iio p, Ge ((x p).1 - (x q).1)) -
      (∑ p : Fin (M.q * l ^ 3), nuc (x p)) =
    (∑ i : Fin n, ∑ k ∈ Finset.Iio i, Ge ((y' i).1 - (y' k).1)) +
    (∑ i : Fin n, BlobBudget.chamberPotential M hl Ge b (y' i).1) +
    ((∑ k : Fin m, ∑ k' ∈ Finset.Iio k, Ge ((b k).1 - (b k').1)) - ∑ k : Fin m, nuc (b k))
  rw [hpairs_x, hpairs_y, hpairs_b, hdouble, hdiag, hnuc, hpot]
  ring

end ThermalCrystals.PhysicalBoundary

namespace ThermalCrystals.BlobBudget
open PhysicalBoundary CanonicalOccupations

/-! ### `maskRows` marginals as `occupiedDensity` and `occupiedPair` -/

/-- **One-particle marginal of `maskRows`.** For a mask `I` of cardinality `n + 2`
whose selected rows are orthonormal under `cellMeasure S`, the sum of squares of
`maskRows I f` equals `occupiedDensity` (with index `n + 1`). -/
theorem maskRows_occupiedDensity {n : ℕ} {t : Fin (n + 2) → ℕ} (S : Lattice)
    (I : Finset (WindowRowIndex t)) (f : WindowRowIndex t → C(Cell, ℝ))
    (hcard : I.card = n + 2)
    (horth : ∀ r r' : Fin (n + 2),
      (∫ θ, maskRows I f r θ * maskRows I f r' θ ∂cellMeasure S) = if r = r' then 1 else 0)
    (θ : Cell) :
    (∑ r : Fin (n + 2), (maskRows I f r θ) ^ 2) =
      occupiedDensity (cellMeasure S) (fun i => (f i : Cell → ℝ)) (n + 1) I θ := by
  let μ := cellMeasure S
  let enum := (Fintype.equivFinOfCardEq
    (show Fintype.card (↥I) = n + 2 from (Fintype.card_coe I).trans hcard)).symm
  have hrow : (fun r : Fin (n + 2) => (maskRows I f r : Cell → ℝ)) =
      fun r => (f (enum r).val : Cell → ℝ) := by
    funext r θ'
    simp only [maskRows, hcard, ↓reduceDIte]
    rfl
  have hu : ∀ r : Fin (n + 2), MemLp (maskRows I f r : Cell → ℝ) 2 μ :=
    fun r => (maskRows I f r).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hid := boxSlater_density_identity μ (n := n + 1)
    (fun r => (maskRows I f r : Cell → ℝ)) hu horth θ
  have hocc : occupiedDensity μ (fun i => (f i : Cell → ℝ)) (n + 1) I θ =
      (((n + 1 : ℕ) : ℝ) + 1) * ∫ z : Fin (n + 1) → Cell,
        boxSlater (fun r => (f (enum r).val : Cell → ℝ)) (Fin.cons θ z) ^ 2
          ∂Measure.pi (fun _ => μ) := by
    simp only [occupiedDensity, hcard, ↓reduceDIte]
    rfl
  rw [hocc, ← hid, hrow]

/-- **Two-particle marginal of `maskRows`.** For a mask `I` of cardinality `n + 2`
whose selected rows are orthonormal under `cellMeasure S`, `boxPairDensity` of
`maskRows I f` equals `occupiedPair` (with index `n`). -/
theorem maskRows_occupiedPair {n : ℕ} {t : Fin (n + 2) → ℕ} (S : Lattice)
    (I : Finset (WindowRowIndex t)) (f : WindowRowIndex t → C(Cell, ℝ))
    (hcard : I.card = n + 2)
    (horth : ∀ r r' : Fin (n + 2),
      (∫ θ, maskRows I f r θ * maskRows I f r' θ ∂cellMeasure S) = if r = r' then 1 else 0)
    (θ₁ θ₂ : Cell) :
    boxPairDensity (fun r θ => maskRows I f r θ) θ₁ θ₂ =
      occupiedPair (cellMeasure S) (fun i => (f i : Cell → ℝ)) n I θ₁ θ₂ := by
  let μ := cellMeasure S
  let enum := (Fintype.equivFinOfCardEq
    (show Fintype.card (↥I) = n + 2 from (Fintype.card_coe I).trans hcard)).symm
  have hrow : (fun r : Fin (n + 2) => (maskRows I f r : Cell → ℝ)) =
      fun r => (f (enum r).val : Cell → ℝ) := by
    funext r θ'
    simp only [maskRows, hcard, ↓reduceDIte]
    rfl
  have hu : ∀ r : Fin (n + 2), MemLp (maskRows I f r : Cell → ℝ) 2 μ :=
    fun r => (maskRows I f r).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hid := boxSlater_pair_density_identity μ (n := n)
    (fun r => (maskRows I f r : Cell → ℝ)) hu horth θ₁ θ₂
  have hocc : occupiedPair μ (fun i => (f i : Cell → ℝ)) n I θ₁ θ₂ =
      ((n + 2 : ℝ) * (n + 1)) * ∫ z : Fin n → Cell,
        boxSlater (fun r => (f (enum r).val : Cell → ℝ)) (Fin.cons θ₁ (Fin.cons θ₂ z)) ^ 2
          ∂Measure.pi (fun _ => μ) := by
    simp only [occupiedPair, hcard, ↓reduceDIte]
    rfl
  unfold boxPairDensity
  rw [hocc, ← hid, hrow]

/-! ### `GibbsIntegratedWindowTrial` inside wave, outcome sums, and Slater marginals -/

private theorem slater_positive_allocation {n : ℕ} (t : Fin n → ℕ) (p : WindowOutcome n → ℝ)
    (nn : ∀ j, 0 ≤ p j) (sum : HasSum p 1) (active : ∑ I, p ⟨t, I⟩ = 1)
    (j : WindowOutcome n) (hp : 0 < p j) : j.1 = t := by
  classical
  let incl : Finset (WindowRowIndex t) ↪ WindowOutcome n :=
    ⟨fun I => ⟨t, I⟩, fun I J eq => by cases eq; rfl⟩
  let s := univ.map incl
  have total : ∑ k ∈ s, p k = 1 := by rw [Finset.sum_map]; exact active
  by_contra ne
  have out : j ∉ s := by
    intro h
    obtain ⟨I, _, eq⟩ := mem_map.mp h
    exact ne (congrArg Sigma.fst eq).symm
  have ub := sum.summable.sum_le_tsum (insert j s) (fun i _ => nn i)
  rw [sum_insert out, total, sum.tsum_eq] at ub
  linarith

private theorem integrable_sub_prod_cellMeasure (S : Lattice) {G' : Cell → ℝ}
    (hG' : Integrable G' μcell) :
    Integrable (fun Z : Cell × Cell => G' (Z.1 - Z.2)) ((cellMeasure S).prod (cellMeasure S)) := by
  let μ := cellMeasure S
  let _ : μ.IsAddRightInvariant := by dsimp [μ, cellMeasure, μcell]; infer_instance
  have move := measurePreserving_sub_prod μ μ
  have hGμ : Integrable G' μ := hG'.smul_measure ENNReal.ofReal_ne_top
  exact move.integrable_comp_of_integrable (hGμ.comp_fst μ)

private theorem integrable_chamberPotential {Λ : Lattice} (M : NeutralMotif Λ)
    {l : ℕ} (hl : 1 ≤ l) {G' : Cell → ℝ} (hG' : Integrable G' μcell)
    {m : ℕ} (b : SectorConfig m) :
    Integrable (chamberPotential M hl G' b) (cellMeasure (Λ.supercell l hl)) := by
  classical
  let _ := M.fintypeSite
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let _ : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  let S := Λ.supercell l hl
  let μ := cellMeasure S
  have he (k : Fin m) : Integrable (fun θ => G' ((b k).1 - θ)) μ :=
    (hG'.comp_sub_left ((b k).1)).smul_measure ENNReal.ofReal_ne_top
  have hn (j : Fin 3 → Fin l) (a : M.Site) :
      Integrable (fun θ => M.charge a * G' (θ - toCell (toCoord S (M.nuclearPosition l j a)))) μ :=
    ((hG'.comp_sub_right _).smul_measure ENNReal.ofReal_ne_top).const_mul (M.charge a)
  have hpot : chamberPotential M hl G' b =
      fun θ => (∑ k : Fin m, G' ((b k).1 - θ)) -
        ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          M.charge a * G' (θ - toCell (toCoord S (M.nuclearPosition l j a))) := by
    funext θ
    simp only [chamberPotential, S]
  rw [hpot]
  exact (integrable_finsetSum _ fun k _ => he k).sub
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hn j a)

private theorem sub_ae_prod_cellMeasure (S : Lattice) {G' G : Cell → ℝ}
    (hGG' : G' =ᵐ[μcell] G) :
    ∀ᵐ Z : Cell × Cell ∂(cellMeasure S).prod (cellMeasure S), G' (Z.1 - Z.2) = G (Z.1 - Z.2) := by
  let μ := cellMeasure S
  let _ : μ.IsAddRightInvariant := by dsimp [μ, cellMeasure, μcell]; infer_instance
  have move := measurePreserving_sub_prod μ μ
  have fstQ : QuasiMeasurePreserving (Prod.fst : Cell × Cell → Cell) (μ.prod μ) μ :=
    Measure.quasiMeasurePreserving_fst
  have subQ : QuasiMeasurePreserving (fun Z : Cell × Cell => Z.1 - Z.2) (μ.prod μ) μ :=
    fstQ.comp move.quasiMeasurePreserving
  exact subQ.ae (Measure.smul_absolutelyContinuous hGG')

private theorem sub_left_ae_cellMeasure (S : Lattice) {G' G : Cell → ℝ}
    (hGG' : G' =ᵐ[μcell] G) (c : Cell) :
    ∀ᵐ θ ∂cellMeasure S, G' (c - θ) = G (c - θ) := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let _ : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  have mp : MeasurePreserving (fun θ : Cell => c - θ) μcell μcell := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left μcell c).comp (Measure.measurePreserving_neg μcell)
  exact Measure.smul_absolutelyContinuous (mp.quasiMeasurePreserving.ae hGG')

private theorem sub_right_ae_cellMeasure (S : Lattice) {G' G : Cell → ℝ}
    (hGG' : G' =ᵐ[μcell] G) (c : Cell) :
    ∀ᵐ θ ∂cellMeasure S, G' (θ - c) = G (θ - c) := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  have mp : MeasurePreserving (fun θ : Cell => θ - c) μcell μcell := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μcell (-c)
  exact Measure.smul_absolutelyContinuous (mp.quasiMeasurePreserving.ae hGG')

private theorem chamberPotential_ae_eq {Λ : Lattice} (M : NeutralMotif Λ)
    {l : ℕ} (hl : 1 ≤ l) {G' G : Cell → ℝ} (hGG' : G' =ᵐ[μcell] G)
    {m : ℕ} (b : SectorConfig m) :
    chamberPotential M hl G' b =ᵐ[cellMeasure (Λ.supercell l hl)] chamberPotential M hl G b := by
  classical
  let _ := M.fintypeSite
  have _ : Finite M.Site := Fintype.finite M.fintypeSite
  have _ : Countable M.Site := Finite.to_countable
  let S := Λ.supercell l hl
  let μ := cellMeasure S
  have he : ∀ᵐ θ ∂μ, ∀ k : Fin m, G' ((b k).1 - θ) = G ((b k).1 - θ) :=
    ae_all_iff.mpr fun k => sub_left_ae_cellMeasure S hGG' (b k).1
  have hn : ∀ᵐ θ ∂μ, ∀ (j : Fin 3 → Fin l) (a : M.Site),
      G' (θ - toCell (toCoord S (M.nuclearPosition l j a))) =
        G (θ - toCell (toCoord S (M.nuclearPosition l j a))) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun a =>
      sub_right_ae_cellMeasure S hGG' (toCell (toCoord S (M.nuclearPosition l j a)))
  filter_upwards [he, hn] with θ h1 h2
  simp only [chamberPotential, S, h1, h2]

section Chart
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
  {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
  {e : Fin (n + 2) ⊕ Fin m ≃ Fin (M.q * l ^ 3)} {O : Set Phys} {E : Set (SectorConfig (n + 2))}
  {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n + 2) → ℝ} {y : E → Fin (n + 2) → Phys}

/-- The fixed-spin inside Slater wavefunction of outcome `j` at old inside list `z`,
matching the inside factor in `GibbsIntegratedWindowTrial.multDensity`. -/
def GibbsIntegratedWindowTrial.trialWave (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (j : WindowOutcome (n + 2)) (z : SectorConfig (n + 2)) (y' : SectorConfig (n + 2)) : ℝ :=
  let F := Classical.choose (Classical.choose_spec h)
  fixedSpinTrial (fun i => (z i).2) (boxSlater (fun i => maskRows j.2 (fun i => F j.1 i z) i)) y'

/-- Off the accepted set `E`, every outcome probability vanishes. -/
theorem GibbsIntegratedWindowTrial.prob_eq_zero_of_notMem
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (j : WindowOutcome (n + 2)) {z : SectorConfig (n + 2)} (hz : z ∉ E) :
    Classical.choose h j z = 0 := by
  obtain ⟨_, _, range, prob, _, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  have hle : Classical.choose h j z ≤ 0 := by
    have ub := (prob z).summable.le_tsum j (fun i _ => (range i z).1)
    rwa [(prob z).tsum_eq, indicator_of_notMem hz] at ub
  exact le_antisymm hle (range j z).1

/-- On `E`, every outcome probability outside the active Fourier allocation vanishes. -/
theorem GibbsIntegratedWindowTrial.prob_eq_zero_of_ne_alloc
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (z : E) (j : WindowOutcome (n + 2))
    (hne : j.1 ≠ blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ))) :
    Classical.choose h j z.val = 0 := by
  let p := Classical.choose h
  obtain ⟨_, _, range, prob, law, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  let t := blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ))
  by_contra hnz
  have hp : 0 < p j z.val := lt_of_le_of_ne (range j z.val).1 (Ne.symm hnz)
  obtain ⟨_, P, eqn, _⟩ := (law z).1
  have act : ∑ I, p ⟨t, I⟩ z.val = 1 := by
    calc
      _ = ∑ I, P.prob I := Finset.sum_congr rfl fun I _ => (eqn I).symm
      _ = 1 := by simpa [CanonicalOccupations.moment] using P.mass
  have one : HasSum (fun i => p i z.val) 1 := by
    simpa only [indicator_of_mem z.property] using prob z.val
  exact hne (slater_positive_allocation t (fun i => p i z.val)
    (fun i => (range i z.val).1) one act j hp)

private theorem GibbsIntegratedWindowTrial.active_mask_orthonormal
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (j : WindowOutcome (n + 2)) (z : SectorConfig (n + 2))
    (hp : 0 < Classical.choose h j z) :
    let S := Λ.supercell l hl
    let F := Classical.choose (Classical.choose_spec h)
    z ∈ E ∧ j.2.card = n + 2 ∧
      ∀ r r' : Fin (n + 2),
        (∫ θ, maskRows j.2 (fun i => F j.1 i z) r θ *
            maskRows j.2 (fun i => F j.1 i z) r' θ ∂cellMeasure S) =
          if r = r' then 1 else 0 := by
  classical
  intro S F
  have hz : z ∈ E := by
    by_contra hno
    exact (ne_of_gt hp) (h.prob_eq_zero_of_notMem j hno)
  let zE : E := ⟨z, hz⟩
  let t := blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a zE i) ^ (-(6 / 5) : ℝ))
  obtain ⟨t', I⟩ := j
  have ht : t' = t := by
    by_contra hne
    exact (ne_of_gt hp) (h.prob_eq_zero_of_ne_alloc zE ⟨t', I⟩ hne)
  subst ht
  obtain ⟨_, _, _, _, law, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨_, P, eqn, _, orth, _⟩ := (law zE).1
  have pos : 0 < P.prob I := by rwa [eqn]
  obtain ⟨card, oi⟩ := orth I pos
  let enum := (Fintype.equivFinOfCardEq
    (show Fintype.card (↥I) = n + 2 from (Fintype.card_coe I).trans card)).symm
  have read (r : Fin (n + 2)) : maskRows I (fun i => F t i z) r = F t (enum r).val z := by
    simp only [maskRows, card, ↓reduceDIte]
    rfl
  refine ⟨hz, card, fun r r' => ?_⟩
  simp_rw [read]
  simpa using oi (enum r) (enum r')

private theorem GibbsIntegratedWindowTrial.outcome_hasSum_of_mem
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (z : E) (X : WindowOutcome (n + 2) → ℝ) :
    HasSum (fun j => Classical.choose h j z.val * X j)
      (moment
        (fun I => Classical.choose h
          ⟨blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ)), I⟩ z.val)
        (fun I => X ⟨blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ)), I⟩)) := by
  classical
  let p := Classical.choose h
  let t := blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ))
  let incl : Finset (WindowRowIndex t) ↪ WindowOutcome (n + 2) :=
    ⟨fun I => ⟨t, I⟩, fun I J eq => by cases eq; rfl⟩
  let s := Finset.univ.map incl
  have hsum : (∑ j ∈ s, p j z.val * X j) =
      moment (fun I => p ⟨t, I⟩ z.val) (fun I => X ⟨t, I⟩) := by
    rw [Finset.sum_map]
    rfl
  change HasSum (fun j => p j z.val * X j) (moment (fun I => p ⟨t, I⟩ z.val) (fun I => X ⟨t, I⟩))
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  obtain ⟨t', I⟩ := j
  have hne : t' ≠ t := by
    intro heq
    subst heq
    exact hj (Finset.mem_map.mpr ⟨I, Finset.mem_univ _, rfl⟩)
  have hp0 : p ⟨t', I⟩ z.val = 0 := h.prob_eq_zero_of_ne_alloc z ⟨t', I⟩ hne
  simp [hp0]

/-- The squared norm of `trialWave` is integrable for every outcome and inside list. -/
theorem GibbsIntegratedWindowTrial.trialWave_sq_integrable
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (j : WindowOutcome (n + 2)) (z : SectorConfig (n + 2)) :
    Integrable (fun y' => ‖(h.trialWave j z y' : ℂ)‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (n + 2)) :=
  fixedSpinSlater_sq_integrable (Λ.supercell l hl) (fun i => (z i).2)
    (fun r => maskRows j.2 (fun i => Classical.choose (Classical.choose_spec h) j.1 i z) r)

/-- Every outcome with positive probability has unit inside wavefunction mass. -/
theorem GibbsIntegratedWindowTrial.trialWave_mass
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (j : WindowOutcome (n + 2)) (z : SectorConfig (n + 2))
    (hp : 0 < Classical.choose h j z) :
    (∫ y', ‖(h.trialWave j z y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) (n + 2)) = 1 := by
  let S := Λ.supercell l hl
  let F := Classical.choose (Classical.choose_spec h)
  obtain ⟨_, _, horth⟩ := h.active_mask_orthonormal j z hp
  have h1 := fixedSpinTrial_spatial_integral S (fun i => (z i).2)
    (boxSlater (fun r => (maskRows j.2 (fun i => F j.1 i z) r : Cell → ℝ))) (fun _ => 1)
  simp only [one_mul] at h1
  unfold GibbsIntegratedWindowTrial.trialWave
  rw [h1]
  exact boxSlater_normalized (cellMeasure S)
    (fun r => (maskRows j.2 (fun i => F j.1 i z) r : Cell → ℝ))
    (fun r => (maskRows j.2 (fun i => F j.1 i z) r).continuous.memLp_of_hasCompactSupport
      (.of_compactSpace _)) horth

/-- Outcome-weighted inside wavefunction masses sum to `1` on `E` and `0` off `E`. -/
theorem GibbsIntegratedWindowTrial.outcome_hasSum_mass
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C) (z : SectorConfig (n + 2)) :
    HasSum
      (fun j => Classical.choose h j z *
        ∫ y', ‖(h.trialWave j z y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) (n + 2))
      (E.indicator (fun _ => (1 : ℝ)) z) := by
  obtain ⟨_, _, range, prob, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  refine (prob z).congr_fun fun j => ?_
  rcases (range j z).1.eq_or_lt with h0 | hp
  · simp [← h0]
  · rw [h.trialWave_mass j z hp, mul_one]

/-- **One-body Slater marginal of a chart trial.** For every `cellMeasure`-integrable
potential `g` and accepted inside list `z : E`, each outcome integral is finite
and the outcome-weighted sum equals `∫ g * one ∂cellMeasure`. -/
theorem GibbsIntegratedWindowTrial.slater_one_marginal
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    {g : Cell → ℝ} (hg : Integrable g (cellMeasure (Λ.supercell l hl))) (z : E) :
    let S := Λ.supercell l hl
    let μ := cellMeasure S
    let p := Classical.choose h
    let F := Classical.choose (Classical.choose_spec h)
    let t := blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ))
    let rows := fun i => (F t i z.val : Cell → ℝ)
    let q := fun I => p ⟨t, I⟩ z.val
    let one := fun θ => moment q (fun I => occupiedDensity μ rows (n + 1) I θ)
    (∀ j, Integrable
      (fun y' => (∑ i : Fin (n + 2), g (y' i).1) * ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2)
      (fermionConfigMeasure S (n + 2))) ∧
    HasSum
      (fun j => p j z.val *
        ∫ y', (∑ i : Fin (n + 2), g (y' i).1) * ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2
          ∂fermionConfigMeasure S (n + 2))
      (∫ θ, g θ * one θ ∂μ) := by
  classical
  intro S μ p F t rows q one
  obtain ⟨_, _, range, _, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  have hint (j : WindowOutcome (n + 2)) : Integrable
      (fun y' => (∑ i : Fin (n + 2), g (y' i).1) * ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2)
      (fermionConfigMeasure S (n + 2)) :=
    fixedSpinSlater_one_integrable S (fun i => (z.val i).2)
      (fun r => maskRows j.2 (fun i => F j.1 i z.val) r) hg
  refine ⟨hint, ?_⟩
  have hsum := h.outcome_hasSum_of_mem z fun j =>
    ∫ y', (∑ i : Fin (n + 2), g (y' i).1) * ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2
      ∂fermionConfigMeasure S (n + 2)
  have hterm (I : Finset (WindowRowIndex t)) :
      Integrable (fun θ => q I * (g θ * occupiedDensity μ rows (n + 1) I θ)) μ ∧
      q I * (∫ y', (∑ i : Fin (n + 2), g (y' i).1) * ‖(h.trialWave ⟨t, I⟩ z.val y' : ℂ)‖ ^ 2
          ∂fermionConfigMeasure S (n + 2)) =
        ∫ θ, q I * (g θ * occupiedDensity μ rows (n + 1) I θ) ∂μ := by
    rcases (range ⟨t, I⟩ z.val).1.eq_or_lt with h0 | hp
    · have hq0 : q I = 0 := h0.symm
      simp [hq0]
    · obtain ⟨_, hcard, horth⟩ := h.active_mask_orthonormal ⟨t, I⟩ z.val hp
      have hdens (θ : Cell) :
          (∑ r : Fin (n + 2), (maskRows I (fun i => F t i z.val) r θ) ^ 2) =
            occupiedDensity μ rows (n + 1) I θ :=
        maskRows_occupiedDensity S I (fun i => F t i z.val) hcard horth θ
      let φ : C(Cell, ℝ) := ⟨fun θ => ∑ r : Fin (n + 2), (maskRows I (fun i => F t i z.val) r θ) ^ 2,
        by fun_prop⟩
      have hgi : Integrable (fun θ => g θ * occupiedDensity μ rows (n + 1) I θ) μ := by
        simp_rw [← hdens]
        exact hg.mul_bdd φ.continuous.aestronglyMeasurable
          (ae_of_all _ fun θ => φ.norm_coe_le_norm θ)
      refine ⟨hgi.const_mul (q I), ?_⟩
      have hone := fixedSpinSlater_one S (fun i => (z.val i).2)
        (fun r => maskRows I (fun i => F t i z.val) r) horth hg
      unfold GibbsIntegratedWindowTrial.trialWave
      rw [hone]
      simp_rw [hdens]
      rw [← integral_const_mul]
  have hval : moment q (fun I =>
      ∫ y', (∑ i : Fin (n + 2), g (y' i).1) * ‖(h.trialWave ⟨t, I⟩ z.val y' : ℂ)‖ ^ 2
        ∂fermionConfigMeasure S (n + 2)) = ∫ θ, g θ * one θ ∂μ := by
    unfold moment
    simp_rw [fun I => (hterm I).2]
    rw [← integral_finsetSum _ fun I _ => (hterm I).1]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [one, moment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => by ring
  convert hsum using 1
  exact hval.symm

/-- **Unordered-pair Slater marginal of a chart trial.** For every product-integrable
kernel `K` and accepted inside list `z : E`, each outcome integral is finite
and the outcome-weighted sum equals `(∫ K * two ∂μ.prod μ) / 2`. -/
theorem GibbsIntegratedWindowTrial.slater_pair_marginal
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    {K : Cell × Cell → ℝ}
    (hK : Integrable K ((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))))
    (z : E) :
    let S := Λ.supercell l hl
    let μ := cellMeasure S
    let p := Classical.choose h
    let F := Classical.choose (Classical.choose_spec h)
    let t := blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ))
    let rows := fun i => (F t i z.val : Cell → ℝ)
    let q := fun I => p ⟨t, I⟩ z.val
    let two := fun Z : Cell × Cell => moment q (fun I => occupiedPair μ rows n I Z.1 Z.2)
    (∀ j, Integrable
      (fun y' => (∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, K ((y' i).1, (y' k).1)) *
        ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2)
      (fermionConfigMeasure S (n + 2))) ∧
    HasSum
      (fun j => p j z.val *
        ∫ y', (∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, K ((y' i).1, (y' k).1)) *
          ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2))
      ((∫ Z : Cell × Cell, K Z * two Z ∂μ.prod μ) / 2) := by
  classical
  intro S μ p F t rows q two
  obtain ⟨_, _, range, _, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  have hint (j : WindowOutcome (n + 2)) : Integrable
      (fun y' => (∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, K ((y' i).1, (y' k).1)) *
        ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2)
      (fermionConfigMeasure S (n + 2)) :=
    fixedSpinSlater_pair_integrable S (fun i => (z.val i).2)
      (fun r => maskRows j.2 (fun i => F j.1 i z.val) r) hK
  refine ⟨hint, ?_⟩
  have hsum := h.outcome_hasSum_of_mem z fun j =>
    ∫ y', (∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, K ((y' i).1, (y' k).1)) *
      ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2)
  have hterm (I : Finset (WindowRowIndex t)) :
      Integrable (fun Z : Cell × Cell => q I * (K Z * occupiedPair μ rows n I Z.1 Z.2)) (μ.prod μ) ∧
      q I * (∫ y', (∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, K ((y' i).1, (y' k).1)) *
          ‖(h.trialWave ⟨t, I⟩ z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2)) =
        (∫ Z : Cell × Cell, q I * (K Z * occupiedPair μ rows n I Z.1 Z.2) ∂μ.prod μ) / 2 := by
    rcases (range ⟨t, I⟩ z.val).1.eq_or_lt with h0 | hp
    · have hq0 : q I = 0 := h0.symm
      simp [hq0]
    · obtain ⟨_, hcard, horth⟩ := h.active_mask_orthonormal ⟨t, I⟩ z.val hp
      have hpair (Z : Cell × Cell) :
          boxPairDensity (fun r θ => maskRows I (fun i => F t i z.val) r θ) Z.1 Z.2 =
            occupiedPair μ rows n I Z.1 Z.2 :=
        maskRows_occupiedPair S I (fun i => F t i z.val) hcard horth Z.1 Z.2
      let φ : C(Cell × Cell, ℝ) :=
        ⟨fun Z => boxPairDensity (fun r θ => maskRows I (fun i => F t i z.val) r θ) Z.1 Z.2, by
          unfold boxPairDensity
          fun_prop⟩
      have hKi : Integrable (fun Z : Cell × Cell => K Z * occupiedPair μ rows n I Z.1 Z.2)
          (μ.prod μ) := by
        simp_rw [← hpair]
        exact hK.mul_bdd φ.continuous.aestronglyMeasurable
          (ae_of_all _ fun Z => φ.norm_coe_le_norm Z)
      refine ⟨hKi.const_mul (q I), ?_⟩
      have hpairs := fixedSpinSlater_pairs S (fun i => (z.val i).2)
        (fun r => maskRows I (fun i => F t i z.val) r) horth hK
      unfold GibbsIntegratedWindowTrial.trialWave
      rw [hpairs]
      simp_rw [hpair]
      rw [← mul_div_assoc, ← integral_const_mul]
  have hval : moment q (fun I =>
      ∫ y', (∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, K ((y' i).1, (y' k).1)) *
        ‖(h.trialWave ⟨t, I⟩ z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2)) =
      (∫ Z : Cell × Cell, K Z * two Z ∂μ.prod μ) / 2 := by
    unfold moment
    simp_rw [fun I => (hterm I).2]
    rw [← Finset.sum_div, ← integral_finsetSum _ fun I _ => (hterm I).1]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun Z => ?_)
    simp only [two, moment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => by ring
  convert hsum using 1
  exact hval.symm

/-- **Integrability of the inside interaction energy against `trialWave`** for
every outcome, old list, exterior list, and `μcell`-integrable Green kernel `G'`. -/
theorem GibbsIntegratedWindowTrial.slater_interactions_integrable
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    {G' : Cell → ℝ} (hG' : Integrable G' μcell)
    (j : WindowOutcome (n + 2)) (z : SectorConfig (n + 2)) (b : SectorConfig m) :
    let S := Λ.supercell l hl
    Integrable
      (fun y' => ((∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, G' ((y' i).1 - (y' k).1)) +
        ∑ i : Fin (n + 2), chamberPotential M hl G' b (y' i).1) *
        ‖(h.trialWave j z y' : ℂ)‖ ^ 2)
      (fermionConfigMeasure S (n + 2)) := by
  intro S
  let F := Classical.choose (Classical.choose_spec h)
  have hpair := fixedSpinSlater_pair_integrable S (fun i => (z i).2)
    (fun r => maskRows j.2 (fun i => F j.1 i z) r) (integrable_sub_prod_cellMeasure S hG')
  have hone := fixedSpinSlater_one_integrable S (fun i => (z i).2)
    (fun r => maskRows j.2 (fun i => F j.1 i z) r) (integrable_chamberPotential M hl hG' b)
  refine (hpair.add hone).congr (ae_of_all _ fun y' => ?_)
  change _ + _ =
    ((∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, G' ((y' i).1 - (y' k).1)) +
      ∑ i : Fin (n + 2), chamberPotential M hl G' b (y' i).1) *
      ‖(h.trialWave j z y' : ℂ)‖ ^ 2
  unfold GibbsIntegratedWindowTrial.trialWave
  ring

/-- **Identification of the chart Slater marginals with the left side of `Interactions`.**
For any `μcell`-integrable kernel `G'`, accepted list `z : E`, and exterior list `b`,
the outcome-weighted sum of the inside-pair plus `chamberPotential` integrals of
`h.trialWave` equals the exact left side of `GibbsIntegratedWindowTrial.Interactions`. -/
theorem GibbsIntegratedWindowTrial.slater_interactions_eq
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    {G' : Cell → ℝ} (hG' : Integrable G' μcell) (z : E) (b : SectorConfig m) :
    let S := Λ.supercell l hl
    let μ := cellMeasure S
    let p := Classical.choose h
    let F := Classical.choose (Classical.choose_spec h)
    let t := blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ))
    let rows := fun i => (F t i z.val : Cell → ℝ)
    let q := fun I => p ⟨t, I⟩ z.val
    let two := fun Z : Cell × Cell => moment q (fun I => occupiedPair μ rows n I Z.1 Z.2)
    let one := fun θ => moment q (fun I => occupiedDensity μ rows (n + 1) I θ)
    HasSum
      (fun j => p j z.val *
        ∫ y', ((∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, G' ((y' i).1 - (y' k).1)) +
            ∑ i : Fin (n + 2), chamberPotential M hl G' b (y' i).1) *
          ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2))
      ((∫ Z : Cell × Cell, G' (Z.1 - Z.2) * two Z ∂μ.prod μ) / 2 +
        ∫ θ, chamberPotential M hl G' b θ * one θ ∂μ) := by
  intro S μ p F t rows q two one
  obtain ⟨hip, hsp⟩ := h.slater_pair_marginal (integrable_sub_prod_cellMeasure S hG') z
  obtain ⟨hio, hso⟩ := h.slater_one_marginal (integrable_chamberPotential M hl hG' b) z
  refine (hsp.add hso).congr_fun fun j => ?_
  symm
  change p j z.val * _ + p j z.val * _ = p j z.val * _
  rw [← mul_add, ← integral_add (hip j) (hio j)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y' => ?_)
  dsimp only
  ring

/-- **Upper bound on the chart Slater marginals for any `G' =ᵐ[μcell] G`.**
Transfers both the left and right sides of `GibbsIntegratedWindowTrial.interactions`
across `G' =ᵐ[μcell] G` pointwise at every `(z : E)` and `(b : SectorConfig m)`. -/
theorem GibbsIntegratedWindowTrial.slater_interactions_le
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C) (hu : UnitBlob u)
    (green : IsPeriodicGreen (Λ.supercell l hl) G)
    (apos : ∀ z i, 0 < a z i) (fit : ∀ z i, a z i ≤ greenInjectivityRadius (Λ.supercell l hl))
    {G' : Cell → ℝ} (hGG' : G' =ᵐ[μcell] G) (z : E) (b : SectorConfig m) :
    letI := M.fintypeSite
    let S := Λ.supercell l hl
    let μ := cellMeasure S
    let p := Classical.choose h
    let ρ := fun θ => ∑ i, periodizedSmear S (fun x => (blobRoot u (a z i) (y z i) x) ^ 2) θ
    (∑' j, p j z.val *
      ∫ y', ((∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, G' ((y' i).1 - (y' k).1)) +
          ∑ i : Fin (n + 2), chamberPotential M hl G' b (y' i).1) *
        ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2)) ≤
      (∫ Z : Cell × Cell, G (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2) ∂μ.prod μ) / 2 +
      (∑ k, ∫ θ, G ((b k).1 - θ) * ρ θ ∂μ) -
      (∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        ∫ θ, G (θ - toCell (toCoord S (M.nuclearPosition l j s))) * ρ θ ∂μ) +
      (C / (l : ℝ)) * (n + 2 : ℝ) / 2 := by
  let _ := M.fintypeSite
  intro S μ p ρ
  have hG' : Integrable G' μcell := green.1.congr hGG'.symm
  have heq := (h.slater_interactions_eq hG' z b).tsum_eq
  rw [heq]
  let F := Classical.choose (Classical.choose_spec h)
  let t := blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ))
  let rows := fun i => (F t i z.val : Cell → ℝ)
  let q := fun I => p ⟨t, I⟩ z.val
  let two := fun Z : Cell × Cell => moment q (fun I => occupiedPair μ rows n I Z.1 Z.2)
  let one := fun θ => moment q (fun I => occupiedDensity μ rows (n + 1) I θ)
  have hpair_eq : (∫ Z : Cell × Cell, G' (Z.1 - Z.2) * two Z ∂μ.prod μ) =
      ∫ Z : Cell × Cell, G (Z.1 - Z.2) * two Z ∂μ.prod μ :=
    integral_congr_ae ((sub_ae_prod_cellMeasure S hGG').mono fun Z hZ =>
      congrArg (· * two Z) hZ)
  have hone_eq : (∫ θ, chamberPotential M hl G' b θ * one θ ∂μ) =
      ∫ θ, chamberPotential M hl G b θ * one θ ∂μ :=
    integral_congr_ae ((chamberPotential_ae_eq M hl hGG' b).mono fun θ hθ =>
      congrArg (· * one θ) hθ)
  change (∫ Z : Cell × Cell, G' (Z.1 - Z.2) * two Z ∂μ.prod μ) / 2 +
      (∫ θ, chamberPotential M hl G' b θ * one θ ∂μ) ≤ _
  rw [hpair_eq, hone_eq]
  exact h.interactions hu green apos fit z b

/-- **Integrability of the full joined Ewald energy against `trialWave`** for
any `μcell`-integrable even kernel `Ge`. -/
theorem GibbsIntegratedWindowTrial.slater_coulomb_integrable
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    {Ge : Cell → ℝ} (hGe : Integrable Ge μcell) (heven : ∀ θ, Ge (-θ) = Ge θ)
    (j : WindowOutcome (n + 2)) (z : SectorConfig (n + 2)) (b : SectorConfig m) :
    Integrable
      (fun y' => coulomb M l hl Ge (chamberJoin e (y', b)) * ‖(h.trialWave j z y' : ℂ)‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (n + 2)) := by
  have hint := h.slater_interactions_integrable hGe j z b
  have hext := (h.trialWave_sq_integrable j z).const_mul (exteriorCoulomb M l hl Ge b)
  refine (hint.add hext).congr (ae_of_all _ fun y' => ?_)
  change _ + _ = coulomb M l hl Ge (chamberJoin e (y', b)) * ‖(h.trialWave j z y' : ℂ)‖ ^ 2
  rw [coulomb_chamberJoin_eq M l hl heven e y' b]
  ring

/-- **Full joined Ewald readout of `trialWave` for an even Green kernel.**
Combines `coulomb_chamberJoin_eq`, `slater_interactions_eq`, and `outcome_hasSum_mass`. -/
theorem GibbsIntegratedWindowTrial.slater_coulomb_eq
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    {Ge : Cell → ℝ} (hGe : Integrable Ge μcell) (heven : ∀ θ, Ge (-θ) = Ge θ)
    (z : E) (b : SectorConfig m) :
    let S := Λ.supercell l hl
    let μ := cellMeasure S
    let p := Classical.choose h
    let F := Classical.choose (Classical.choose_spec h)
    let t := blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ))
    let rows := fun i => (F t i z.val : Cell → ℝ)
    let q := fun I => p ⟨t, I⟩ z.val
    let two := fun Z : Cell × Cell => moment q (fun I => occupiedPair μ rows n I Z.1 Z.2)
    let one := fun θ => moment q (fun I => occupiedDensity μ rows (n + 1) I θ)
    HasSum
      (fun j => p j z.val *
        ∫ y', coulomb M l hl Ge (chamberJoin e (y', b)) *
          ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2))
      ((∫ Z : Cell × Cell, Ge (Z.1 - Z.2) * two Z ∂μ.prod μ) / 2 +
        (∫ θ, chamberPotential M hl Ge b θ * one θ ∂μ) +
        exteriorCoulomb M l hl Ge b) := by
  intro S μ p F t rows q two one
  have hint_sum := h.slater_interactions_eq hGe z b
  have hmass : HasSum
      (fun j => p j z.val * (exteriorCoulomb M l hl Ge b *
        ∫ y', ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2)))
      (exteriorCoulomb M l hl Ge b) := by
    have hm := (h.outcome_hasSum_mass z.val).mul_left (exteriorCoulomb M l hl Ge b)
    rw [indicator_of_mem z.property, mul_one] at hm
    exact hm.congr_fun fun j => by ring
  refine (hint_sum.add hmass).congr_fun fun j => ?_
  have hext_int : exteriorCoulomb M l hl Ge b *
      (∫ y', ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2)) =
      ∫ y', exteriorCoulomb M l hl Ge b * ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2
        ∂fermionConfigMeasure S (n + 2) :=
    (integral_const_mul _ _).symm
  have hadd_int :
      (∫ y', ((∑ i : Fin (n + 2), ∑ k ∈ Finset.Iio i, Ge ((y' i).1 - (y' k).1)) +
          ∑ i : Fin (n + 2), chamberPotential M hl Ge b (y' i).1) *
        ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2)) +
      (∫ y', exteriorCoulomb M l hl Ge b * ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2
        ∂fermionConfigMeasure S (n + 2)) =
      ∫ y', coulomb M l hl Ge (chamberJoin e (y', b)) *
        ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2) := by
    rw [← integral_add (h.slater_interactions_integrable hGe j z.val b)
      ((h.trialWave_sq_integrable j z.val).const_mul (exteriorCoulomb M l hl Ge b))]
    refine integral_congr_ae (ae_of_all _ fun y' => ?_)
    dsimp only
    rw [coulomb_chamberJoin_eq M l hl heven e y' b]
    ring
  symm
  change p j z.val * _ + p j z.val * _ = p j z.val * _
  rw [hext_int, ← mul_add, hadd_int]

/-- **Full joined Ewald upper bound for an even `Ge =ᵐ[μcell] G`.** -/
theorem GibbsIntegratedWindowTrial.slater_coulomb_le
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C) (hu : UnitBlob u)
    (green : IsPeriodicGreen (Λ.supercell l hl) G)
    (apos : ∀ z i, 0 < a z i) (fit : ∀ z i, a z i ≤ greenInjectivityRadius (Λ.supercell l hl))
    {Ge : Cell → ℝ} (hGGe : Ge =ᵐ[μcell] G) (heven : ∀ θ, Ge (-θ) = Ge θ)
    (z : E) (b : SectorConfig m) :
    letI := M.fintypeSite
    let S := Λ.supercell l hl
    let μ := cellMeasure S
    let p := Classical.choose h
    let ρ := fun θ => ∑ i, periodizedSmear S (fun x => (blobRoot u (a z i) (y z i) x) ^ 2) θ
    (∑' j, p j z.val *
      ∫ y', coulomb M l hl Ge (chamberJoin e (y', b)) *
        ‖(h.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure S (n + 2)) ≤
      (∫ Z : Cell × Cell, G (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2) ∂μ.prod μ) / 2 +
      (∑ k, ∫ θ, G ((b k).1 - θ) * ρ θ ∂μ) -
      (∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        ∫ θ, G (θ - toCell (toCoord S (M.nuclearPosition l j s))) * ρ θ ∂μ) +
      (C / (l : ℝ)) * (n + 2 : ℝ) / 2 + exteriorCoulomb M l hl Ge b := by
  let _ := M.fintypeSite
  intro S μ p ρ
  have hGe : Integrable Ge μcell := green.1.congr hGGe.symm
  have hc := (h.slater_coulomb_eq hGe heven z b).tsum_eq
  have hi := (h.slater_interactions_eq hGe z b).tsum_eq
  have hle := h.slater_interactions_le hu green apos fit hGGe z b
  linarith

end Chart
end ThermalCrystals.BlobBudget

namespace ThermalCrystals.PhysicalBoundary.CalibratedWindow
open BlobBudget RadialCountGate CanonicalOccupations

variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

/-- **Integrability of the joined `evenGreen` Ewald energy against `trialWave`**
on any chart of a `CalibratedWindow`, for every outcome, old inside list, and exterior list. -/
theorem chart_slater_coulomb_integrable (I : CrowdedPlacement (M.q * w.D.l ^ 3) 2)
    (j : WindowOutcome (innerCount I.val - 2 + 2))
    (z : SectorConfig (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val)) :
    let Ge := evenGreen w.D.B.green_eq
    let Ve := coulomb M w.D.l w.D.hl Ge
    let tr := w.banks (placementChart I) d.hu d.ub
    Integrable
      (fun y' => Ve (chamberJoin (placementChart I) (y', b)) * ‖(tr.trialWave j z y' : ℂ)‖ ^ 2)
      (fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) :=
  (w.banks (placementChart I) d.hu d.ub).slater_coulomb_integrable
    (w.D.B.green_eq.1.congr (evenGreen_ae w.D.B.green_eq).symm)
    (evenGreen_neg w.D.B.green_eq) j z b

/-- **Full `evenGreen` Ewald upper bound for a chart of a `CalibratedWindow`.**
Matches the `evenGreen w.D.B.green_eq` potential `Ve` in `CalibratedWindow.ketTrace_coulomb_parts`
and bounds the outcome-weighted inside integral by the window's classical smeared
interaction energy (with `w.D.B.green`) plus `exteriorCoulomb` (with `evenGreen`). -/
theorem chart_slater_coulomb_le (I : CrowdedPlacement (M.q * w.D.l ^ 3) 2)
    (z : directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val)) :
    letI := M.fintypeSite
    let n := innerCount I.val - 2
    let μ := cellMeasure w.D.S
    let Ge := evenGreen w.D.B.green_eq
    let Ve := coulomb M w.D.l w.D.hl Ge
    let tr := w.banks (placementChart I) d.hu d.ub
    let p := Classical.choose tr
    let yᵢ := fun i : Fin (n + 2) => w.L (z.val i).1
    let aᵢ := fun i : Fin (n + 2) => clippedRadius w.D.z w.D.t W w.D.r (yᵢ i)
    let ρ := fun θ => ∑ i : Fin (n + 2),
      periodizedSmear w.D.S (fun x => (blobRoot d.u (aᵢ i) (yᵢ i) x) ^ 2) θ
    (∑' j, p j z.val *
      ∫ y', Ve (chamberJoin (placementChart I) (y', b)) *
        ‖(tr.trialWave j z.val y' : ℂ)‖ ^ 2 ∂fermionConfigMeasure w.D.S (n + 2)) ≤
      (∫ Z : Cell × Cell, w.D.B.green (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2) ∂μ.prod μ) / 2 +
      (∑ k, ∫ θ, w.D.B.green ((b k).1 - θ) * ρ θ ∂μ) -
      (∑ j : Fin 3 → Fin w.D.l, ∑ s : M.Site, M.charge s *
        ∫ θ, w.D.B.green (θ - toCell (toCoord w.D.S (M.nuclearPosition w.D.l j s))) * ρ θ ∂μ) +
      (d.C / (w.D.l : ℝ)) * (n + 2 : ℝ) / 2 + exteriorCoulomb M w.D.l w.D.hl Ge b := by
  have lh : 0 < w.D.ℓ := (physical_collar_width w.D.hr (mul_pos w.D.hA (by linarith [w.D.hK]))).1
  let n := innerCount I.val - 2
  let E := directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
  let y := fun (v : E) (i : Fin (n + 2)) => w.L (v.val i).1
  let aᵢ := fun (v : E) i => clippedRadius w.D.z w.D.t W w.D.r (y v i)
  have pos (v : E) i : 0 < aᵢ v i := (half_pos lh).trans_le (v.property.2.1 i)
  have small (v : E) i : aᵢ v i ≤ greenInjectivityRadius w.D.S := by
    have bound : aᵢ v i ≤ (w.D.t - ‖y v i - w.D.z‖) / 2 := min_le_left _ _
    have hfit : 2 * ((2 * W + 2) * w.D.r + 3 * w.D.r) < greenInjectivityRadius w.D.S := w.D.fit
    have ht2 : w.D.t ≤ (2 * W + 2) * w.D.r + w.D.r := w.D.ht.2
    have ha : 0 < (2 * W + 2) * w.D.r + 3 * w.D.r := w.D.ha
    linarith [w.D.hr, norm_nonneg (y v i - w.D.z)]
  exact (w.banks (placementChart I) d.hu d.ub).slater_coulomb_le
    d.hu w.D.B.green_eq pos small (evenGreen_ae w.D.B.green_eq) (evenGreen_neg w.D.B.green_eq) z b

end ThermalCrystals.PhysicalBoundary.CalibratedWindow
