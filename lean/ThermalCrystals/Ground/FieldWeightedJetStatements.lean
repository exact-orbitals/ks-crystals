import ThermalCrystals.Ground.MaskedJetBudgetInterface

/-!
# Statement layer for field-weighted jets

Statement definitions inside `ThermalCrystals.Ground.FieldWeightedJets`:

1. **Tube and jet structures:**
   - `physBasisVec`, `physPartial`, `physCartesianDeriv`;
   - `TubeMaskProfile a μ_mask` and `tubeProductMask`;
   - `IsHoleSpectatorResidual E c z R_res` (with `jetHoleForm_eq_re_inner_of_residual`) and
     `JetPatchMomentInputs`.
2. **Exact `_statement : Prop` target:**
   - `masked_column_budgets_of_patch_inputs_statement` (Layer A, arbitrary `Z ≥ 0` centre `c`).
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open PhysicalBoundary GateKinetic Transport

/-! ## 1. Cartesian derivatives and finite multi-index linear combinations on `Phys` -/

/-- Standard `i`-th unit Cartesian basis vector in `Phys = EuclideanSpace ℝ (Fin 3)`. -/
def physBasisVec (i : Fin 3) : Phys :=
  EuclideanSpace.single i (1 : ℝ)

/-- First partial derivative along the `i`-th Cartesian coordinate on `Phys`. -/
def physPartial {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (i : Fin 3) (F : Phys → H) (x : Phys) : H :=
  fderiv ℝ F x (physBasisVec i)

/-- Iterated Cartesian partial derivative `∂_x^α F = ∂_{x_0}^{α 0} ∂_{x_1}^{α 1} ∂_{x_2}^{α 2} F`. -/
def physCartesianDeriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α : Fin 3 → ℕ) (F : Phys → H) : Phys → H :=
  (physPartial 0)^[α 0] ((physPartial 1)^[α 1] ((physPartial 2)^[α 2] F))

private theorem eqOn_iter_physPartial_of_eqOn_open {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (i : Fin 3) {U : Set Phys} (hU : IsOpen U) :
    ∀ (m : ℕ) {F G : Phys → H}, EqOn F G U → EqOn ((physPartial i)^[m] F) ((physPartial i)^[m] G) U
  | 0, _, _, hFG => hFG
  | m + 1, F, G, hFG => by
      have ih := eqOn_iter_physPartial_of_eqOn_open i hU m hFG
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro x hx
      change fderiv ℝ ((physPartial i)^[m] F) x (physBasisVec i) =
        fderiv ℝ ((physPartial i)^[m] G) x (physBasisVec i)
      have hev : (physPartial i)^[m] F =ᶠ[𝓝 x] (physPartial i)^[m] G :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, ih⟩
      rw [hev.fderiv_eq]

/-- Two functions agreeing on an open neighborhood of `c` have identical `physCartesianDeriv α`
at `c` for every multi-index `α`. -/
theorem physCartesianDeriv_eq_of_eqOn_open {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set Phys} (hU : IsOpen U) {c : Phys} (hc : c ∈ U)
    {F G : Phys → H} (hFG : EqOn F G U) (α : Fin 3 → ℕ) :
    physCartesianDeriv α F c = physCartesianDeriv α G c := by
  have h2 := eqOn_iter_physPartial_of_eqOn_open 2 hU (α 2) hFG
  have h1 := eqOn_iter_physPartial_of_eqOn_open 1 hU (α 1) h2
  have h0 := eqOn_iter_physPartial_of_eqOn_open 0 hU (α 0) h1
  exact h0 hc

/-! ## 2. Smooth mask profiles -/

/-- Admissible smooth one-electron mask factor for a tube of radius `a`:
smooth (`ContDiff ℝ ∞`), taking values in `[0, 1]`, vanishing on a ball of radius `r₁ > 3 * a`
(so buffered strictly inside `{min_i ‖y_i - c‖ > 3a}`), and equal to `1` outside
`closedBall 0 (4 * a)`. -/
structure TubeMaskProfile (a : ℝ) (μ_mask : Phys → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ μ_mask
  mem_Icc : ∀ u : Phys, 0 ≤ μ_mask u ∧ μ_mask u ≤ 1
  exists_inner_buffer : ∃ r₁ : ℝ, 3 * a < r₁ ∧ ∀ u : Phys, ‖u‖ ≤ r₁ → μ_mask u = 0
  one_outside : ∀ u : Phys, 4 * a ≤ ‖u‖ → μ_mask u = 1

/-- Product spectator symbol `∏ i, μ_mask (chartPoint S c (q i).1 - c)` on `ColumnIndex n`. -/
def tubeProductSymbol (S : Lattice) (n : ℕ) (c : Phys) (μ_mask : Phys → ℝ)
    (p : ColumnIndex n) : ℝ :=
  ∏ i : Fin n, μ_mask (chartPoint S c (p.2.2 i).1 - c)

private theorem memLp_tubeProductMask {S : Lattice} {n : ℕ} {a : ℝ} (c : Phys)
    {μ_mask : Phys → ℝ} (hmask : TubeMaskProfile a μ_mask) (v : ColumnSpace S n) :
    MemLp (fun p : ColumnIndex n => (tubeProductSymbol S n c μ_mask p : ℂ) * v p) 2
      (columnMeasure S n) := by
  have hmeas_sym : Measurable (tubeProductSymbol S n c μ_mask) := by
    unfold tubeProductSymbol
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hmask.smooth.continuous.measurable.comp
      (((measurable_chartPoint S c).comp
        (measurable_fst.comp ((measurable_pi_apply i).comp
          (measurable_snd.comp measurable_snd)))).sub measurable_const)
  refine (Lp.memLp v).of_le_mul (c := 1)
    ((Complex.measurable_ofReal.comp hmeas_sym).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v))
    (ae_of_all _ fun p => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ tubeProductSymbol S n c μ_mask p :=
    Finset.prod_nonneg fun i _ => (hmask.mem_Icc _).1
  have h1 : tubeProductSymbol S n c μ_mask p ≤ 1 := by
    unfold tubeProductSymbol
    exact (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
      ⟨zero_le_one, le_rfl⟩ (fun i _ => hmask.mem_Icc _)).2
  rw [abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Multiplication of a column vector `v : ColumnSpace S n` by `tubeProductSymbol S n c μ_mask`. -/
def tubeProductMask {a : ℝ} (S : Lattice) (n : ℕ) (c : Phys) {μ_mask : Phys → ℝ}
    (hmask : TubeMaskProfile a μ_mask) (v : ColumnSpace S n) : ColumnSpace S n :=
  (memLp_tubeProductMask c hmask v).toLp _

/-! ## 3. Global `L²` hole-spectator residual and fixed-patch moment inputs -/

/-- Global `L²` spectator residual relation `R_res = (K_spec + jetHoleCoulomb(c) - E₀) z` on
`ColumnSpace S n`. Using `jetHoleCoulomb` makes `R_res` independent of the
pointwise representative of `E.cell.green` at tag minus nucleus, so it is well-defined at both
nuclear (`Z > 0`) and interstitial (`Z = 0`) centres `c`. -/
structure IsHoleSpectatorResidual {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys)
    (z R_res : ColumnSpace (Λ.supercell l hl) (spectators M l)) : Prop where
  opDomain : SpectatorOperatorDomain E (cellPoint (Λ.supercell l hl) c) z
  slice_residual :
    ∀ (k : ℕ) (σ : Fin 2),
      ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
        columnSlice R_res k σ q =
          sectorKinOp (Λ.supercell l hl) (columnSlice z k σ) (opDomain.memH2 k σ) q +
            ((jetHoleCoulomb M l hl E.cell.green (cellPoint (Λ.supercell l hl) c) q -
                E.groundEnergy : ℝ) : ℂ) * columnSlice z k σ q

private theorem integrable_jetHoleCoulomb_of_formDomain {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {z₀ : Cell}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hdom : SpectatorFormDomain E z₀ z) :
    Integrable (fun p : ColumnIndex (spectators M l) =>
        jetHoleCoulomb M l hl E.cell.green z₀ p.2.2 * ‖z p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  let n := spectators M l
  let V_nuc : ℝ := ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
    M.charge a * E.cell.green (z₀ - nucleusCell M l hl j a)
  have hsq : Integrable (fun p : ColumnIndex n => ‖z p‖ ^ 2) (columnMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)
  have hpt : ∀ p : ColumnIndex n,
      jetHoleCoulomb M l hl E.cell.green z₀ p.2.2 * ‖z p‖ ^ 2 =
        coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z₀, p.2.1), p.2.2)) *
          ‖z p‖ ^ 2 + V_nuc * ‖z p‖ ^ 2 := by
    intro p
    have ht : coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z₀, 0), p.2.2)) =
        taggedCoulomb M l hl E.cell.green z₀ p.2.2 := rfl
    have hsplit := taggedCoulomb_split M l hl E.cell.green z₀ p.2.2
    rw [coulomb_tagJoin_spin, ht, hsplit]
    unfold jetHoleCoulomb
    dsimp only [V_nuc]
    ring
  exact (Integrable.add hdom.coulomb_integrable (hsq.const_mul V_nuc)).congr
    (ae_of_all _ fun p => (hpt p).symm)

/-- Exact pairing identity `jetHoleForm E (cellPoint S c) z = Re ⟪z, R_res⟫` for any column `z`
with hole-spectator residual `R_res`. -/
theorem jetHoleForm_eq_re_inner_of_residual {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys}
    {z R_res : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hres : IsHoleSpectatorResidual E c z R_res) :
    jetHoleForm E (cellPoint (Λ.supercell l hl) c) z = (inner ℂ z R_res).re := by
  let S := Λ.supercell l hl
  let n := spectators M l
  let z₀ := cellPoint S c
  have hre_inner : HasSum
      (fun k => ∑ σ : Fin 2, (inner ℂ (columnSlice z k σ) (columnSlice R_res k σ)).re)
      (inner ℂ z R_res).re := by
    refine (Complex.reCLM.hasSum (hasSum_inner_columnSlice z R_res)).congr_fun fun k => ?_
    rw [Complex.reCLM_apply, Complex.re_sum]
  have hcoul_int := integrable_jetHoleCoulomb_of_formDomain hres.opDomain.toSpectatorFormDomain
  have hcoul_sum : HasSum
      (fun k => ∑ σ : Fin 2,
        ∫ q, jetHoleCoulomb M l hl E.cell.green z₀ q * ‖columnSlice z k σ q‖ ^ 2
          ∂fermionConfigMeasure S n)
      (∫ p, jetHoleCoulomb M l hl E.cell.green z₀ p.2.2 * ‖z p‖ ^ 2 ∂columnMeasure S n) := by
    refine (hasSum_integral_columnSlices hcoul_int).congr_fun fun k =>
      Finset.sum_congr rfl fun σ _ => integral_congr_ae ?_
    filter_upwards [columnSlice_ae z k σ] with q hq
    rw [hq]
  have hnorm_sum := (hasSum_norm_sq_columnSlice z).mul_left E.groundEnergy
  have hkin_sum : HasSum
      (fun k => ∑ σ : Fin 2, (sectorKin S (columnSlice z k σ) (columnSlice z k σ)).re)
      (columnKinForm z) := hres.opDomain.kin_summable.hasSum
  have hform_sum : HasSum
      (fun k =>
        (∑ σ : Fin 2, (sectorKin S (columnSlice z k σ) (columnSlice z k σ)).re) +
          (∑ σ : Fin 2, ∫ q, jetHoleCoulomb M l hl E.cell.green z₀ q * ‖columnSlice z k σ q‖ ^ 2
            ∂fermionConfigMeasure S n) -
          E.groundEnergy * (∑ σ : Fin 2, ‖columnSlice z k σ‖ ^ 2))
      (jetHoleForm E z₀ z) :=
    (hkin_sum.add hcoul_sum).sub hnorm_sum
  refine hform_sum.unique (hre_inner.congr_fun fun k => ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let w := columnSlice z k σ
  let Kw := sectorKinOp S w (hres.opDomain.memH2 k σ)
  have hw_sq : Integrable (fun q => ‖w q‖ ^ 2) (fermionConfigMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  have hcoul_slice : Integrable
      (fun q => jetHoleCoulomb M l hl E.cell.green z₀ q * ‖w q‖ ^ 2)
      (fermionConfigMeasure S n) := by
    refine (integrable_columnSlices hcoul_int k σ).congr ?_
    filter_upwards [columnSlice_ae z k σ] with q hq
    rw [hq]
  have hdiff_slice : Integrable
      (fun q => (jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) * ‖w q‖ ^ 2)
      (fermionConfigMeasure S n) := by
    refine (hcoul_slice.sub (hw_sq.const_mul E.groundEnergy)).congr
      (ae_of_all _ fun q => ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hinner_eq : (inner ℂ w (columnSlice R_res k σ)).re =
      (inner ℂ w Kw).re +
        ∫ q, (jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) * ‖w q‖ ^ 2
          ∂fermionConfigMeasure S n := by
    rw [L2.inner_def, L2.inner_def, ← RCLike.re_eq_complex_re,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) w (columnSlice R_res k σ)),
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) w Kw),
      ← integral_add (L2.integrable_inner (𝕜 := ℂ) w Kw).re hdiff_slice]
    refine integral_congr_ae ?_
    filter_upwards [hres.slice_residual k σ] with q hq
    change (inner ℂ (w q) (columnSlice R_res k σ q)).re =
      (inner ℂ (w q) (Kw q)).re +
        (jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) * ‖w q‖ ^ 2
    rw [hq, RCLike.inner_apply, RCLike.inner_apply, add_mul, Complex.add_re]
    congr 1
    have hmul : ((jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy : ℝ) : ℂ) *
        w q * conj (w q) =
        (((jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) * ‖w q‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [hmul, Complex.ofReal_re]
  have hnorm_w : ‖w‖ ^ 2 = ∫ q, ‖w q‖ ^ 2 ∂fermionConfigMeasure S n := by
    have h := norm_sq_toLp (Lp.memLp w)
    rwa [Lp.toLp_coeFn] at h
  rw [hinner_eq, ← re_sectorKin_eq w (hres.opDomain.memH2 k σ)]
  have hsub_int :
      (∫ q, (jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) * ‖w q‖ ^ 2
        ∂fermionConfigMeasure S n) =
      (∫ q, jetHoleCoulomb M l hl E.cell.green z₀ q * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n) -
        E.groundEnergy * ‖w‖ ^ 2 := by
    simp_rw [sub_mul]
    rw [integral_sub hcoul_slice (hw_sq.const_mul E.groundEnergy), integral_const_mul, ← hnorm_w]
  rw [hsub_int]
  ring

/-- Fixed-patch moment inputs for Layer A on a masked column `z` with hole
`radialCoreBall S c b` at any physical centre `c` (`Z ≥ 0`, nuclear or interstitial): operator
domain membership, `‖z‖ ≤ C_mass`, global `L²` hole-spectator residual `‖R_res‖ ≤ C_res`, uniform
fixed-patch restored neutral field energy `≤ C_fld`, and uniform translated count moments
`≤ C_cnt p` for all powers `p : ℕ`. -/
structure JetPatchMomentInputs {Λ : Lattice} {l : ℕ} {hl : 1 ≤ l}
    (M : NeutralMotif Λ) (η : NeutralSmear) (r_η : ℝ)
    (E : GroundCell M l hl) (c : Phys)
    (b C_mass C_res C_fld : ℝ) (C_cnt : ℕ → ℝ)
    (z : ColumnSpace (Λ.supercell l hl) (spectators M l)) : Prop where
  opDomain : SpectatorOperatorDomain E (cellPoint (Λ.supercell l hl) c) z
  hasHole : JetHasHole (Λ.supercell l hl) c b z
  norm_le : ‖z‖ ≤ C_mass
  exists_residual :
    ∃ R_res : ColumnSpace (Λ.supercell l hl) (spectators M l),
      IsHoleSpectatorResidual E c z R_res ∧ ‖R_res‖ ≤ C_res
  patch_restoredField_le :
    ∀ v₀ : Phys,
      (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall v₀ b)
            (smearChart (Λ.supercell l hl) E.cell.green η (chargeList M hl x)
              (toCoord (Λ.supercell l hl) c)))
          ∂jetTagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
            (cellPoint (Λ.supercell l hl) c) z) ≤
        ENNReal.ofReal C_fld
  patch_count_moment_le :
    ∀ (p : ℕ) (y₀ : Phys),
      (∫ w, ((1 + taggedCount (radialCoreBall (Λ.supercell l hl) y₀ b) w.2.2 : ℝ) ^ p) *
          ‖z w‖ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l)) ≤ C_cnt p

/-! ## 4. Exact `_statement : Prop` targets -/

/-- **Layer A (patch cover, arbitrary `Z ≥ 0` centre `c`):** from fixed-patch count,
restored-field, and global `L²` residual bounds `JetPatchMomentInputs` on any masked column `z`
with hole radius `b > 0` (`4 * r_η ≤ b`), all four unnormalized local budgets
`JetUnnormalizedBudgets` hold for every `0 ≤ D` with `C_bud` chosen before `D, l, hl, E, c, z`. -/
def masked_column_budgets_of_patch_inputs_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) (δ r_η b : ℝ),
    GreenSmear r_η η.profile →
    0 < δ →
    (∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖) →
    2 * r_η ≤ δ →
    0 < b →
    4 * r_η ≤ b →
    ∀ (C_mass C_res C_fld : ℝ) (C_cnt : ℕ → ℝ),
      0 ≤ C_mass → 0 ≤ C_res → 0 ≤ C_fld → (∀ p, 0 ≤ C_cnt p) →
      ∃ C_bud : ℝ, 0 ≤ C_bud ∧
        ∀ (D : ℝ), 0 ≤ D →
          ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys)
            (z : ColumnSpace (Λ.supercell l hl) (spectators M l)),
            ChartFits (Λ.supercell l hl) (8 * b) →
            JetPatchMomentInputs M η r_η E c b C_mass C_res C_fld C_cnt z →
            JetUnnormalizedBudgets M η r_η E c D C_bud z

end ThermalCrystals.Ground.FieldWeightedJets
