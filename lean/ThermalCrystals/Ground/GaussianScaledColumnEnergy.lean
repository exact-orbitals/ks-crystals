module

public import ThermalCrystals.Ground.GaussianHilbertPairingVolume
public import ThermalCrystals.Ground.ColumnChartCoordinates
public import ThermalCrystals.Ground.TagKineticUniform
public import ThermalCrystals.Ground.ColumnGaussRellich

/-!
# Gaussian mass and energy of the rescaled column

The rescaled column has unit Gaussian mass, and its Gaussian Dirichlet integral is the frequency
minus the normalized stress.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace ThermalCrystals.Ground

local notation "μ" => degreeGaussianMeasure
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem gaussianKernel_dilate {r : ℝ} (hr : 0 < r) (x : Phys) :
    gaussKernel r (r • x) = Real.exp (-‖x‖ ^ 2 / 2) := by
  unfold gaussKernel
  rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
  congr 1
  field_simp [hr.ne']

/-- A Gaussian integral as a weighted volume integral. -/
private theorem degreeGaussianIntegral_scalar (f : Phys → ℝ) :
    (∫ x : Phys, f x ∂μ) = ∫ x : Phys, Real.exp (-‖x‖ ^ 2 / 2) * f x := by
  let w : Phys → ℝ≥0 := fun x => (Real.exp (-‖x‖ ^ 2 / 2)).toNNReal
  have hw : Measurable w := by dsimp [w]; fun_prop
  change (∫ x : Phys, f x ∂(volume.withDensity fun x : Phys => (w x : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hw]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (w x : ℝ) * f x = _
  rw [show (w x : ℝ) = Real.exp (-‖x‖ ^ 2 / 2) from
    Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- Change of variables under a dilation. -/
private theorem integral_phys_dilate_real (f : Phys → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x : Phys, f (r • x)) = (r ^ 3)⁻¹ * ∫ x : Phys, f x := by
  have hdim : Module.finrank ℝ Phys = 3 := by simp
  have hd := Measure.integral_comp_smul (volume : Measure Phys) f r
  rw [hdim, abs_of_pos (inv_pos.2 (pow_pos hr 3))] at hd
  simpa only [smul_eq_mul] using hd

/-- An integrable cell function, lifted to physical space, is integrable against a Gaussian. -/
private theorem integrable_gaussKernel_lift (S : Lattice) (c : Phys) {r : ℝ} (hr : 0 < r)
    {g : Cell → ℝ} (hg : Integrable g μcell) :
    Integrable (fun x : Phys => gaussKernel r x * S.lift g (c + x)) volume :=
  integrable_gauss_mul_lift S c hr zero_le_one (φ := gaussKernel r)
    (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) hg

private theorem gaussianL2_dilate {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : Phys → H} (hF : StronglyMeasurable F) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (hi : Integrable (fun x : Phys => gaussKernel r x * ‖F x‖ ^ 2) volume) :
    MemLp (fun x : Phys => β • F (r • x)) 2 μ ∧
      (∫ x : Phys, ‖β • F (r • x)‖ ^ 2 ∂μ) =
        (β ^ 2 / r ^ 3) * ∫ x : Phys, gaussKernel r x * ‖F x‖ ^ 2 := by
  let g : Phys → ℝ := fun x => gaussKernel r x * ‖F x‖ ^ 2
  let W : Phys → ℝ≥0 := fun x => (Real.exp (-‖x‖ ^ 2 / 2)).toNNReal
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hpt (x : Phys) :
      Real.exp (-‖x‖ ^ 2 / 2) * ‖β • F (r • x)‖ ^ 2 = β ^ 2 * g (r • x) := by
    unfold g
    rw [gaussianKernel_dilate hr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hs : StronglyMeasurable (fun x : Phys => β • F (r • x)) :=
    (hF.comp_measurable (measurable_const_smul r)).const_smul β
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).2
    change Integrable (fun x : Phys => ‖β • F (r • x)‖ ^ 2)
      (volume.withDensity (fun x => (W x : ℝ≥0∞)))
    apply (integrable_withDensity_iff_integrable_smul hW).2
    have hd := (hi.comp_smul hr.ne').const_mul (β ^ 2)
    refine hd.congr (ae_of_all _ fun x => ?_)
    change (β ^ 2 * g (r • x)) = (W x : ℝ) * ‖β • F (r • x)‖ ^ 2
    simpa only [W, Real.coe_toNNReal _ (Real.exp_pos _).le] using (hpt x).symm
  · calc
      _ = ∫ x : Phys, Real.exp (-‖x‖ ^ 2 / 2) * ‖β • F (r • x)‖ ^ 2 :=
        degreeGaussianIntegral_scalar (fun x : Phys => ‖β • F (r • x)‖ ^ 2)
      _ = ∫ x : Phys, β ^ 2 * g (r • x) := integral_congr_ae (ae_of_all _ hpt)
      _ = _ := by
        rw [integral_const_mul, integral_phys_dilate_real g hr]
        change β ^ 2 * ((r ^ 3)⁻¹ * ∫ x : Phys, g x) =
          (β ^ 2 / r ^ 3) * ∫ x : Phys, g x
        rw [div_eq_mul_inv, mul_assoc]

/-- The gradient of the rescaled column: the chart gradient, dilated and normalized as the column
and multiplied by `r`. -/
def GroundCell.scaledColumnGradient (E : GroundCell M l hl) (c : Phys) (r : ℝ)
    (k : Fin 3) (x : Phys) : ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  (r * Real.sqrt (r ^ 3 / (E.gaussMass c r).toReal)) •
    (Λ.supercell l hl).lift (E.columnGrad k) (c + r • x)

theorem GroundCell.scaledColumn_unitGaussian (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) :
    MemLp (E.scaledColumn c r) 2 μ ∧ (∫ x : Phys, ‖E.scaledColumn c r x‖ ^ 2 ∂μ) = 1 := by
  let M₀ := (E.gaussMass c r).toReal
  have hm : 0 < M₀ := ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  let F : Phys → ColumnSpace (Λ.supercell l hl) (spectators M l) := E.chartColumn c
  let β : ℝ := Real.sqrt (r ^ 3 / M₀)
  have hF : StronglyMeasurable F := E.chartColumn_stronglyMeasurable c
  have hi : Integrable (fun x : Phys => gaussKernel r x * ‖F x‖ ^ 2) volume := by
    have hρ : Integrable E.rellichDensity μcell := (E.rellich_isLaplacian).1
    change Integrable (fun x : Phys => gaussKernel r x *
      (Λ.supercell l hl).lift E.rellichDensity (c + x)) volume
    exact integrable_gaussKernel_lift (Λ.supercell l hl) c hr hρ
  have hM₀ : (∫ x : Phys, gaussKernel r x * ‖F x‖ ^ 2) = M₀ := by
    change (∫ x : Phys, gaussKernel r x *
      (Λ.supercell l hl).lift E.rellichDensity (c + x)) = M₀
    exact (E.gaussMass_toReal_eq_integral c hr).symm
  obtain ⟨hmem, hmass⟩ := gaussianL2_dilate (F := F) hF hr β hi
  change MemLp (fun x : Phys => β • F (r • x)) 2 μ ∧
    (∫ x : Phys, ‖β • F (r • x)‖ ^ 2 ∂μ) = 1
  refine ⟨hmem, ?_⟩
  rw [hmass, hM₀]
  dsimp only [β]
  rw [Real.sq_sqrt (div_nonneg (pow_nonneg hr.le _) hm.le)]
  field_simp [hr.ne', hm.ne']

private theorem GroundCell.scaledColumnGradient_unscaled_integrable
    (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) (k : Fin 3) :
    Integrable (fun x : Phys => gaussKernel r x *
      ‖(Λ.supercell l hl).lift (E.columnGrad k) (c + x)‖ ^ 2) volume := by
  have hloc : Integrable (fun y => ‖E.columnGrad k y‖ ^ 2) μcell := by
    let f : Cell → ℝ := fun y => ‖E.columnGrad k y‖ ^ 2
    have hsm : AEStronglyMeasurable f μcell :=
      (continuous_norm.pow 2).comp_aestronglyMeasurable
        (E.columnGrad_stronglyMeasurable k).aestronglyMeasurable
    have hi : Integrable E.rellichKinetic μcell := E.integrable_rellichKinetic_μcell
    refine hi.mono' hsm ?_
    refine ae_of_all _ fun y => ?_
    change ‖(‖E.columnGrad k y‖ ^ 2 : ℝ)‖ ≤ E.rellichKinetic y
    rw [Real.norm_of_nonneg (sq_nonneg _), GroundCell.rellichKinetic]
    exact Finset.single_le_sum (f := fun k : Fin 3 => ‖E.columnGrad k y‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  change Integrable (fun x : Phys => gaussKernel r x *
    (Λ.supercell l hl).lift (fun y : Cell => ‖E.columnGrad k y‖ ^ 2) (c + x)) volume
  exact integrable_gaussKernel_lift (Λ.supercell l hl) c hr hloc

/-- The Gaussian Dirichlet integral of the rescaled column is the frequency minus
the normalized stress. -/
theorem GroundCell.scaledColumnGradient_gaussianEnergy (E : GroundCell M l hl) (c : Phys)
    {r : ℝ} (hr : 0 < r) :
    (∀ k, MemLp (E.scaledColumnGradient c r k) 2 μ) ∧
      (∑ k, ∫ x : Phys, ‖E.scaledColumnGradient c r k x‖ ^ 2 ∂μ) =
        frequency (fun s => (E.gaussMass c s).toReal) r -
          (2 * r ^ 2 / (E.gaussMass c r).toReal) *
            ∫ x : Phys, gaussKernel r x * (Λ.supercell l hl).lift E.rellichStress (c + x) := by
  let S := Λ.supercell l hl
  let M₀ := (E.gaussMass c r).toReal
  let β := r * Real.sqrt (r ^ 3 / M₀)
  have hm : 0 < M₀ := ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  have hd (k : Fin 3) := gaussianL2_dilate
    (F := fun x : Phys => S.lift (E.columnGrad k) (c + x))
    ((E.columnGrad_stronglyMeasurable k).comp_measurable
      ((Spectator.measurable_greenProjection S).comp (measurable_const_add c)))
    hr β (E.scaledColumnGradient_unscaled_integrable c hr k)
  refine ⟨fun k => (hd k).1, ?_⟩
  have hβ : β ^ 2 / r ^ 3 = r ^ 2 / M₀ := by
    simp only [β, mul_pow, Real.sq_sqrt (div_nonneg (pow_nonneg hr.le _) hm.le)]
    field_simp [hr.ne', hm.ne']
  have hk : (∑ k, ∫ x : Phys, ‖E.scaledColumnGradient c r k x‖ ^ 2 ∂μ) =
      (r ^ 2 / M₀) * ∫ x : Phys, gaussKernel r x * S.lift E.rellichKinetic (c + x) := by
    calc
      _ = ∑ k : Fin 3, (β ^ 2 / r ^ 3) * ∫ x : Phys, gaussKernel r x *
            ‖S.lift (E.columnGrad k) (c + x)‖ ^ 2 := Finset.sum_congr rfl (fun k _ => (hd k).2)
      _ = _ := by
        rw [hβ, ← Finset.mul_sum, ← integral_finsetSum _
          (fun k _ => E.scaledColumnGradient_unscaled_integrable c hr k)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [S, Lattice.lift, GroundCell.rellichKinetic, Finset.mul_sum]
  rw [hk]
  have iT := integrable_gauss_mul_lift S c hr zero_le_one
    (φ := gaussKernel r) (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) E.integrable_rellichKinetic_μcell
  have iS := integrable_gauss_mul_lift S c hr zero_le_one
    (φ := gaussKernel r) (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) E.integrable_rellichStress_μcell
  have hR := E.gauss_rellich c hr
  have hsplit : ∫ x : Phys, gaussKernel r x *
      S.lift (fun y => E.rellichKinetic y + 2 * E.rellichStress y) (c + x) =
      (∫ x : Phys, gaussKernel r x * S.lift E.rellichKinetic (c + x)) +
        2 * ∫ x : Phys, gaussKernel r x * S.lift E.rellichStress (c + x) := by
    rw [← integral_const_mul, ← integral_add iT (iS.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Lattice.lift]
    ring
  rw [hsplit] at hR
  have h := congrArg (fun z : ℝ => (r ^ 2 / M₀) * z) hR
  have hre : (r ^ 2 / M₀) * (M₀ * frequency (fun s => (E.gaussMass c s).toReal) r / r ^ 2) =
      frequency (fun s => (E.gaussMass c s).toReal) r := by
    field_simp [hr.ne', hm.ne']
  change (r ^ 2 / M₀) * (_ + 2 * _) =
    (r ^ 2 / M₀) * (M₀ * frequency (fun s => (E.gaussMass c s).toReal) r / r ^ 2) at h
  rw [hre, mul_add] at h
  rw [show (r ^ 2 / M₀) * (2 * ∫ x : Phys, gaussKernel r x * S.lift E.rellichStress (c + x)) =
    (2 * r ^ 2 / M₀) * ∫ x : Phys, gaussKernel r x * S.lift E.rellichStress (c + x) by ring] at h
  linarith only [h]

end ThermalCrystals.Ground
