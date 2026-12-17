import ThermalCrystals.Ground.MomentumBalanceProduct
import ThermalCrystals.Ground.ColumnRellich
import ThermalCrystals.Ground.GaussianGreen
import ThermalCrystals.Ground.EmptyShellColumn
import ThermalCrystals.SharedWardPairHardy
import ThermalCrystals.ApproxFejer

/-!
# The momentum balance (MB)

* `GroundCell.rellichTensor E a b`: the stress tensor `τ_ab = Re⟨∂_a F, ∂_b F⟩` of the tagged
  column.
* `momentum_balance_coeff` proves (MB) in Fourier coefficients of
  the supercell: `g_a = ∂_a(T/2 + S) - ∂_b τ_ab`, with `g_a` the force density in direction
  `e_a`. Integrability of every term on the cell: `GroundCell.momentumBalance_integrable_force`,
  `GroundCell.momentumBalance_integrable_kinetic`, `GroundCell.momentumBalance_integrable_stress`,
  `GroundCell.momentumBalance_integrable_tensor`.
* `momentum_balance` proves (MB) against a smooth
  compactly supported vector field `φ` on the lift about any centre `c`,
  `∫ φ·g = -∫ (div φ)(T/2 + S) + ∫ ∂_b φ_a τ_ab`. Integrability of the three integrands:
  `GroundCell.momentumBalance_integrable_forceTest`,
  `GroundCell.momentumBalance_integrable_divTest`,
  `GroundCell.momentumBalance_integrable_tensorTest`.

Route. On each level `ψ_k` the singular product rule
(`GroundCell.momentumBalance_level_product`, `MomentumBalanceProduct.lean`) identifies the
Ward integrand of the conducting-Ewald Coulomb energy with minus the tag force expectation, and
the weak Ward stress identity (`GibbsCell.weak_ward_stress`) evaluates the same integrand through
the kinetic stress. Summing the finitely many weighted levels, the tag force expectation is the
Fourier coefficient of `g_a` (Fubini over the tagged column, `force_mode`), the stress is that of
`τ_ab` (`tensor_mode`, with `WardPilot.first = hardySectorGradient`), and the kinetic cross term is
that of the column density, which the Rellich identity (`GroundCell.rellich_mode`) turns into
`T/2 + S`. The test-field form follows from the Fourier representation of a periodic lift against
a Gaussian-dominated weight (`integral_gauss_lift_eq_tsum`), the integration by parts
`liftCoeff (∂_b ψ) = i p_b liftCoeff ψ`, and the decay `|liftCoeff ψ (n)| ≲ (1 + |p_n|²)⁻²` of the
lift coefficients of a test function.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate

namespace ThermalCrystals.Ground

open SharedWard PhysicalBoundary

open private tagForceApply measurable_tagForceApply tagForce_apply_eq tagForce_eNorm_mul_le
  from ThermalCrystals.Ground.TagForce
open private GroundCell.integral_mode_levelColumn GroundCell.integrable_mode_levelColumn
  GroundCell.summable_weighted measurePreserving_sliceEquiv sliceEquiv sliceEquiv_apply
  integrable_inner_of_memLp from ThermalCrystals.Ground.ColumnRellich
open private ae_off_coincidence from ThermalCrystals.Ground.MomentumBalanceProduct
open private summable_inv_norm_sq_sq from ThermalCrystals.ApproxFejer

variable {Λ : Lattice}

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The stress tensor `τ_ab = Re⟨∂_a F, ∂_b F⟩`. -/
def GroundCell.rellichTensor (E : GroundCell M l hl) (a b : Fin 3) (x : Cell) : ℝ :=
  (inner ℂ (E.columnGrad a x) (E.columnGrad b x)).re

end Cell

/-! ## Integrability on the cell -/

section Integrability

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem integrable_μcell_of_cellMeasure {S : Lattice} {f : Cell → ℝ}
    (hf : Integrable f (cellMeasure S)) : Integrable f μcell := by
  rw [cellMeasure, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.2 (vol_pos _))
    ENNReal.ofReal_ne_top] at hf
  exact hf

/-- The force density `g_a` is integrable on the cell. -/
theorem GroundCell.momentumBalance_integrable_force (E : GroundCell M l hl) (a : Fin 3) :
    Integrable (fun θ => E.forceDensity (EuclideanSpace.single a (1 : ℝ)) θ) μcell :=
  integrable_μcell_of_cellMeasure (E.integrable_forceDensity _)

/-- The tag kinetic density `T` is integrable on the cell. -/
theorem GroundCell.momentumBalance_integrable_kinetic (E : GroundCell M l hl) :
    Integrable E.rellichKinetic μcell :=
  E.integrable_rellichKinetic_μcell

/-- The stress density `S` is integrable on the cell. -/
theorem GroundCell.momentumBalance_integrable_stress (E : GroundCell M l hl) :
    Integrable E.rellichStress μcell :=
  E.integrable_rellichStress_μcell

private theorem integrable_rellichTensor_cell (E : GroundCell M l hl) (a b : Fin 3) :
    Integrable (E.rellichTensor a b) (cellMeasure (Λ.supercell l hl)) :=
  (integrable_inner_of_memLp (E.columnGrad_memLp a) (E.columnGrad_memLp b)).re

/-- The stress tensor `τ_ab` is integrable on the cell. -/
theorem GroundCell.momentumBalance_integrable_tensor (E : GroundCell M l hl) (a b : Fin 3) :
    Integrable (E.rellichTensor a b) μcell :=
  integrable_μcell_of_cellMeasure (integrable_rellichTensor_cell E a b)

end Integrability

/-! ## Fourier modes of the densities as weighted level sums -/

section Modes

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "SC" => Λ.supercell l hl
local notation "NN" => M.q * l ^ 3
local notation "hNN" => particles_succ M hl
local notation "tg" => tagSlot (particles_succ M hl)
local notation "sp" => spectators M l

/-- The tag force expectation on one level against a mode of the tag position. -/
private def levelForce (E : GroundCell M l hl) (e : Fin 3) (m : Fin 3 → ℤ) (k : ℕ) : ℂ :=
  ∫ c, ((E.tagForce (c (tagSlot (particles_succ M hl))).1
      (fun j => c (Fin.cast (particles_succ M hl).symm j.succ)) (EuclideanSpace.single e 1) : ℝ) :
        ℂ) * tagMode (tagSlot (particles_succ M hl)) m c * (conj (E.cell.ψ k c) * E.cell.ψ k c)
    ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)

/-- On one level, the tag force expectation is the kinetic stress side of the weak Ward
identity: the singular product rule and `GibbsCell.weak_ward_stress` evaluate the same Coulomb
Ward integrand. -/
private theorem levelForce_eq (E : GroundCell M l hl) (e : Fin 3) (m : Fin 3 → ℤ) (k : ℕ) :
    levelForce E e m k =
      ∑ b : Fin 3, Complex.I * ((Λ.supercell l hl).momentum 0 m b : ℂ) *
          tagStress (Λ.supercell l hl) (tagSlot (particles_succ M hl)) m (E.cell.ψ k) e b +
        Complex.I * ((Λ.supercell l hl).momentum 0 m e : ℂ) * ((Λ.supercell l hl).kin 0 m : ℂ) / 2 *
          tagCross (Λ.supercell l hl) (tagSlot (particles_succ M hl)) m (E.cell.ψ k) (E.cell.ψ k) := by
  obtain ⟨-, h1⟩ := E.momentumBalance_level_product k e m
  have h2 := E.cell.weak_ward_stress k (tagSlot (particles_succ M hl)) e m
  have h3 : -levelForce E e m k = _ := h1.symm.trans h2
  rw [← neg_neg (levelForce E e m k), h3]
  simp only [Fin.sum_univ_three]
  ring

/-- The weighted level sums are finite sums. -/
private theorem tsum_weighted (E : GroundCell M l hl) (g : ℕ → ℂ) :
    ∑' k, ((E.weight k * (M.q * l ^ 3 : ℕ) : ℝ) : ℂ) * g k =
      ∑ k ∈ E.weighted_finite.toFinset, ((E.weight k * (M.q * l ^ 3 : ℕ) : ℝ) : ℂ) * g k :=
  tsum_eq_sum fun k hk => by
    have hw : E.weight k = 0 := by simpa using hk
    simp [hw]

/-- The rest of a tagged configuration. -/
private theorem tagJoin_rest {N n : ℕ} (hN : N = n + 1)
    (p : (Cell × Fin 2) × (Fin n → Cell × Fin 2)) :
    (fun j => tagJoin hN p (Fin.cast hN.symm j.succ)) = p.2 := by
  have h := (tagJoin hN).symm_apply_apply p
  rw [tagJoin_symm_apply] at h
  exact congrArg Prod.snd h

/-- **Fourier modes of the force density.** A mode of the tag position against `g_e` is the
weighted sum over levels of the tag force expectations: Fubini over the tagged column. -/
private theorem force_mode (E : GroundCell M l hl) (e : Fin 3) (m : Fin 3 → ℤ) :
    ∫ θ, UnitAddTorus.mFourier m θ * ((E.forceDensity (EuclideanSpace.single e 1) θ : ℝ) : ℂ)
        ∂cellMeasure (Λ.supercell l hl) =
      ∑' k, ((E.weight k * (M.q * l ^ 3 : ℕ) : ℝ) : ℂ) * levelForce E e m k := by
  obtain ⟨A, hAe⟩ : ∃ A : Cell → (Fin sp → Cell × Fin 2) → ℝ,
      A = tagForceApply E (EuclideanSpace.single e 1) := ⟨_, rfl⟩
  have hA : Measurable (Function.uncurry A) := hAe ▸ measurable_tagForceApply E _
  let G : Cell × ColumnIndex sp → ℂ := fun x => UnitAddTorus.mFourier m x.1 *
    ((A x.1 x.2.2.2 * ‖E.columnFun x.1 x.2‖ ^ 2 : ℝ) : ℂ)
  have hAm : Measurable fun x : Cell × ColumnIndex sp => A x.1 x.2.2.2 :=
    hA.comp (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hGm : Measurable G :=
    ((UnitAddTorus.mFourier m).continuous.measurable.comp measurable_fst).mul
      (Complex.measurable_ofReal.comp
        (hAm.mul (E.columnFun_stronglyMeasurable.measurable.norm.pow_const 2)))
  -- the force density as a column integral of the explicit derivative sum
  have hfd : ∀ᵐ z ∂cellMeasure SC, ∀ p, (∀ k, (p.2.2 k).1 ≠ z) →
      (E.column z) p = E.columnFun z p →
      E.tagForce z p.2.2 (EuclideanSpace.single e 1) * ‖E.column z p‖ ^ 2 = A z p.2.2 * ‖E.columnFun z p‖ ^ 2 := by
    filter_upwards [tagForce_ae_nucleusCell_ne M l hl] with z hn p hq hp
    rw [tagForce_apply_eq E hq hn, hp, hAe]
  have hGi : Integrable G ((cellMeasure SC).prod (columnMeasure SC sp)) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hGm.eNorm.aemeasurable]
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (eNorm_lt_top : ‖(EuclideanSpace.single e 1 : Phys)‖ₑ < ⊤)
      E.lintegral_forceBound_lt_top)
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [E.ae_column_eq_columnFun, hfd] with z hcol hz
    rw [GroundCell.forceBound, ← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hcol, tagForce_ae_spectator_ne SC sp z] with p hp hq
    have hnorm : ‖G (z, p)‖ₑ = ‖E.tagForce z p.2.2 (EuclideanSpace.single e 1) * ‖E.column z p‖ ^ 2‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      congr 1
      simp only [G]
      rw [norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real, hz p hq hp]
    rw [hnorm]
    exact tagForce_eNorm_mul_le _ _ _
  have hL : ∀ᵐ θ ∂cellMeasure SC, UnitAddTorus.mFourier m θ *
      ((E.forceDensity (EuclideanSpace.single e 1) θ : ℝ) : ℂ) =
      ∫ p, G (θ, p) ∂columnMeasure SC sp := by
    filter_upwards [E.ae_column_eq_columnFun, hfd] with z hcol hz
    have hf : E.forceDensity (EuclideanSpace.single e 1) z =
        ∫ p, A z p.2.2 * ‖E.columnFun z p‖ ^ 2 ∂columnMeasure SC sp := by
      refine integral_congr_ae ?_
      filter_upwards [hcol, tagForce_ae_spectator_ne SC sp z] with p hp hq
      exact hz p hq hp
    rw [hf, ← integral_complex_ofReal, ← integral_const_mul]
  rw [integral_congr_ae hL, ← integral_prod _ hGi, integral_prod_symm _ hGi]
  have hG2 := hGi.integral_prod_right
  rw [columnMeasure, integral_prod _ hG2, integral_countable hG2.integral_prod_left]
  refine tsum_congr fun k => ?_
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  -- one level: the slice equivalence onto `N`-electron configurations
  let Q : SectorConfig NN → ℂ := fun c => UnitAddTorus.mFourier m (c tg).1 *
    ((A (c tg).1 (fun j => c (Fin.cast (particles_succ M hl).symm j.succ)) * ‖E.cell.ψ k c‖ ^ 2 : ℝ) : ℂ)
  have hW : ((Real.sqrt (E.weight k * (M.q * l ^ 3 : ℕ)) : ℝ) ^ 2) =
      E.weight k * (M.q * l ^ 3 : ℕ) :=
    Real.sq_sqrt (mul_nonneg (E.weight_nonneg _) (Nat.cast_nonneg _))
  have hGQ : ∀ q : Cell × (Fin 2 × (Fin sp → Cell × Fin 2)),
      G (q.1, (k, q.2)) = ((E.weight k * (M.q * l ^ 3 : ℕ) : ℝ) : ℂ) * Q (sliceEquiv hNN q) := by
    intro q
    simp only [G, Q, sliceEquiv_apply, tagJoin_tagSlot, tagJoin_rest, GroundCell.columnFun]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, hW]
    push_cast
    ring
  have hQae : Q =ᵐ[fermionConfigMeasure SC NN] fun c =>
      ((E.tagForce (c tg).1 (fun j => c (Fin.cast (particles_succ M hl).symm j.succ)) (EuclideanSpace.single e 1) :
        ℝ) : ℂ) * tagMode tg m c *
        (conj (E.cell.ψ k c) * E.cell.ψ k c) := by
    filter_upwards [ae_off_coincidence M l hl] with c hc
    simp only [Q]
    rw [tagForce_apply_eq E hc.1 hc.2 (EuclideanSpace.single e 1), Complex.conj_mul', tagMode, hAe]
    push_cast
    ring
  obtain ⟨hint, -⟩ := E.momentumBalance_level_product k e m
  have hQi : Integrable Q (fermionConfigMeasure SC NN) := hint.congr hQae.symm
  have hmp := measurePreserving_sliceEquiv hNN SC
  have hQs : Integrable (fun q => G (q.1, (k, q.2)))
      ((cellMeasure SC).prod ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure SC sp))) := by
    have h := (hmp.integrable_comp_emb (sliceEquiv hNN).measurableEmbedding).2 hQi
    exact (h.const_mul ((E.weight k * (M.q * l ^ 3 : ℕ) : ℝ) : ℂ)).congr
      (ae_of_all _ fun q => (hGQ q).symm)
  rw [← integral_prod_symm _ hQs]
  simp_rw [hGQ]
  rw [integral_const_mul, hmp.integral_comp' Q, integral_congr_ae hQae]
  rfl

/-- **Fourier modes of the stress tensor.** -/
private theorem tensor_mode (E : GroundCell M l hl) (a b : Fin 3) (m : Fin 3 → ℤ) :
    ∫ θ, UnitAddTorus.mFourier m θ * ((E.rellichTensor a b θ : ℝ) : ℂ)
        ∂cellMeasure (Λ.supercell l hl) =
      ∑' k, ((E.weight k * (M.q * l ^ 3 : ℕ) : ℝ) : ℂ) *
        tagStress (Λ.supercell l hl) (tagSlot (particles_succ M hl)) m (E.cell.ψ k) a b := by
  let D : Fin 3 → ℕ → SpaceSpinL2 SC NN :=
    fun a k => hardySectorGradient SC (E.cell.ψ k) tg a
  have hgrad (a : Fin 3) : E.columnGrad a = E.levelColumn (D a) := rfl
  have hpt : ∀ θ, UnitAddTorus.mFourier m θ * ((E.rellichTensor a b θ : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (UnitAddTorus.mFourier m θ *
          inner ℂ (E.levelColumn (D a) θ) (E.levelColumn (D b) θ) +
        UnitAddTorus.mFourier m θ * inner ℂ (E.levelColumn (D b) θ) (E.levelColumn (D a) θ)) := by
    intro θ
    rw [GroundCell.rellichTensor, hgrad, hgrad, Complex.re_eq_add_conj, inner_conj_symm]
    ring
  simp_rw [hpt]
  have hI (h h' : ℕ → SpaceSpinL2 SC NN) :=
    GroundCell.integrable_mode_levelColumn E m h h'
  rw [integral_const_mul, integral_add (hI _ _) (hI _ _),
    GroundCell.integral_mode_levelColumn E m, GroundCell.integral_mode_levelColumn E m,
    tsum_weighted E, tsum_weighted E, tsum_weighted E, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hu := (E.cell.graph k).memH1
  simp only [tagStress, D, hardySectorGradient_eq_first SC _ hu]
  ring

/-- **Fourier modes of the column density.** -/
private theorem density_mode (E : GroundCell M l hl) (m : Fin 3 → ℤ) :
    ∫ θ, UnitAddTorus.mFourier m θ * ((E.rellichDensity θ : ℝ) : ℂ)
        ∂cellMeasure (Λ.supercell l hl) =
      ∑' k, ((E.weight k * (M.q * l ^ 3 : ℕ) : ℝ) : ℂ) *
        tagCross (Λ.supercell l hl) (tagSlot (particles_succ M hl)) m (E.cell.ψ k) (E.cell.ψ k) := by
  have hden : ∀ θ, UnitAddTorus.mFourier m θ * ((E.rellichDensity θ : ℝ) : ℂ) =
      UnitAddTorus.mFourier m θ *
        inner ℂ (E.levelColumn E.cell.ψ θ) (E.levelColumn E.cell.ψ θ) := by
    intro θ
    rw [← E.column_eq_levelColumn, GroundCell.rellichDensity, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp_rw [hden]
  exact GroundCell.integral_mode_levelColumn E m _ _

/-- A cell integral against a mode is the cell volume times a Fourier coefficient. -/
private theorem cell_integral_eq (S : Lattice) (f : Cell → ℂ) (m : Fin 3 → ℤ) :
    ∫ θ, UnitAddTorus.mFourier (-m) θ * f θ ∂cellMeasure S = (S.vol : ℂ) * coeff f m := by
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos S).le,
    Complex.real_smul]
  rfl

end Modes

/-! ## (MB) in Fourier coefficients -/

/-- **(MB) in Fourier coefficients.** On the supercell of the ground eigensystem,
`ĝ_a(m) = i p_a(m) (T/2 + S)^(m) - ∑_b i p_b(m) τ̂_ab(m)`. -/
theorem momentum_balance_coeff :
  ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (a : Fin 3) (m : Fin 3 → ℤ),
    let S := Λ.supercell l hl
    coeff (fun θ => ((E.forceDensity (EuclideanSpace.single a (1 : ℝ)) θ : ℝ) : ℂ)) m =
      Complex.I * ((S.momentum 0 m a : ℝ) : ℂ) *
          coeff (fun θ => ((E.rellichKinetic θ / 2 + E.rellichStress θ : ℝ) : ℂ)) m
        - ∑ b : Fin 3, Complex.I * ((S.momentum 0 m b : ℝ) : ℂ) *
          coeff (fun θ => ((E.rellichTensor a b θ : ℝ) : ℂ)) m := by
  intro Λ M l hl E a m
  dsimp only
  have hv : ((Λ.supercell l hl).vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (vol_pos _).ne'
  have hq : (Λ.supercell l hl).momentum 0 (-m) = -(Λ.supercell l hl).momentum 0 m := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have hF := force_mode E a (-m)
  rw [cell_integral_eq] at hF
  have hT (b : Fin 3) := tensor_mode E a b (-m)
  simp only [cell_integral_eq] at hT
  have hn := density_mode E (-m)
  rw [cell_integral_eq] at hn
  have hR := E.rellich_mode (-m)
  rw [cell_integral_eq, cell_integral_eq] at hR
  have hU : coeff (fun θ => ((E.rellichKinetic θ / 2 + E.rellichStress θ : ℝ) : ℂ)) m =
      (1 / 2 : ℂ) * coeff (fun θ => ((E.rellichKinetic θ + 2 * E.rellichStress θ : ℝ) : ℂ)) m := by
    unfold coeff
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    push_cast
    ring
  have hsum : ∑' k, ((E.weight k * (M.q * l ^ 3 : ℕ) : ℝ) : ℂ) * levelForce E a (-m) k =
      ∑ b : Fin 3, Complex.I * ((Λ.supercell l hl).momentum 0 (-m) b : ℂ) *
          ∑' k, ((E.weight k * (M.q * l ^ 3 : ℕ) : ℝ) : ℂ) *
            tagStress (Λ.supercell l hl) (tagSlot (particles_succ M hl)) (-m) (E.cell.ψ k) a b +
        Complex.I * ((Λ.supercell l hl).momentum 0 (-m) a : ℂ) * ((Λ.supercell l hl).kin 0 (-m) : ℂ) / 2 *
          ∑' k, ((E.weight k * (M.q * l ^ 3 : ℕ) : ℝ) : ℂ) *
            tagCross (Λ.supercell l hl) (tagSlot (particles_succ M hl)) (-m) (E.cell.ψ k) (E.cell.ψ k) := by
    simp only [tsum_weighted E, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [levelForce_eq]
    simp only [Fin.sum_univ_three]
    ring
  rw [← hF, ← hn] at hsum
  simp only [← hT] at hsum
  apply mul_left_cancel₀ hv
  rw [hsum, hU]
  simp only [hq, Pi.neg_apply, Complex.ofReal_neg, Fin.sum_univ_three]
  linear_combination (-(Complex.I * ((Λ.supercell l hl).momentum 0 m a : ℂ)) / 2) * hR

/-! ## Lift coefficients of test functions -/

section TestFunctions

/-- The derivative `∂_i ψ` of a function on physical space. -/
private def dir (i : Fin 3) (ψ : Phys → ℝ) : Phys → ℝ :=
  fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)

private theorem dir_smooth {ψ : Phys → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 3) :
    ContDiff ℝ ∞ (dir i ψ) :=
  (contDiff_infty_iff_fderiv.mp hψ).2.clm_apply contDiff_const

private theorem dir_support {ψ : Phys → ℝ} (hc : HasCompactSupport ψ) (i : Fin 3) :
    HasCompactSupport (dir i ψ) :=
  hc.fderiv_apply ℝ _

/-- Integration by parts against a lifted mode: `liftCoeff (∂_i ψ) = i p_i liftCoeff ψ`. -/
private theorem liftCoeff_dir (L : Lattice) {ψ : Phys → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (i : Fin 3) (n : Fin 3 → ℤ) :
    liftCoeff L (fun y => ((dir i ψ y : ℝ) : ℂ)) n =
      Complex.I * (L.momentum 0 n i : ℂ) * liftCoeff L (fun y => (ψ y : ℂ)) n := by
  let e : Phys → ℂ := L.lift (fun θ => UnitAddTorus.mFourier (-n) θ)
  let v : Phys := EuclideanSpace.single i 1
  let Ψ : Phys → ℂ := fun y => (ψ y : ℂ)
  have he : ContDiff ℝ ∞ e := Uniqueness.contDiff_lift_mFourier L (-n)
  have hΨ : ContDiff ℝ ∞ Ψ := Complex.ofRealCLM.contDiff.comp hψ
  have hΨc : HasCompactSupport Ψ := hc.comp_left Complex.ofReal_zero
  have hdΨ (x : Phys) : fderiv ℝ Ψ x v = ((dir i ψ x : ℝ) : ℂ) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp x ((hψ.differentiable (by simp) x).hasFDerivAt)
    rw [show Ψ = Complex.ofRealCLM ∘ ψ from rfl, h.fderiv]
    rfl
  have hdm (x : Phys) : fderiv ℝ e x v = -(Complex.I * (L.momentum 0 n i : ℂ)) * e x := by
    rw [show fderiv ℝ e x v = _ from Uniqueness.fderiv_lift_mFourier L (-n) x i]
    have hneg : L.momentum 0 (-n) i = -L.momentum 0 n i := by
      simp only [Lattice.momentum, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Pi.neg_apply, Int.cast_neg, Pi.zero_apply, add_zero, mul_neg, Finset.sum_neg_distrib]
    rw [hneg, Complex.ofReal_neg, mul_neg]
  have hint1 : Integrable (fun x => fderiv ℝ e x v * Ψ x) :=
    (((he.continuous_fderiv (by simp)).clm_apply continuous_const).mul hΨ.continuous
      ).integrable_of_hasCompactSupport hΨc.mul_left
  have hint2 : Integrable (fun x => e x * fderiv ℝ Ψ x v) :=
    (he.continuous.mul ((hΨ.continuous_fderiv (by simp)).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport (hΨc.fderiv_apply ℝ v).mul_left
  have hint3 : Integrable (fun x => e x * Ψ x) :=
    (he.continuous.mul hΨ.continuous).integrable_of_hasCompactSupport hΨc.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    hint1 hint2 hint3 (fun x _ => he.differentiable (by simp) x)
    (fun x _ => hΨ.differentiable (by simp) x)
  unfold liftCoeff
  calc ∫ y, ((dir i ψ y : ℝ) : ℂ) * e y = ∫ y, e y * fderiv ℝ Ψ y v :=
        integral_congr_ae (ae_of_all _ fun y => by simp only [hdΨ]; ring)
    _ = -∫ x, fderiv ℝ e x v * Ψ x := hibp
    _ = Complex.I * (L.momentum 0 n i : ℂ) * ∫ y, Ψ y * e y := by
        rw [← integral_const_mul, ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hdm]
        ring

/-- `‖liftCoeff L f n‖ ≤ ∫ ‖f‖`. -/
private theorem norm_liftCoeff_le (L : Lattice) (f : Phys → ℂ) (n : Fin 3 → ℤ) :
    ‖liftCoeff L f n‖ ≤ ∫ y, ‖f y‖ := by
  unfold liftCoeff
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change ‖f y * UnitAddTorus.mFourier (-n) (L.lift id y)‖ = ‖f y‖
  rw [norm_mul, norm_mFourier_apply, mul_one]

private theorem liftCoeff_dir4 (L : Lattice) {ψ : Phys → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (i : Fin 3) (n : Fin 3 → ℤ) :
    liftCoeff L (fun y => ((dir i (dir i (dir i (dir i ψ))) y : ℝ) : ℂ)) n =
      ((L.momentum 0 n i ^ 4 : ℝ) : ℂ) * liftCoeff L (fun y => (ψ y : ℂ)) n := by
  have h1 := dir_smooth hψ i
  have h2 := dir_smooth h1 i
  have h3 := dir_smooth h2 i
  have c1 := dir_support hc i
  have c2 := dir_support c1 i
  have c3 := dir_support c2 i
  rw [liftCoeff_dir L h3 c3, liftCoeff_dir L h2 c2, liftCoeff_dir L h1 c1, liftCoeff_dir L hψ hc]
  have hI : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  push_cast
  linear_combination ((L.momentum 0 n i : ℂ) ^ 4 * liftCoeff L (fun y => (ψ y : ℂ)) n) * hI

/-- **Decay of the lift coefficients of a test function.** For a smooth compactly supported `ψ`,
`(1 + |p_n|²)² |liftCoeff ψ (n)|` is bounded, so the lift coefficients are absolutely
summable. -/
private theorem summable_liftCoeff_test (L : Lattice) {ψ : Phys → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    Summable fun n => ‖liftCoeff L (fun y => (ψ y : ℂ)) n‖ := by
  set K0 := ∫ y, ‖((ψ y : ℝ) : ℂ)‖
  set K4 : Fin 3 → ℝ := fun i => ∫ y, ‖((dir i (dir i (dir i (dir i ψ))) y : ℝ) : ℂ)‖
  set C0 := (∑ i : Fin 3, ∑ j : Fin 3, (L.A j i) ^ 2) / (4 * Real.pi ^ 2) with hC0def
  have hC0 : 0 ≤ C0 := by positivity
  set K := 2 * K0 + 6 * ∑ i, K4 i
  refine (summable_inv_norm_sq_sq.mul_left (K * (C0 + 1) ^ 2)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  have hS := sum_sq_le_modeMomentum L n
  rw [← hC0def] at hS
  set X := ‖liftCoeff L (fun y => (ψ y : ℂ)) n‖
  have hX : 0 ≤ X := norm_nonneg _
  have h0 : X ≤ K0 := norm_liftCoeff_le L _ n
  have h4 (i : Fin 3) : L.momentum 0 n i ^ 4 * X ≤ K4 i := by
    have h := norm_liftCoeff_le L (fun y => ((dir i (dir i (dir i (dir i ψ))) y : ℝ) : ℂ)) n
    rw [liftCoeff_dir4 L hψ hc i n, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at h
    exact h
  have hmm : ‖modeMomentum L n‖ ^ 2 = ∑ i, L.momentum 0 n i ^ 2 := by
    rw [norm_modeMomentum_sq]
    simp only [Lattice.lapSymbol, Lattice.kin]
    ring
  rw [hmm] at hS
  set P := ∑ i, L.momentum 0 n i ^ 2 with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hP4 : P ^ 2 ≤ 3 * ∑ i, L.momentum 0 n i ^ 4 := by
    simp only [hPdef, Fin.sum_univ_three]
    nlinarith [sq_nonneg (L.momentum 0 n 0 ^ 2 - L.momentum 0 n 1 ^ 2),
      sq_nonneg (L.momentum 0 n 1 ^ 2 - L.momentum 0 n 2 ^ 2),
      sq_nonneg (L.momentum 0 n 0 ^ 2 - L.momentum 0 n 2 ^ 2)]
  have hs : (∑ i, L.momentum 0 n i ^ 4) * X ≤ ∑ i, K4 i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => h4 i
  have hmain : (1 + P) ^ 2 * X ≤ K := by
    calc (1 + P) ^ 2 * X ≤ (2 + 2 * P ^ 2) * X := by
          gcongr
          nlinarith [sq_nonneg (1 - P)]
      _ ≤ (2 + 6 * ∑ i, L.momentum 0 n i ^ 4) * X :=
          mul_le_mul_of_nonneg_right (by linarith) hX
      _ = 2 * X + 6 * ((∑ i, L.momentum 0 n i ^ 4) * X) := by ring
      _ ≤ K := by
          simp only [K]
          linarith
  have hN2 : 0 < 1 + ∑ i : Fin 3, (n i : ℝ) ^ 2 := by positivity
  have hN2le : 1 + ∑ i : Fin 3, (n i : ℝ) ^ 2 ≤ (C0 + 1) * (1 + P) := by
    have e : (C0 + 1) * (1 + P) = 1 + C0 * P + (C0 + P) := by ring
    rw [e]
    linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc X * (1 + ∑ i : Fin 3, (n i : ℝ) ^ 2) ^ 2 ≤ X * ((C0 + 1) * (1 + P)) ^ 2 := by
        gcongr
    _ = (C0 + 1) ^ 2 * ((1 + P) ^ 2 * X) := by ring
    _ ≤ (C0 + 1) ^ 2 * K := by gcongr
    _ = K * (C0 + 1) ^ 2 := by ring

/-- Lift coefficients of a translate. -/
private theorem liftCoeff_shift_eq (L : Lattice) (c : Phys) (ψ : Phys → ℝ) (n : Fin 3 → ℤ) :
    liftCoeff L (fun y => (ψ (y - c) : ℂ)) n =
      Complex.exp (-Complex.I * (⟪modeMomentum L n, c⟫_ℝ : ℂ)) *
        liftCoeff L (fun y => (ψ y : ℂ)) n := by
  have h0 := liftCoeff_shift L 0 ψ n
  simp only [sub_zero, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul] at h0
  rw [liftCoeff_shift L c ψ n, h0]

private theorem norm_phase (z : ℝ) : ‖Complex.exp (-Complex.I * (z : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private theorem summable_liftCoeff_shift (L : Lattice) (c : Phys) {ψ : Phys → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Summable fun n => ‖liftCoeff L (fun y => (ψ (y - c) : ℂ)) n‖ :=
  (summable_liftCoeff_test L hψ hc).congr fun n => by
    rw [liftCoeff_shift_eq, norm_mul, norm_phase, one_mul]

private theorem liftCoeff_shift_dir (L : Lattice) (c : Phys) {ψ : Phys → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (i : Fin 3) (n : Fin 3 → ℤ) :
    liftCoeff L (fun y => ((dir i ψ (y - c) : ℝ) : ℂ)) n =
      Complex.I * (L.momentum 0 n i : ℂ) * liftCoeff L (fun y => (ψ (y - c) : ℂ)) n := by
  rw [liftCoeff_shift_eq L c (dir i ψ), liftCoeff_shift_eq L c ψ, liftCoeff_dir L hψ hc]
  ring

private theorem norm_coeff_le (f : Cell → ℂ) (m : Fin 3 → ℤ) :
    ‖coeff f m‖ ≤ ∫ θ, ‖f θ‖ ∂μcell := by
  unfold coeff
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [norm_mul, norm_mFourier_apply, one_mul]

private theorem summable_lift_mul (L : Lattice) (c : Phys) {ψ : Phys → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (h : Cell → ℝ) :
    Summable fun n => liftCoeff L (fun y => (ψ (y - c) : ℂ)) n * coeff (fun θ => (h θ : ℂ)) (-n) :=
  Summable.of_norm_bounded
    ((summable_liftCoeff_shift L c hψ hc).mul_right (∫ θ, ‖(h θ : ℂ)‖ ∂μcell)) fun n => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_coeff_le _ _) (norm_nonneg _)

/-- A compactly supported continuous function is dominated by a Gaussian. -/
private theorem test_gauss_bound {ψ : Phys → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ B, 0 ≤ B ∧ ∀ x, ‖(ψ x : ℂ)‖ ≤ B * gaussKernel 1 x := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max C 0 * Real.exp (R ^ 2 / 2), by positivity, fun x => ?_⟩
  rw [Complex.norm_real]
  by_cases hx : x ∈ tsupport ψ
  · have hxR : ‖x‖ ≤ R := by simpa using hR hx
    have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
    have h1 : 1 ≤ Real.exp (R ^ 2 / 2) * gaussKernel 1 x := by
      rw [gaussKernel, ← Real.exp_add]
      exact Real.one_le_exp (by rw [one_pow, mul_one]; linarith)
    calc ‖ψ x‖ ≤ max C 0 := (hC x).trans (le_max_left _ _)
      _ ≤ max C 0 * (Real.exp (R ^ 2 / 2) * gaussKernel 1 x) :=
        le_mul_of_one_le_right (le_max_right _ _) h1
      _ = _ := by ring
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact mul_nonneg (by positivity) (gaussKernel_pos 1 x).le

/-- **A test function against a periodic lift.** For a smooth compactly supported `ψ` and an
integrable cell function `h`, `x ↦ ψ(x) h(c + x)` is integrable and
`∫ ψ(x) h(c + x) dx = ∑ₙ liftCoeff ψ(· - c) (n) ĥ(-n)`. -/
private theorem test_lift (L : Lattice) (c : Phys) {ψ : Phys → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {h : Cell → ℝ} (hh : Integrable h μcell) :
    Integrable (fun x => ψ x * h (greenProjection L (c + x))) ∧
      ((∫ x, ψ x * h (greenProjection L (c + x)) : ℝ) : ℂ) =
        ∑' n, liftCoeff L (fun y => (ψ (y - c) : ℂ)) n * coeff (fun θ => (h θ : ℂ)) (-n) := by
  obtain ⟨B, hB, hb⟩ := test_gauss_bound hψ.continuous hc
  have hm : AEStronglyMeasurable (fun y : Phys => (ψ (y - c) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp
      (hψ.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hb' : ∀ y, ‖(ψ (y - c) : ℂ)‖ ≤ B * gaussKernel 1 (y - c) := fun y => hb (y - c)
  have hhC : Integrable (fun θ => (h θ : ℂ)) μcell := hh.ofReal
  have hI := integrable_gauss_lift L c one_pos hB hm hb' hhC
  have hE := integral_gauss_lift_eq_tsum L c one_pos hB hm hb'
    (summable_liftCoeff_shift L c hψ hc) hhC
  have hT : (fun x => ((ψ x * h (greenProjection L (c + x)) : ℝ) : ℂ)) =
      fun x => (fun y => (ψ (y - c) : ℂ) * L.lift (fun θ => (h θ : ℂ)) y) (c + x) := by
    funext x
    simp only [add_sub_cancel_left, Complex.ofReal_mul]
    rfl
  have hIx : Integrable (fun x => ((ψ x * h (greenProjection L (c + x)) : ℝ) : ℂ)) := by
    rw [hT]
    exact hI.comp_add_left c
  refine ⟨?_, ?_⟩
  · exact hIx.re.congr (ae_of_all _ fun x => by simp)
  · rw [← integral_complex_ofReal, hT]
    exact (integral_add_left_eq_self
      (fun y => (ψ (y - c) : ℂ) * L.lift (fun θ => (h θ : ℂ)) y) c).trans hE

end TestFunctions

/-! ## (MB) against test fields -/

section TestFields

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem component_smooth {φ : Phys → Phys} (hφ : ContDiff ℝ ∞ φ) (a : Fin 3) :
    ContDiff ℝ ∞ (fun x => φ x a) :=
  (EuclideanSpace.proj a : Phys →L[ℝ] ℝ).contDiff.comp hφ

private theorem component_support {φ : Phys → Phys} (hc : HasCompactSupport φ) (a : Fin 3) :
    HasCompactSupport (fun x => φ x a) :=
  hc.comp_left (g := fun v : Phys => v a) (by simp)

private theorem dir_component {φ : Phys → Phys} (hφ : ContDiff ℝ ∞ φ) (a b : Fin 3) (x : Phys) :
    dir b (fun y => φ y a) x = fderiv ℝ φ x (EuclideanSpace.single b 1) a := by
  have h := (EuclideanSpace.proj a : Phys →L[ℝ] ℝ).hasFDerivAt.comp x
    ((hφ.differentiable (by simp) x).hasFDerivAt)
  rw [dir, show (fun y => φ y a) = (EuclideanSpace.proj a : Phys →L[ℝ] ℝ) ∘ φ from rfl, h.fderiv]
  rfl

/-- The force density against a test field is the sum of its components against the
coordinate force densities, at almost every point of the lift. -/
private theorem ae_force_sum (E : GroundCell M l hl) (c : Phys) (φ : Phys → Phys) :
    ∀ᵐ x : Phys, E.forceDensity (φ x) (greenProjection (Λ.supercell l hl) (c + x)) =
      ∑ a : Fin 3, φ x a *
        E.forceDensity (EuclideanSpace.single a 1) (greenProjection (Λ.supercell l hl) (c + x)) := by
  have h0 := ae_greenProjection_of_ae_cellMeasure (Λ.supercell l hl) E.ae_forceDensity_eq_sum
  have h1 := (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.tendsto_ae.eventually h0
  filter_upwards [h1] with x hx
  exact hx (φ x)

private theorem div_test_eq (E : GroundCell M l hl) (c : Phys) {φ : Phys → Phys}
    (hφ : ContDiff ℝ ∞ φ) :
    (fun x => (∑ a, fderiv ℝ φ x (EuclideanSpace.single a (1 : ℝ)) a) *
        (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))) =
      fun x => ∑ a, dir a (fun y => φ y a) x *
        (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) := by
  funext x
  rw [Finset.sum_mul]
  simp only [dir_component hφ]

private theorem tensor_test_eq (E : GroundCell M l hl) (c : Phys) {φ : Phys → Phys}
    (hφ : ContDiff ℝ ∞ φ) :
    (fun x => ∑ a, ∑ b, fderiv ℝ φ x (EuclideanSpace.single b (1 : ℝ)) a *
        E.rellichTensor a b (greenProjection (Λ.supercell l hl) (c + x))) =
      fun x => ∑ a, ∑ b, dir b (fun y => φ y a) x *
        E.rellichTensor a b (greenProjection (Λ.supercell l hl) (c + x)) := by
  funext x
  simp only [dir_component hφ]

private theorem integrable_U (E : GroundCell M l hl) :
    Integrable (fun θ => E.rellichKinetic θ / 2 + E.rellichStress θ) μcell :=
  (E.momentumBalance_integrable_kinetic.div_const 2).add E.momentumBalance_integrable_stress

/-- The force integrand `x ↦ φ(x)·g(c + x)` of the test-field form is integrable. -/
theorem GroundCell.momentumBalance_integrable_forceTest (E : GroundCell M l hl) (c : Phys)
    {φ : Phys → Phys} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable fun x => E.forceDensity (φ x) (greenProjection (Λ.supercell l hl) (c + x)) :=
  (integrable_finsetSum _ fun a _ => (test_lift (Λ.supercell l hl) c (component_smooth hφ a)
    (component_support hc a) (E.momentumBalance_integrable_force a)).1).congr
    ((ae_force_sum E c φ).mono fun _ hx => hx.symm)

/-- The divergence integrand `x ↦ (div φ)(x) (T/2 + S)(c + x)` of the test-field form is
integrable. -/
theorem GroundCell.momentumBalance_integrable_divTest (E : GroundCell M l hl) (c : Phys)
    {φ : Phys → Phys} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable fun x => (∑ a, fderiv ℝ φ x (EuclideanSpace.single a (1 : ℝ)) a) *
      (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) := by
  rw [div_test_eq E c hφ]
  exact integrable_finsetSum _ fun a _ => (test_lift (Λ.supercell l hl) c
    (dir_smooth (component_smooth hφ a) a) (dir_support (component_support hc a) a)
    (integrable_U E)).1

/-- The stress integrand `x ↦ ∂_b φ_a(x) τ_ab(c + x)` of the test-field form is integrable. -/
theorem GroundCell.momentumBalance_integrable_tensorTest (E : GroundCell M l hl) (c : Phys)
    {φ : Phys → Phys} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable fun x => ∑ a, ∑ b, fderiv ℝ φ x (EuclideanSpace.single b (1 : ℝ)) a *
      E.rellichTensor a b (greenProjection (Λ.supercell l hl) (c + x)) := by
  rw [tensor_test_eq E c hφ]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (test_lift (Λ.supercell l hl) c (dir_smooth (component_smooth hφ a) b)
      (dir_support (component_support hc a) b) (E.momentumBalance_integrable_tensor a b)).1

end TestFields

/-- **(MB) against test fields.** For a smooth compactly supported vector field `φ` on
the lift about any centre `c`, `∫ φ·g = -∫ (div φ)(T/2 + S) + ∫ ∂_b φ_a τ_ab`. -/
theorem momentum_balance :
  ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (c : Phys) (φ : Phys → Phys), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let S := Λ.supercell l hl
    let e : Fin 3 → Phys := fun a => EuclideanSpace.single a (1 : ℝ)
    ∫ x, E.forceDensity (φ x) (greenProjection S (c + x)) =
      -(∫ x, (∑ a, fderiv ℝ φ x (e a) a) *
          (E.rellichKinetic (greenProjection S (c + x)) / 2 +
            E.rellichStress (greenProjection S (c + x))))
        + ∫ x, ∑ a, ∑ b, fderiv ℝ φ x (e b) a *
          E.rellichTensor a b (greenProjection S (c + x)) := by
  intro Λ M l hl E c φ hφ hc
  dsimp only
  have hψ (a : Fin 3) := component_smooth hφ a
  have hψc (a : Fin 3) := component_support hc a
  have Tg (a : Fin 3) := test_lift (Λ.supercell l hl) c (hψ a) (hψc a)
    (E.momentumBalance_integrable_force a)
  have TU (a : Fin 3) := test_lift (Λ.supercell l hl) c (dir_smooth (hψ a) a)
    (dir_support (hψc a) a) (integrable_U E)
  have Tτ (a b : Fin 3) := test_lift (Λ.supercell l hl) c (dir_smooth (hψ a) b)
    (dir_support (hψc a) b) (E.momentumBalance_integrable_tensor a b)
  beta_reduce at Tg TU Tτ
  rw [integral_congr_ae (ae_force_sum E c φ), integral_finsetSum _ fun a _ => (Tg a).1,
    div_test_eq E c hφ, integral_finsetSum _ fun a _ => (TU a).1, tensor_test_eq E c hφ,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (Tτ a b).1]
  simp_rw [integral_finsetSum _ fun b _ => (Tτ _ b).1]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum]
  rw [Finset.sum_congr rfl fun a _ => (Tg a).2, Finset.sum_congr rfl fun a _ => (TU a).2,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (Tτ a b).2,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have sU := summable_lift_mul (Λ.supercell l hl) c (dir_smooth (hψ a) a) (dir_support (hψc a) a)
    (fun θ => E.rellichKinetic θ / 2 + E.rellichStress θ)
  have sτ (b : Fin 3) := summable_lift_mul (Λ.supercell l hl) c (dir_smooth (hψ a) b)
    (dir_support (hψc a) b) (E.rellichTensor a b)
  rw [← tsum_neg, ← Summable.tsum_finsetSum fun b _ => sτ b,
    ← sU.neg.tsum_add (summable_sum fun b _ => sτ b)]
  refine tsum_congr fun n => ?_
  have hco := momentum_balance_coeff E a (-n)
  dsimp only at hco
  have hmom : (Λ.supercell l hl).momentum 0 (-n) = -(Λ.supercell l hl).momentum 0 n := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  rw [hco]
  simp only [liftCoeff_shift_dir (Λ.supercell l hl) c (hψ a) (hψc a), hmom, Pi.neg_apply,
    Complex.ofReal_neg, Fin.sum_univ_three]
  ring

end ThermalCrystals.Ground
