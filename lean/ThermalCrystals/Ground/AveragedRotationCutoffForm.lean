module

public import ThermalCrystals.Ground.OneHoleJetRowIMS
public import ThermalCrystals.Ground.CartesianDerivatives
public import ThermalCrystals.Ground.OneHoleJetTailLocalization

/-! # The spectator form of a cut-off column -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Spectator SmoothMultiplier Transport FieldWeightedJets


variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The spectator form of `b * z` is the pairing of `b ^ 2 * z` with the residual of `z` plus half
the squared gradient of `b` integrated against `z`. -/
theorem cutoff_holeForm_eq_residual_ims (E : GroundCell M l hl) (c : Phys)
    {z R : ColumnSpace S n} (hR : IsOneHoleSpectatorResidual E c z R)
    {b : Rep n} (db : FirstDerivatives S b)
    (hSym : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q) :
    let u := columnMult S b z
    let w := columnMult S b u
    SpectatorFormDomain E (reducePosition S c) u ∧
    holeForm E (reducePosition S c) u = (inner ℂ w R).re +
      (1 / 2 : ℝ) * ∑ i, ∑ j, ‖columnMult S (db.d i j) z‖ ^ 2 := by
  intro u w
  have hz : OneHoleFormDomain (reducePosition S c) 0 z :=
    ⟨hR.opDomain.fermion, fun k σ => (hR.opDomain.memH2 k σ).memH1,
      hR.opDomain.kin_summable, ae_of_all _ fun p h => False.elim
        (h (show ∀ i, 2 * (0 : ℝ) ≤ dist (reducePosition S c) (p.2.2 i).1 by
          simp))⟩
  have hu : OneHoleFormDomain (reducePosition S c) 0 u := hz.mult db hSym
  have hw : OneHoleFormDomain (reducePosition S c) 0 w := hu.mult db hSym
  have huForm : SpectatorFormDomain E (reducePosition S c) u :=
    hu.toSpectatorFormDomain E _ _ _
  refine ⟨huForm, ?_⟩
  let V := fun q => jetHoleCoulomb M l hl E.cell.green (reducePosition S c) q - E.groundEnergy
  have hsq : Integrable (fun p : ColumnIndex n => ‖u p‖ ^ 2) (columnMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hVC : Integrable (fun p : ColumnIndex n => V p.2.2 * ‖u p‖ ^ 2) (columnMeasure S n) := by
    refine ((integrable_jetHoleCoulomb_of_formDomain huForm).sub
      (hsq.const_mul E.groundEnergy)).congr (ae_of_all _ fun p => ?_)
    change jetHoleCoulomb M l hl E.cell.green (reducePosition S c) p.2.2 * ‖u p‖ ^ 2 -
      E.groundEnergy * ‖u p‖ ^ 2 = V p.2.2 * ‖u p‖ ^ 2
    simp only [V, sub_mul]
  have hkin := Complex.reCLM.hasSum (oneHoleKineticPair_summable hw hz).hasSum
  have hinner := Complex.reCLM.hasSum (hasSum_inner_columnSlice w R)
  have hVsum := hasSum_integral_columnSlices hVC
  have htest : (oneHoleKineticPair w z).re +
      (∫ p, V p.2.2 * ‖u p‖ ^ 2 ∂columnMeasure S n) = (inner ℂ w R).re := by
    refine (hkin.add hVsum).unique (hinner.congr_fun fun k => ?_)
    simp only [Complex.reCLM_apply, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    let wz := columnSlice w k σ
    let Kz := sectorKinOp S (columnSlice z k σ) (hR.opDomain.memH2 k σ)
    have hVs : Integrable (fun q => V q * ‖u (k, σ, q)‖ ^ 2) (fermionConfigMeasure S n) :=
      integrable_columnSlices hVC k σ
    rw [sectorKin_eq_inner_kinOp S _ _ (hw.memH1 k σ) (hR.opDomain.memH2 k σ)]
    symm
    change (inner ℂ wz (columnSlice R k σ)).re =
      (inner ℂ wz Kz).re + ∫ q, V q * ‖u (k, σ, q)‖ ^ 2 ∂fermionConfigMeasure S n
    rw [L2.inner_def, L2.inner_def, ← RCLike.re_eq_complex_re,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) wz (columnSlice R k σ)),
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) wz Kz),
      ← integral_add (L2.integrable_inner (𝕜 := ℂ) wz Kz).re hVs]
    apply integral_congr_ae
    have h0 := mult_ae S b (columnSlice z k σ)
    have h1 := mult_ae S b (columnSlice u k σ)
    filter_upwards [hR.slice_residual k σ, columnSlice_ae u k σ, h0, h1] with q hr huq ha hb
    rw [← columnSlice_columnMult b z k σ] at ha
    rw [← columnSlice_columnMult b u k σ] at hb
    change (columnSlice u k σ) q = _ at ha
    change wz q = (b q : ℂ) * columnSlice u k σ q at hb
    change columnSlice R k σ q = Kz q + (V q : ℂ) * columnSlice z k σ q at hr
    rw [hr, RCLike.inner_apply, RCLike.inner_apply, add_mul]
    simp only [RCLike.re_eq_complex_re, Complex.add_re]
    congr 1
    rw [← huq, hb, ha, map_mul, map_mul, Complex.conj_ofReal, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      _ = (((V q * (b q) ^ 2 : ℝ) : ℂ) *
          (columnSlice z k σ q * conj (columnSlice z k σ q))).re := by
        push_cast
        ring_nf
      _ = _ := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
  have hnorm : ‖u‖ ^ 2 = ∫ p : ColumnIndex n, ‖u p‖ ^ 2 ∂columnMeasure S n := by
    have h := norm_sq_toLp (Lp.memLp u)
    rwa [Lp.toLp_coeFn] at h
  have hpot : (∫ p : ColumnIndex n, V p.2.2 * ‖u p‖ ^ 2 ∂columnMeasure S n) =
      (∫ p : ColumnIndex n,
        holeCoulomb M l hl E.cell.green (reducePosition S c) p.2.2 * ‖u p‖ ^ 2 ∂columnMeasure S n) -
      E.groundEnergy * ‖u‖ ^ 2 := by
    change (∫ p : ColumnIndex n,
      (jetHoleCoulomb M l hl E.cell.green (reducePosition S c) p.2.2 - E.groundEnergy) *
        ‖u p‖ ^ 2 ∂columnMeasure S n) =
      (∫ p : ColumnIndex n, jetHoleCoulomb M l hl E.cell.green (reducePosition S c) p.2.2 *
        ‖u p‖ ^ 2 ∂columnMeasure S n) - E.groundEnergy * ‖u‖ ^ 2
    simp_rw [sub_mul]
    rw [integral_sub (integrable_jetHoleCoulomb_of_formDomain huForm)
      (hsq.const_mul E.groundEnergy), integral_const_mul, ← hnorm]
  have hims := re_oneHoleKineticPair_cutoff_ims db hSym hz
  rw [re_oneHoleKineticPair hu] at hims
  unfold holeForm
  rw [hims, add_sub_assoc, ← hpot]
  linarith only [htest]

/-- If the cutoff keeps at least half of the squared norm, the spectator form of the normalized
cut-off column is bounded by the residual of the original column and the gradient of the cutoff. -/
theorem cutoff_holeForm_normalized_le (E : GroundCell M l hl) (c : Phys)
    {z R : ColumnSpace S n} (hR : IsOneHoleSpectatorResidual E c z R)
    {b : Rep n} (db : FirstDerivatives S b)
    (hSym : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q)
    (hRange : ∀ q, |b q| ≤ 1)
    (hz : 0 < ‖z‖) (hHalf : ‖z‖ ^ 2 / 2 ≤ ‖columnMult S b z‖ ^ 2) :
    let v := normalizeColumn (columnMult S b z)
    SpectatorFormDomain E (reducePosition S c) v ∧
    holeForm E (reducePosition S c) v ≤
      2 * ‖R‖ / ‖z‖ + (∑ i, ∑ j, ‖columnMult S (db.d i j) z‖ ^ 2) / ‖z‖ ^ 2 := by
  intro v
  let u := columnMult S b z
  let J := ∑ i, ∑ j, ‖columnMult S (db.d i j) z‖ ^ 2
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hu, hEq⟩ := cutoff_holeForm_eq_residual_ims E c hR db hSym
  have hInner : (inner ℂ (columnMult S b u) R).re ≤ ‖z‖ * ‖R‖ :=
    (re_inner_le_norm (𝕜 := ℂ) (columnMult S b u) R).trans
      (mul_le_mul_of_nonneg_right
        ((norm_columnMult_le_of_abs_le hRange u).trans (norm_columnMult_le_of_abs_le hRange z))
        (norm_nonneg R))
  have hUpper : holeForm E (reducePosition S c) u ≤ ‖z‖ * ‖R‖ + J / 2 := by
    change holeForm E (reducePosition S c) u = (inner ℂ (columnMult S b u) R).re + (1 / 2 : ℝ) * J at hEq
    linarith only [hEq, hInner]
  have hzSq : 0 < ‖z‖ ^ 2 := pow_pos hz 2
  have hi : (‖u‖⁻¹) ^ 2 ≤ 2 / ‖z‖ ^ 2 := by
    rw [inv_pow]
    exact (inv_anti₀ (half_pos hzSq) hHalf).trans_eq (by field_simp)
  refine ⟨spectatorFormDomain_normalizeColumn hu, ?_⟩
  change jetHoleForm E (reducePosition S c) (normalizeColumn u) ≤ 2 * ‖R‖ / ‖z‖ + J / ‖z‖ ^ 2
  rw [normalizeColumn, jetHoleForm_smul_real]
  calc
    _ ≤ (‖u‖⁻¹) ^ 2 * (‖z‖ * ‖R‖ + J / 2) :=
      mul_le_mul_of_nonneg_left hUpper (sq_nonneg _)
    _ ≤ (2 / ‖z‖ ^ 2) * (‖z‖ * ‖R‖ + J / 2) :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by field_simp [hz.ne']

end ThermalCrystals.Ground.AveragedRotation
