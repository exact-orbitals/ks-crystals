module

public import ThermalCrystals.Ground.FieldDensityMatrix
public import ThermalCrystals.Ground.OccupationLimit

/-!
# The energy of a field of density matrices

Let `γ(κ)` be density matrices on the fibres of the zone with `Tr (Sκ γ(κ) Sκ) ≤ C`, where `Sκ = 1
- ½ D²`. For `u ∈ L²` the matrix of `Sκ⁻¹ (-½ D² + u) Sκ⁻¹` is square summable, uniformly in `κ`.
So the energy of `γ(κ)` in the potential `u`, integrated over the zone, is the pairing of two `L²`
fields. Consequently a sequence of measurable fields of density matrices with one such bound has a
subsequence whose integrated energies converge, for every potential in `L²`, to the energies of a
measurable field of density matrices with the same bound.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open OperatorLayerMajorization

local notation "Z" => Fin 3 → ℤ
local notation "K" => Fin 3 → ℝ

/-- The matrix of `Sκ⁻¹ (-½ D² + u) Sκ⁻¹`. -/
def weightedEnergyMatrix (L : Lattice) (u : Cell → ℝ) (p : K × (Z × Z)) : ℂ :=
  energyEntry L u p.1 p.2.1 p.2.2 * (symbol L p.1 p.2.1 * symbol L p.1 p.2.2 : ℂ)⁻¹

theorem energyTest_mul_weighted (L : Lattice) (u : Cell → ℝ) (M : FourierField)
    (p : K × (Z × Z)) :
    weightedEnergyMatrix L u p * weighted L M p = energyEntry L u p.1 p.2.1 p.2.2 * M p.2.1 p.2.2 p.1 := by
  have h (a : Z) : (symbol L p.1 a : ℂ) ≠ 0 := by exact_mod_cast (symbol_pos L p.1 a).ne'
  unfold weightedEnergyMatrix weighted
  field_simp [h p.2.1, h p.2.2]

private theorem square_summable_bound {ι : Type*} [DecidableEq ι] {r : ι → ℝ}
    (hr : Summable fun a => r a ^ 2) (U : ℝ) :
    Summable fun q : ι × ι => ((if q.1 = q.2 then r q.1 else 0) + U * (r q.1 * r q.2)) ^ 2 := by
  have h1 : Summable fun q : ι × ι => if q.1 = q.2 then r q.1 ^ 2 else 0 := by
    have hi : Function.Injective fun a : ι => (a, a) := fun a b h => congrArg Prod.fst h
    refine (hi.summable_iff fun q hq => ?_).mp (by simpa [Function.comp_def] using hr)
    exact ite_eq_right fun h => hq ⟨q.1, Prod.ext rfl h⟩
  have h2 := (hr.mul_of_nonneg hr (fun _ => sq_nonneg _) fun _ => sq_nonneg _).mul_left (2 * U ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun q => ?_) ((h1.mul_left 2).add h2)
  split_ifs <;> nlinarith [sq_nonneg (r q.1 - U * (r q.1 * r q.2)), sq_nonneg (U * (r q.1 * r q.2))]

private theorem energyTest_measurable (L : Lattice) (u : Cell → ℝ) (q : Z × Z) :
    AEStronglyMeasurable (fun κ => weightedEnergyMatrix L u (κ, q)) zoneMeasure := by
  have h (a : Z) : AEStronglyMeasurable (fun κ : K => (symbol L κ a : ℂ)) zoneMeasure :=
    (Complex.continuous_ofReal.comp (continuous_symbol L a)).aestronglyMeasurable
  have hk : AEStronglyMeasurable (fun κ : K => (L.kin κ q.1 : ℂ)) zoneMeasure := by
    refine ((h q.1).sub (aestronglyMeasurable_const (b := (1 : ℂ)))).congr (.of_forall fun κ => ?_)
    simp [symbol]
  have he : AEStronglyMeasurable (fun κ => energyEntry L u κ q.1 q.2) zoneMeasure := by
    unfold energyEntry
    split_ifs
    · exact hk.add aestronglyMeasurable_const
    · exact aestronglyMeasurable_const
  exact he.mul ((h q.1).mul (h q.2)).inv₀

private theorem norm_energyTest_le (L : Lattice) (u : Cell → ℝ) {κ : K} (hκ : κ ∈ BZ) (q : Z × Z) :
    ‖weightedEnergyMatrix L u (κ, q)‖ ≤ (if q.1 = q.2 then √(powKinMajorant L 2 q.1) else 0) +
      (∫ x, |u x| ∂μcell) * (√(powKinMajorant L 2 q.1) * √(powKinMajorant L 2 q.2)) := by
  have hs (a : Z) : (symbol L κ a)⁻¹ ≤ √(powKinMajorant L 2 a) :=
    Real.le_sqrt_of_sq_le (symbol_inv_sq_le L hκ a)
  have h0 (a : Z) : 0 < (symbol L κ a)⁻¹ := inv_pos.mpr (symbol_pos L κ a)
  have hn : ‖(symbol L κ q.1 * symbol L κ q.2 : ℂ)⁻¹‖ =
      (symbol L κ q.1)⁻¹ * (symbol L κ q.2)⁻¹ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.norm_real, mul_inv,
      Real.norm_of_nonneg (mul_pos (h0 _) (h0 _)).le]
  have hk : ‖(if q.1 = q.2 then (L.kin κ q.1 : ℂ) else 0)‖ *
      ((symbol L κ q.1)⁻¹ * (symbol L κ q.2)⁻¹) ≤
        if q.1 = q.2 then √(powKinMajorant L 2 q.1) else 0 := by
    split_ifs with h
    · rw [← h, Complex.norm_real, Real.norm_of_nonneg (kin_nonneg L κ _), ← mul_assoc]
      refine (mul_le_of_le_one_left (h0 _).le ?_).trans (hs _)
      rw [← div_eq_mul_inv, div_le_one (symbol_pos L κ _)]
      simp [symbol]
    · simp
  rw [weightedEnergyMatrix, norm_mul, hn]
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add le_rfl
    (norm_potentialEntry_le u _ _))) (mul_pos (h0 _) (h0 _)).le).trans ?_
  rw [add_mul]
  exact add_le_add hk (mul_le_mul_of_nonneg_left
    (mul_le_mul (hs _) (hs _) (h0 _).le (Real.sqrt_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _))

theorem energyTest_memLp (L : Lattice) (u : Cell → ℝ) : MemLp (weightedEnergyMatrix L u) 2 modeMeasure := by
  have hr : Summable fun a => √(powKinMajorant L 2 a) ^ 2 := by
    refine (powKinMajorant_summable L (by norm_num)).congr fun a => (Real.sq_sqrt ?_).symm
    exact (sq_nonneg _).trans (symbol_inv_sq_le L (κ := 0) (by simp [BZ, Set.mem_pi]) a)
  exact modes_memLp (energyTest_measurable L u) (square_summable_bound hr _)
    (zone_ae_mem_BZ.mono fun κ hκ => norm_energyTest_le L u hκ)

/-- **The energy as a pairing.** The energies of the density matrices `γ(κ)` in a potential
`u ∈ L²` are integrable over the zone, and their integral is the pairing of the matrix fields
`Sκ⁻¹ (-½ D² + u) Sκ⁻¹` and `Sκ γ(κ) Sκ`. -/
theorem integral_grandEnergy (L : Lattice) {γ : K → DensityMatrix}
    (hmeas : ∀ a b, AEStronglyMeasurable (occupationField γ a b) zoneMeasure) {C : ℝ}
    (hC : ∀ᵐ κ ∂zoneMeasure, Summable (fun a => symbol L κ a ^ 2 * (γ κ).modeOccupation a) ∧
      (∑' a, symbol L κ a ^ 2 * (γ κ).modeOccupation a) ≤ C)
    {u : Cell → ℝ} (hu : MemLp u 2 μcell) :
    Integrable (fun κ => (γ κ).grandEnergy L u κ 0) zoneMeasure ∧
      ∫ p, weightedEnergyMatrix L u p * weighted L (occupationField γ) p ∂modeMeasure =
        ((∫ κ, (γ κ).grandEnergy L u κ 0 ∂zoneMeasure : ℝ) : ℂ) := by
  have hw := (weighted_memLp L hmeas (C := C) (hC.mono fun κ h =>
    ⟨fun S c => occupationBoundOn_fourierEntry (γ κ) S c, by
      simpa only [occupationField, fourierEntry_diag] using h⟩)).1
  obtain ⟨h1, h2⟩ := integral_modes (F := fun p => weightedEnergyMatrix L u p *
    weighted L (occupationField γ) p) ((energyTest_memLp L u).integrable_mul hw)
  have he : (fun κ => ∑' q, weightedEnergyMatrix L u (κ, q) * weighted L (occupationField γ) (κ, q))
      =ᵐ[zoneMeasure] fun κ => ((γ κ).grandEnergy L u κ 0 : ℂ) := by
    filter_upwards [hC, zone_ae_mem_BZ] with κ h hκ
    simp only [energyTest_mul_weighted]
    exact (hasSum_energy (γ κ) h.1 hκ hu).tsum_eq
  refine ⟨?_, ?_⟩
  · simpa using (h1.congr he).re
  · rw [h2, integral_congr_ae he, integral_complex_ofReal]

/-- The potential energies of the density matrices `γ(κ)` are integrable over the zone. -/
theorem integral_potential (L : Lattice) {γ : K → DensityMatrix}
    (hmeas : ∀ a b, AEStronglyMeasurable (occupationField γ a b) zoneMeasure) {C : ℝ}
    (hC : ∀ᵐ κ ∂zoneMeasure, Summable (fun a => symbol L κ a ^ 2 * (γ κ).modeOccupation a) ∧
      (∑' a, symbol L κ a ^ 2 * (γ κ).modeOccupation a) ≤ C)
    {u : Cell → ℝ} (hu : MemLp u 2 μcell) :
    Integrable (fun κ => ∫ x, u x * (γ κ).density x ∂μcell) zoneMeasure ∧
      ∫ κ, (γ κ).grandEnergy L u κ 0 ∂zoneMeasure =
        (∫ κ, (γ κ).grandEnergy L 0 κ 0 ∂zoneMeasure) +
          ∫ κ, (∫ x, u x * (γ κ).density x ∂μcell) ∂zoneMeasure := by
  have h (κ : K) : (γ κ).grandEnergy L u κ 0 =
      (γ κ).grandEnergy L 0 κ 0 + ∫ x, u x * (γ κ).density x ∂μcell := by
    simp [DensityMatrix.grandEnergy]
  have h0 := (integral_grandEnergy L hmeas hC MemLp.zero).1
  have h1 : Integrable (fun κ => ∫ x, u x * (γ κ).density x ∂μcell) zoneMeasure :=
    ((integral_grandEnergy L hmeas hC hu).1.sub h0).congr (.of_forall fun κ => by simp [h κ])
  exact ⟨h1, by simp only [h, integral_add h0 h1]⟩

/-- **Weak limits of occupations.** Fields of density matrices with a common bound for
`Tr (Sκ γ(κ) Sκ)` have a subsequence that converges to a field of density matrices with the same
bound, in the sense that the integrated energies converge for every potential in `L²`. -/
theorem occupation_limit (L : Lattice) (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (occupationField (γ j) a b) zoneMeasure) {C : ℝ}
    (hC : ∀ j, ∀ᵐ κ ∂zoneMeasure,
      Summable (fun a => symbol L κ a ^ 2 * (γ j κ).modeOccupation a) ∧
      (∑' a, symbol L κ a ^ 2 * (γ j κ).modeOccupation a) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : K → DensityMatrix,
      (∀ a b, AEStronglyMeasurable (occupationField D a b) zoneMeasure) ∧
      (∀ᵐ κ ∂zoneMeasure, Summable (fun a => symbol L κ a ^ 2 * (D κ).modeOccupation a) ∧
        (∑' a, symbol L κ a ^ 2 * (D κ).modeOccupation a) ≤ C) ∧
      ∀ u : Cell → ℝ, MemLp u 2 μcell →
        Tendsto (fun j => ∫ κ, (γ (φ j) κ).grandEnergy L u κ 0 ∂zoneMeasure) atTop
          (𝓝 (∫ κ, (D κ).grandEnergy L u κ 0 ∂zoneMeasure)) := by
  classical
  obtain ⟨φ, hφ, Γ, hΓm, hΓ, -, weak⟩ := weighted_occupation_limit L γ hmeas hC
  let D : K → DensityMatrix := fun κ =>
    if h : ∃ D : DensityMatrix, ∀ a b, fourierEntry D a b = Γ a b κ then h.choose else γ 0 κ
  have hD : ∀ᵐ κ ∂zoneMeasure, ∀ a b, fourierEntry (D κ) a b = Γ a b κ := by
    filter_upwards [hΓ] with κ h
    have hs : Summable fun a => (Γ a a κ).re :=
      h.2.1.of_nonneg_of_le (fourierField_diag_nonneg h.1) fun a =>
        le_mul_of_one_le_left (fourierField_diag_nonneg h.1 a) (one_le_pow₀ (one_le_symbol L κ a))
    have hx : ∃ D : DensityMatrix, ∀ a b, fourierEntry D a b = Γ a b κ := by
      obtain ⟨D, hD⟩ := exists_densityMatrix h.1 hs
      exact ⟨D, fun a b => by rw [fourierEntry, hD, fourierFieldOperator_entry]⟩
    simp only [D, dite_eq_left hx]
    exact hx.choose_spec
  have hm (a b : Z) : AEStronglyMeasurable (occupationField D a b) zoneMeasure :=
    (hΓm a b).congr (hD.mono fun κ h => (h a b).symm)
  have hDC : ∀ᵐ κ ∂zoneMeasure, Summable (fun a => symbol L κ a ^ 2 * (D κ).modeOccupation a) ∧
      (∑' a, symbol L κ a ^ 2 * (D κ).modeOccupation a) ≤ C := by
    filter_upwards [hΓ, hD] with κ h hκ
    simpa only [← fourierEntry_diag, hκ] using h.2
  refine ⟨φ, hφ, D, hm, hDC, fun u hu => ?_⟩
  have h := weak _ (energyTest_memLp L u)
  have he : (∫ p, weightedEnergyMatrix L u p * weighted L Γ p ∂modeMeasure) =
      ∫ p, weightedEnergyMatrix L u p * weighted L (occupationField D) p ∂modeMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hD] with p hp
    simp only [weighted, occupationField, hp]
  rw [he, (integral_grandEnergy L hm hDC hu).2] at h
  simp only [(integral_grandEnergy L (hmeas _) (hC _) hu).2] at h
  simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp h

end ThermalCrystals.Ground
