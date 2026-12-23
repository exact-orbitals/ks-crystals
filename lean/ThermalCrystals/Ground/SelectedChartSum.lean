module

public import ThermalCrystals.Ground.SelectedChartVector
public import ThermalCrystals.Ground.SelectedKineticSquare
public import ThermalCrystals.L2Norm

/-! # The sum over the spectators near a nucleus

For an antisymmetric vector the density of one weighted spectator, multiplied by the number of
spectators, has the same integral as the sum of the densities of all of them. With the bound
for the kinetic operator of one spectator this controls the squared Fourier weights of the
selected coordinate by the residual, the local counts and the local kinetic energy.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator Transport SmoothMultiplier ForceBalance LocalEnergy RadialCountCutoff
  FieldWeightedJets

variable {Λ S : Lattice} {n : ℕ}

/-- A family of densities that is permuted with the spectators has the same integral for every
spectator. -/
theorem card_mul_lintegral_eq_sum {Ψ : Fin n → SectorConfig n → ℝ≥0∞}
    (hm : ∀ i, AEMeasurable (Ψ i) (fermionConfigMeasure S n))
    (symm : ∀ (i : Fin n) (τ : Equiv.Perm (Fin n)),
      ∀ᵐ q ∂fermionConfigMeasure S n, Ψ i (q ∘ τ) = Ψ (τ i) q) (s : Fin n) :
    n * ∫⁻ q, Ψ s q ∂fermionConfigMeasure S n =
      ∫⁻ q, ∑ i, Ψ i q ∂fermionConfigMeasure S n := by
  rw [lintegral_finsetSum' _ fun i _ => hm i]
  have each (i : Fin n) : ∫⁻ q, Ψ i q ∂fermionConfigMeasure S n =
      ∫⁻ q, Ψ s q ∂fermionConfigMeasure S n := by
    let τ := Equiv.swap s i
    rw [← (perm_preserving S τ).lintegral_comp' (hm s)]
    refine lintegral_congr_ae ?_
    filter_upwards [symm s τ] with q hq
    rw [hq, Equiv.swap_apply_left]
  simp [each]

/-- The gradient of an antisymmetric vector is permuted with the spectators up to a sign. -/
theorem norm_gradient_perm {w : SpaceSpinL2 S n} (hw : w ∈ FermionSpace S n)
    (hw1 : sectorMemH1 S w) (τ : Equiv.Perm (Fin n)) (i : Fin n) (d : Fin 3) :
    ∀ᵐ q ∂fermionConfigMeasure S n,
      ‖hardySectorGradient S w i d (q ∘ τ)‖ = ‖hardySectorGradient S w (τ i) d q‖ := by
  have e : fermionPerm S τ (hardySectorGradient S w i d) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) • hardySectorGradient S w (τ i) d := by
    rw [← hardySectorGradient_perm τ w hw1, (mem_fermionSpace w).1 hw τ,
      hardySectorGradient_smul _ hw1]
  filter_upwards [fermionPerm_apply_ae τ (hardySectorGradient S w i d),
    Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) (hardySectorGradient S w (τ i) d)] with q h₁ h₂
  rw [← h₁, e, h₂, Pi.smul_apply, norm_smul, norm_permSign, one_mul]

theorem norm_perm {w : SpaceSpinL2 S n} (hw : w ∈ FermionSpace S n) (τ : Equiv.Perm (Fin n)) :
    ∀ᵐ q ∂fermionConfigMeasure S n, ‖w (q ∘ τ)‖ = ‖w q‖ := by
  filter_upwards [fermionPerm_apply_ae τ w,
    Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) w] with q h₁ h₂
  rw [← h₁, (mem_fermionSpace w).1 hw τ, h₂, Pi.smul_apply, norm_smul, norm_permSign, one_mul]

variable {P Q : WeightedDerivatives.Profile S} {A B : ℝ} {U : Set Cell}

theorem selectedDensity_perm (hP : ProfileBound P A) (K : ℝ) {w F : SpaceSpinL2 S n}
    (hw : w ∈ FermionSpace S n) (hw1 : sectorMemH1 S w) (τ : Equiv.Perm (Fin n))
    (hF : ∀ᵐ q ∂fermionConfigMeasure S n, ‖F (q ∘ τ)‖ = ‖F q‖) (i : Fin n) :
    ∀ᵐ q ∂fermionConfigMeasure S n,
      selectedDensity U Q hP K w F i (q ∘ τ) = selectedDensity U Q hP K w F (τ i) q := by
  filter_upwards [norm_perm hw τ, hF, ae_all_iff.2 fun j => ae_all_iff.2 fun d =>
    norm_gradient_perm hw hw1 τ j d] with q h₁ h₂ h₃
  have kin : localKineticDensity U w (q ∘ τ) = localKineticDensity U w q := by
    unfold localKineticDensity
    rw [← Equiv.sum_comp τ (fun j => U.indicator (fun _ => (1 : ℝ)) (q j).1 *
      ∑ d : Fin 3, ‖hardySectorGradient S w j d q‖ ^ 2)]
    exact Finset.sum_congr rfl fun j _ => by simp only [h₃, Function.comp_apply]
  have count : electronCount U (q ∘ τ) = electronCount U q := by
    rw [electronCount_eq_sum, electronCount_eq_sum]
    exact Equiv.sum_comp τ fun k => U.indicator (fun _ => (1 : ℝ)) (q k).1
  simp only [selectedDensity, inverseWeight_perm, h₁, h₂, h₃, kin, count, Function.comp_apply]

theorem aemeasurable_selectedDensity (hP : ProfileBound P A) (hU : MeasurableSet U) (K : ℝ)
    (w F : SpaceSpinL2 S n) (i : Fin n) :
    AEMeasurable (selectedDensity U Q hP K w F i) (fermionConfigMeasure S n) := by
  have sq (u : SpaceSpinL2 S n) : AEMeasurable (fun q => ‖u q‖ ^ 2) (fermionConfigMeasure S n) :=
    (Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const 2
  have ind (j : Fin n) : Measurable fun q : SectorConfig n =>
      U.indicator (fun _ => (1 : ℝ)) (q j).1 :=
    (measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply j))
  have count : Measurable fun q : SectorConfig n => 1 + electronCount U q :=
    (measurable_electronCount hU).const_add 1
  have grad (j : Fin n) : AEMeasurable
      (fun q => ∑ d : Fin 3, ‖hardySectorGradient S w j d q‖ ^ 2) (fermionConfigMeasure S n) :=
    Finset.aemeasurable_fun_sum _ fun d _ => sq _
  have kin : AEMeasurable (localKineticDensity U w) (fermionConfigMeasure S n) :=
    Finset.aemeasurable_fun_sum _ fun j _ => (ind j).aemeasurable.mul (grad j)
  exact ((((inverseWeight Q hP i).continuous.measurable.pow_const 2).const_mul 2).aemeasurable.mul
    (sq F)).add (((ind i).aemeasurable.mul ((((count.pow_const 2).aemeasurable.mul (sq w)).add
      kin).add (count.aemeasurable.mul (grad i)))).const_mul K)

/-- **The selected Fourier weights near a point.** The constant depends on the bounds for the two
profiles, and not on the supercell, the ground ensemble or the place. -/
theorem selected_modes_sum_le (M : NeutralMotif Λ) {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ R > (0 : ℝ), ∃ L₀ : ℕ, ∀ {A B : ℝ}, 0 ≤ A → 1 ≤ B → ∃ C ≥ (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (c y : Phys) {m : ℕ}
        (hm : spectators M l = m + 1),
      let S := Λ.supercell l hl
      let μ := fermionConfigMeasure S (spectators M l)
      let s := tagIndex hm
      ∀ {P Q : WeightedDerivatives.Profile S} {U : Set Cell} (hP : ProfileBound P A),
        ProfileJetBound P U B → ProfileJetBound Q U B → MeasurableSet U →
        (∀ θ, |Q.val θ| ≤ 1) → (∀ θ, Q.val θ ^ 2 ≤ P.val θ) →
        (∀ θ ∈ torusBall S y R, P.val θ = 1) →
        (∀ θ ∉ torusBall S y ρ, Q.val θ = 0) →
        ∀ w F : SpaceSpinL2 S (spectators M l), w ∈ FermionSpace S (spectators M l) →
        ∀ hw : sectorMemH2 S w,
        (∀ᵐ q ∂μ, electronCount (torusBall S c b) q ≠ 0 → w q = 0) →
        (F =ᵐ[μ] fun q => sectorKinOp S w hw q +
          ((jetHoleCoulomb M l hl E.cell.green (reducePosition S c) q - E.groundEnergy : ℝ) : ℂ) *
            w q) →
        ∀ T : Finset (SectorSpin (spectators M l) × SectorFreq (spectators M l)),
          ENNReal.ofReal (spectators M l * ∑ a ∈ T, (1 + 2 * S.kin 0 (a.2 s)) ^ 2 *
              ‖sectorCoeff S (mult S (inverseWeight Q hP s) w) a.1 a.2‖ ^ 2) ≤
            ENNReal.ofReal C * ∫⁻ q, ENNReal.ofReal (‖F q‖ ^ 2 +
              ((1 + electronCount U q) ^ 3 * ‖w q‖ ^ 2 +
                (1 + electronCount U q) * localKineticDensity U w q)) ∂μ := by
  obtain ⟨C₁, hC₁, R, hR, L₀, kinetic⟩ := selected_kinetic_sq_le M hb hρ
  refine ⟨R, hR, L₀, fun {A B} hA hB => ?_⟩
  obtain ⟨K, hK, density⟩ := exists_selectedDensity hA hB
  refine ⟨2 * (C₁ + 1) * (2 + 2 * K), by positivity, ?_⟩
  intro l hl large E c y m hm S μ s P Q U hP jP jQ hU hQ1 hQP hPR hQρ w F hwF hw hole hF T
  obtain ⟨hv, G, hG, point⟩ := density hP jP jQ hQ1 _ w F hw hF s
  let v := mult S (inverseWeight Q hP s) w
  let D := selectedDensity U Q hP K w F
  let g := otherCount P.val s
  have cut := mult_ae S (inverseWeight Q hP s) w
  have bound := kinetic l hl large E c y hm hP hPR v G hv
    (fun τ hτ => fermionPerm_mult (fun q => by rw [inverseWeight_perm, hτ]) hwF)
    (by filter_upwards [cut, hole] with q h₁ h₂ h; rw [h₁, h₂ h, mul_zero])
    (by
      filter_upwards [cut] with q h₁ h
      rw [h₁, inverseWeight_apply, hQρ _ h, zero_mul, Complex.ofReal_zero, zero_mul])
    hG T
  have mass : ∑ a ∈ T, ‖sectorCoeff S v a.1 a.2‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    sum_le_hasSum T (fun a _ => sq_nonneg _) (hasSum_norm_sectorCoeff_sq S v)
  let Y := ‖G‖ ^ 2 + ∑ d, ‖mult S g (hardySectorGradient S v s d)‖ ^ 2 + ‖v‖ ^ 2
  have hY : ∑ a ∈ T, (1 + 2 * S.kin 0 (a.2 s)) ^ 2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2 ≤
      2 * (C₁ + 1) * Y := by
    have each : ∑ a ∈ T, (1 + 2 * S.kin 0 (a.2 s)) ^ 2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2 ≤
        ∑ a ∈ T, (2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2 +
          2 * ((2 * S.kin 0 (a.2 s)) ^ 2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2)) :=
      Finset.sum_le_sum fun a _ => by
        nlinarith [mul_nonneg (sq_nonneg (1 - 2 * S.kin 0 (a.2 s)))
          (sq_nonneg ‖sectorCoeff S v a.1 a.2‖)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at each
    have h₁ : 0 ≤ ‖G‖ ^ 2 + ∑ d, ‖mult S g (hardySectorGradient S v s d)‖ ^ 2 := by positivity
    change _ ≤ C₁ * Y at bound
    simp only [Y] at bound ⊢
    linarith
  have total : ENNReal.ofReal Y ≤ ∫⁻ q, ENNReal.ofReal (D s q) ∂μ := by
    have sq (u : SpaceSpinL2 S (spectators M l)) := integrable_norm_sq_Lp u
    have i₁ : Integrable (fun q => ∑ d, ‖mult S g (hardySectorGradient S v s d) q‖ ^ 2) μ :=
      integrable_finsetSum _ fun d _ => sq _
    have i₂ : Integrable (fun q => ‖G q‖ ^ 2 +
        ∑ d, ‖mult S g (hardySectorGradient S v s d) q‖ ^ 2) μ := (sq G).add i₁
    have e : Y = ∫ q, (‖G q‖ ^ 2 + ∑ d, ‖mult S g (hardySectorGradient S v s d) q‖ ^ 2 +
        ‖v q‖ ^ 2) ∂μ := by
      rw [integral_add i₂ (sq v), integral_add (sq G) i₁, integral_finsetSum _ fun d _ => sq _]
      simp only [Y, μ, integral_norm_sq_Lp]
    have i₃ : Integrable (fun q => ‖G q‖ ^ 2 +
        ∑ d, ‖mult S g (hardySectorGradient S v s d) q‖ ^ 2 + ‖v q‖ ^ 2) μ := i₂.add (sq v)
    rw [e, ofReal_integral_eq_lintegral_ofReal i₃ (ae_of_all _ fun q => add_nonneg (add_nonneg
      (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))]
    exact lintegral_mono_ae (point.mono fun q hq => ENNReal.ofReal_le_ofReal hq)
  have symmF (τ : Equiv.Perm (Fin (spectators M l))) : ∀ᵐ q ∂μ, ‖F (q ∘ τ)‖ = ‖F q‖ := by
    have kin := fermionKin_mem S ⟨w, hwF⟩ hw
    filter_upwards [hF, (perm_preserving S τ).quasiMeasurePreserving.ae hF,
      fermionPerm_apply_ae τ w, fermionPerm_apply_ae τ (sectorKinOp S w hw),
      Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) w,
      Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) (sectorKinOp S w hw),
      E.jetHoleCoulomb_perm_ae (reducePosition S c) τ] with q h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [(mem_fermionSpace w).1 hwF τ, h₅] at h₃
    rw [(mem_fermionSpace _).1 kin τ, h₆] at h₄
    rw [h₂, ← h₃, ← h₄, h₇, h₁, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm, ← mul_add, norm_mul, norm_permSign, one_mul]
  have pos (i : Fin (spectators M l)) (q : SectorConfig (spectators M l)) : 0 ≤ D i q := by
    have h₁ := electronCount_nonneg U q
    have h₂ := localKineticDensity_nonneg U w q
    have h₃ : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (q i).1 :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    simp only [D, selectedDensity]
    positivity
  have sum := card_mul_lintegral_eq_sum (Ψ := fun i q => ENNReal.ofReal (D i q))
    (fun i => (aemeasurable_selectedDensity hP hU K w F i).ennreal_ofReal)
    (fun i τ => (selectedDensity_perm hP K hwF hw.memH1 τ (symmF τ) i).mono fun q hq =>
      congrArg ENNReal.ofReal hq) s
  have hC : 0 ≤ 2 * (C₁ + 1) := by positivity
  calc _ ≤ ENNReal.ofReal (2 * (C₁ + 1) * (spectators M l * Y)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ (spectators M l : ℝ) * (2 * (C₁ + 1) * Y) :=
              mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)
          _ = _ := by ring
    _ = ENNReal.ofReal (2 * (C₁ + 1)) * (spectators M l * ENNReal.ofReal Y) := by
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * (C₁ + 1)) * ∫⁻ q, ∑ i, ENNReal.ofReal (D i q) ∂μ :=
        mul_le_mul_right ((mul_le_mul_right total _).trans_eq sum) _
    _ ≤ ENNReal.ofReal (2 * (C₁ + 1)) * ∫⁻ q, ENNReal.ofReal (2 + 2 * K) *
          ENNReal.ofReal (‖F q‖ ^ 2 + ((1 + electronCount U q) ^ 3 * ‖w q‖ ^ 2 +
            (1 + electronCount U q) * localKineticDensity U w q)) ∂μ := by
        refine mul_le_mul_right (lintegral_mono fun q => ?_) _
        have h₁ := electronCount_nonneg U q
        have h₂ := localKineticDensity_nonneg U w q
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => pos i q, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((sum_selectedDensity_le hP hQP hK w F q).trans ?_)
        have h₃ : 0 ≤ K * ‖F q‖ ^ 2 := by positivity
        have h₄ : 0 ≤ (1 + electronCount U q) ^ 3 * ‖w q‖ ^ 2 +
          (1 + electronCount U q) * localKineticDensity U w q := by positivity
        nlinarith
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul hC]

end ThermalCrystals.Ground
