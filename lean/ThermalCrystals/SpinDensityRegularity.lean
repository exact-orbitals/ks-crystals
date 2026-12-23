module

public import ThermalCrystals.FoldedDensityHessian
public import ThermalCrystals.FoldedDensityNuclear
public import ThermalCrystals.TaggedHessianAverage
public import ThermalCrystals.ForceBalanceStressOfHessian
public import ThermalCrystals.SpinDensity

/-! # Regularity of the density of the electrons whose spin lies in a given set

The part of a column in which electron `i` has its spin in `S` has norms and derivatives at most
those of the column, and its Fourier coefficients are a selection of those of the column. The
estimates for the density of all electrons therefore hold for the electrons with spin in `S`, with
the same constants. -/

@[expose] public noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)
local notation "Mode" => Fin 3 → ℤ

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-! ## The density -/

theorem StateMixture.integrable_spinDensity (B : StateMixture M β l hl) (S : Finset (Fin 2)) :
    Integrable (B.spinDensity S) μcell :=
  (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (vol_pos Λ)) ENNReal.ofReal_ne_top).mp
    (Measure.integrable_toReal_rnDeriv (μ := B.spinMeasure S) (ν := cellMeasure Λ))

/-- The Fourier coefficients of the density of the electrons with spin in `S`. -/
theorem StateMixture.spinDensity_mode (B : StateMixture M β l hl) (S : Finset (Fin 2)) (m : Mode) :
    HasSum (fun t => (((l:ℝ)^3)⁻¹:ℝ) * ((B.weight t:ℂ) * ∑ i,
      tagCross (Λ.supercell l hl) i (l • (-m)) (spinPart S i (B.ψ t))
        (spinPart S i (B.ψ t))))
      ((Λ.vol:ℂ) * coeff (fun x => (B.spinDensity S x:ℂ)) m) := by
  let z : C(Cell,ℂ) := UnitAddTorus.mFourier (-m)
  let f (i : Fin (M.q*l^3)) (x : SectorConfig (M.q*l^3)) : ℂ := spinMark S i x * z (l • (x i).1)
  have cf i : Continuous (f i) := (Complex.continuous_ofReal.comp (continuous_spinMark S i)).mul
    (z.continuous.comp (by fun_prop))
  have fold (i : Fin (M.q*l^3)) : Measurable (fun x : SectorConfig (M.q*l^3) => l • (x i).1) := by
    fun_prop
  have total : (Λ.vol:ℂ) * coeff (fun x => (B.spinDensity S x:ℂ)) m =
      (((l:ℝ)^3)⁻¹:ℝ) * ∑ i, ∫ x, f i x ∂B.configurationLaw := by
    have test := integral_rnDeriv_smul (B.spinMeasure_ac S) (f := z)
    have left : (∫ x, z x ∂B.spinMeasure S) =
        (Λ.vol:ℂ) * coeff (fun x => (B.spinDensity S x:ℂ)) m := by
      rw [← test, cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le,
        Complex.real_smul]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [← left, StateMixture.spinMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), integral_finsetSum_measure, Complex.real_smul]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_map (fold i).aemeasurable z.continuous.aestronglyMeasurable,
        ← integral_indicator (measurableSet_spin S i)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases h : (x i).2 ∈ S <;> simp [f, spinMark, h]
    · intro i _
      exact z.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have single i : HasSum (fun t => (B.weight t:ℂ) *
      tagCross (Λ.supercell l hl) i (l • (-m)) (spinPart S i (B.ψ t))
        (spinPart S i (B.ψ t))) (∫ x, f i x ∂B.configurationLaw) := by
    have hh := hasSum_integral_measure (f := f i) (show Integrable (f i) B.configurationLaw from
      (cf i).integrable_of_hasCompactSupport (.of_compactSpace _))
    apply hh.congr_fun
    intro t
    have hm : AEMeasurable (fun x => ENNReal.ofReal (‖B.ψ t x‖^2))
        (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) :=
      ((Lp.aestronglyMeasurable (B.ψ t)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [integral_smul_measure, ENNReal.toReal_ofReal (B.weight_nonneg _),
      Complex.real_smul]
    refine congrArg ((B.weight t:ℂ) * ·) ?_
    rw [tagCross_spinPart, integral_withDensity_eq_integral_toReal_smul₀ hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, Complex.conj_mul',
      folded_tag_mode, f, z, Complex.ofReal_pow]
    ring
  rw [total]
  simpa only [← Finset.mul_sum] using
    (hasSum_sum (fun i (_ : i ∈ Finset.univ) => single i)).mul_left ((((l:ℝ)^3)⁻¹:ℝ):ℂ)

/-- The Fourier amplitudes of the electrons with spin in `S`. -/
def StateMixture.spinFourierAmplitude (B : StateMixture M β l hl) (S : Finset (Fin 2))
    (a : TaggedCoefficientIndex (M.q*l^3)) : ℂ :=
  if a.2.2.1 a.2.1 ∈ S then B.tagFourierAmplitude a else 0

theorem StateMixture.norm_spinFourierAmplitude_le (B : StateMixture M β l hl) (S : Finset (Fin 2))
    (a : TaggedCoefficientIndex (M.q*l^3)) :
    ‖B.spinFourierAmplitude S a‖ ≤ ‖B.tagFourierAmplitude a‖ := by
  rw [StateMixture.spinFourierAmplitude]
  split_ifs <;> simp

theorem StateMixture.spinFourierAmplitude_density (B : StateMixture M β l hl) (S : Finset (Fin 2))
    (m : Mode) :
    HasSum (fun a => conj (B.spinFourierAmplitude S (taggedFrequencyShift l m a)) *
      B.spinFourierAmplitude S a)
      ((Λ.vol:ℂ) * coeff (fun x => (B.spinDensity S x:ℂ)) (-m)) := by
  let c a := conj (B.spinFourierAmplitude S (taggedFrequencyShift l m a)) *
    B.spinFourierAmplitude S a
  have ss : Summable c := by
    have mass := B.tagFourierAmplitude_mass.summable
    refine (((taggedFrequencyShift l m).summable_iff.mpr mass).add mass).of_norm_bounded fun a => ?_
    simp only [c, norm_mul, norm_conj, Function.comp_apply]
    refine (mul_le_mul (B.norm_spinFourierAmplitude_le S _) (B.norm_spinFourierAmplitude_le S _)
      (norm_nonneg _) (norm_nonneg _)).trans ?_
    nlinarith [sq_nonneg (‖B.tagFourierAmplitude (taggedFrequencyShift l m a)‖ -
      ‖B.tagFourierAmplitude a‖)]
  let T := Λ.supercell l hl
  have tag (t : ℕ) (i : Fin (M.q*l^3)) : HasSum (fun p => c (t,i,p))
      ((B.foldedWeight t:ℂ) *
        tagCross T i (l • m) (spinPart S i (B.ψ t)) (spinPart S i (B.ψ t))) := by
    apply ((tagCross_hasSum T i (l • m) _ _).mul_left (B.foldedWeight t:ℂ)).congr_fun
    rintro ⟨s,n⟩
    have h : (Real.sqrt (B.foldedWeight t):ℂ)^2 = B.foldedWeight t := by
      exact_mod_cast Real.sq_sqrt (mul_nonneg (by positivity) (B.weight_nonneg _))
    by_cases hs : s i ∈ S
    · have e : c (t,i,s,n) = conj (B.tagFourierAmplitude (taggedFrequencyShift l m (t,i,s,n))) *
          B.tagFourierAmplitude (t,i,s,n) :=
        congrArg₂ (fun x y => conj x * y) (ite_eq_left hs) (ite_eq_left hs)
      rw [e, sectorCoeff_spinPart, sectorCoeff_spinPart, ite_eq_left hs, ite_eq_left hs]
      simp only [taggedFrequencyShift, Equiv.coe_fn_mk, StateMixture.tagFourierAmplitude, map_mul,
        Complex.conj_ofReal]
      linear_combination (conj (sectorCoeff T (B.ψ t) s (n+Pi.single i (l • m))) *
        sectorCoeff T (B.ψ t) s n) * h
    · have e : c (t,i,s,n) = 0 := mul_eq_zero_of_right _ (ite_eq_right hs)
      simp [e, sectorCoeff_spinPart, hs]
  have level (t : ℕ) : HasSum (fun a => c (t,a)) ((B.foldedWeight t:ℂ) *
      ∑ i, tagCross T i (l • m) (spinPart S i (B.ψ t)) (spinPart S i (B.ψ t))) := by
    have s := ss.prod_factor t
    apply s.hasSum_iff.mpr
    rw [s.tsum_prod' fun i => (tag t i).summable, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (tag t i).tsum_eq
  apply ss.hasSum_iff.mpr
  rw [ss.tsum_prod' fun t => (level t).summable, ← (B.spinDensity_mode S (-m)).tsum_eq]
  apply tsum_congr
  intro t
  simp only [(level t).tsum_eq, StateMixture.foldedWeight, neg_neg, Complex.ofReal_mul, mul_assoc,
    T]

/-- The density of the electrons with spin in `S` has a continuous version bounded by `U` and a
Laplacian bounded by `K` in `L²`, uniformly in the supercell and in `S`. -/
theorem spin_density_of_intensive_hessian (Λ : Lattice) (M : NeutralMotif Λ) (H : ℝ) :
    ∃ U K : ℝ, ∀ {β : ℝ} {l : ℕ} {hl : 1 ≤ l} (B : StateMixture M β l hl) (S : Finset (Fin 2)),
      Summable B.tagHessianCost → (∑' t, B.tagHessianCost t) ≤ H →
      ∃ (D : C(Cell,ℝ)) (g : Cell → ℝ), B.spinDensity S =ᵐ[μcell] D ∧
        (∀ x, |D x| ≤ U) ∧ IsLaplacian Λ (B.spinDensity S) g ∧
        MemLp g 2 μcell ∧ lpNorm g 2 μcell ≤ K := by
  obtain ⟨U,K,regular⟩ := folded_density_of_dominated_amplitude Λ M H
  exact ⟨U,K,fun {β l hl} B S hs hh => regular B hs hh (B.integrable_spinDensity S)
    (B.spinFourierAmplitude S) (B.norm_spinFourierAmplitude_le S) (B.spinFourierAmplitude_density S)⟩

/-- The force of a potential `V ∈ L²` on the electrons with spin in `S`, the product of `V` and
the gradient of their density, is bounded in `L^(3/2)`, uniformly in the supercell and in `S`. -/
theorem spin_nuclear_force_of_intensive_hessian (Λ : Lattice) (M : NeutralMotif Λ) (H : ℝ)
    {V : Cell → ℝ} (hV : MemLp V 2 μcell) :
    ∃ U K : ℝ, ∀ {β : ℝ} {l : ℕ} {hl : 1 ≤ l} (B : StateMixture M β l hl) (S : Finset (Fin 2)),
      Summable B.tagHessianCost → (∑' t, B.tagHessianCost t) ≤ H →
      ∃ hd : MemH1 (fun x => (B.spinDensity S x:ℂ)),
        (∀ᵐ x ∂μcell, |B.spinDensity S x| ≤ U) ∧ ∀ j : Fin 3,
          let F (x : Cell) := (V x:ℂ)*Quotient.covGrad Λ 0 hd j x
          MemLp F (ENNReal.ofReal (3/2)) μcell ∧ lpNorm F (ENNReal.ofReal (3/2)) μcell ≤ K := by
  obtain ⟨U,K,regular⟩ := spin_density_of_intensive_hessian Λ M H
  obtain ⟨C,force⟩ := nuclear_force_of_regular_density Λ hV U K
  refine ⟨U,C,fun {β l hl} B S hs hh => ?_⟩
  obtain ⟨D,g,ae,cap,lap,hg,ng⟩ := regular B S hs hh
  exact force ae cap lap hg ng

/-! ## The stress -/

/-- The divergence of the kinetic stress of the electrons with spin in `S` is a function bounded
in `L^(3/2)`, uniformly in the supercell and in `S`. -/
theorem uniformSpinStress_of_hessian {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {𝒮 : StateFamily M β} (hessian : UniformTaggedHessian 𝒮) :
    ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ S : Finset (Fin 2),
      ∃ stress : Fin 3 → Cell → ℂ, (∀ j, MemLp (stress j) p₀ μcell) ∧
        (∑ j, lpNorm (stress j) p₀ μcell) ≤ K ∧
        ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j,
          B.spinStressDivergence S m j = (Λ.vol:ℂ) * coeff (stress j) m := by
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨C,hC,col⟩ := tag_stress_partial_bound Λ
  refine ⟨3*(Λ.vol⁻¹ * (3*C*((M.q:ℝ) + H))), hH.mono fun l h hl B hB S => ?_⟩
  obtain ⟨hc,hb⟩ := h hl B hB
  let T := Λ.supercell l hl
  choose stress hs hn ht using B.stress_divergence_of_dominated_columns hc
    (fun t i => spinPart S i (B.ψ t)) (fun t i => spinPart_memH2 S i (B.graph t))
    (fun t i => (norm_spinPart_le S i _).trans (B.ortho.norm_eq_one t).le)
    (fun t i b => by rw [second_spinPart S i (B.graph t)]; exact norm_spinPart_le S i _)
    hC (fun i a j u hu => col hl i a j u hu)
  refine ⟨stress, hs, ?_, fun m _ j => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ (Λ.vol⁻¹ * (3*C*((M.q:ℝ) + H))) fun j _ => ?_).trans_eq
      (by simp)
    exact (hn j).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity)) (inv_nonneg.mpr (vol_pos Λ).le))
  · rw [← ht j m]
    simp only [StateMixture.spinStressDivergence, tagStress_spinPart S _ (B.graph _)]

end ThermalCrystals.Interacting
