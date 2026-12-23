module

public import ThermalCrystals.ForceBalanceLongMoment
public import ThermalCrystals.ForceBalanceLongCurrent
public import ThermalCrystals.ForceBalancePairSplit
public import ThermalCrystals.ForceBalanceForceTerms

/-! # The long-range part of the electron–electron force

The force on an electron from the smeared pair energy is the long-range force of all charges plus
the gradient of the smooth nuclear potential. The second term is bounded, and the `3/2` moment of
the first is bounded by the fourth moment of the count and the field energy near the electron.
With the bound of the density this gives a force density in `L^{3/2}`, for the electrons with spin
in any set `S`. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Complex
open scoped ENNReal NNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- A bound of the integral of `|f|^{3/2}` gives a bound of the `L^{3/2}` norm. -/
theorem lpNorm_three_halves_le {f : Cell → ℂ} (hf : AEStronglyMeasurable f μcell) {C : ℝ}
    (hi : Integrable (fun y => ‖f y‖^(3/2:ℝ)) μcell) (h : (∫ y, ‖f y‖^(3/2:ℝ) ∂μcell) ≤ C) :
    MemLp f p₀ μcell ∧ lpNorm f p₀ μcell ≤ C^(2/3:ℝ) := by
  have t : (ENNReal.ofReal (3/2:ℝ)).toReal = 3/2 := ENNReal.toReal_ofReal (by norm_num)
  refine ⟨(integrable_norm_rpow_iff hf (by simp) (by simp)).1 (by rwa [t]), ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf, t,
    show (3/2:ℝ)⁻¹ = 2/3 by norm_num]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h (by norm_num)

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

/-- Let `G i` be the force on electron `i` in the integration by parts `ibp` for the function `W
i`. If `F` is the density of these forces and the integral of `|F|^{3/2}` is at most `C`, then `F`
is the force of `W` in the force balance, with a bound in `L^{3/2}`. -/
theorem StateMixture.force_rows (B : StateMixture M β l hl) {W : Fin N → SectorConfig N → ℝ}
    {G : Fin N → SectorConfig N → Phys} (hg : ∀ i, Measurable (G i))
    (gi : ∀ i, Integrable (G i) B.configurationLaw) {F : Cell → Phys} (hF : MemLp F p₀ (cellMeasure Λ))
    (windows : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
      ∫ z in U ×ˢ univ, z.2 ∂B.foldedForceLaw G) {C : ℝ}
    (bound : (∫ y, ‖F y‖^(3/2:ℝ) ∂cellMeasure Λ) ≤ C)
    (ibp : ∀ i j k t, (∫ x, forceIntegrand (B.ψ t) i j k (W i) x ∂fermionConfigMeasure (Λ.supercell l hl) N) =
      -∫ x, (G i x j:ℂ)*tagMode i k x*(conj (B.ψ t x)*B.ψ t x) ∂fermionConfigMeasure (Λ.supercell l hl) N) :
    (∀ j, MemLp (fun y => (F y j:ℂ)) p₀ μcell) ∧
      (∑ j, lpNorm (fun y => (F y j:ℂ)) p₀ μcell) ≤ 3*(C/Λ.vol)^(2/3:ℝ) ∧
      ∀ m j, HasSum (fun t => B.forceTerm m j t W) (-((Λ.vol:ℂ)*coeff (fun y => (F y j:ℂ)) m)) := by
  have v0 := vol_pos Λ
  have ac : μcell ≪ cellMeasure Λ := Measure.absolutelyContinuous_smul (by simpa using v0)
  have Fm : AEStronglyMeasurable F μcell := hF.aestronglyMeasurable.mono_ac ac
  have e := hF.integrable_norm_rpow'
  rw [ENNReal.toReal_ofReal (by norm_num), cellMeasure,
    integrable_smul_measure (by simpa using v0) ENNReal.ofReal_ne_top] at e
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal v0.le, smul_eq_mul, mul_comm,
    ← le_div_iff₀ v0] at bound
  have part (j : Fin 3) : MemLp (fun y => (F y j:ℂ)) p₀ μcell ∧
      lpNorm (fun y => (F y j:ℂ)) p₀ μcell ≤ (C/Λ.vol)^(2/3:ℝ) := by
    have mj : AEStronglyMeasurable (fun y => (F y j:ℂ)) μcell :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable Fm)
    have le y : ‖(F y j:ℂ)‖^(3/2:ℝ) ≤ ‖F y‖^(3/2:ℝ) := by
      rw [Complex.norm_real]
      exact Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le (F y) j) (by norm_num)
    have ij := e.mono' (mj.norm.aemeasurable.pow_const (3/2:ℝ)).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (by positivity)]; exact le y)
    exact lpNorm_three_halves_le mj ij ((integral_mono ij e le).trans bound)
  refine ⟨fun j => (part j).1, (Finset.sum_le_sum fun j _ => (part j).2).trans_eq (by simp), fun m j => ?_⟩
  exact B.forceTerm_of_nonneg W G hg gi F (hF.integrable (by norm_num)) windows m j
    fun i t => ibp i j (l • (-m)) t

/-- The force of the smeared pair energy on the electrons with spin in `S` is the long-range force
of all charges plus the bounded gradient of the smooth nuclear potential. -/
theorem StateMixture.long_spin_force (B : StateMixture M β l hl) (S : Finset (Fin 2)) (η : NeutralSmear) {a : ℝ}
    (ha : GreenSmear a η.profile) {H : Cell → ℝ} (hH : IsPeriodicGreen Λ H) {v C U : ℝ}
    (hv : ∀ y, ‖smoothNuclearGradient M H η ha y‖ ≤ v)
    (moment : ((l:ℝ)^3)⁻¹ * (∑ i, ∫ x, ‖B.restoredForce η i x‖^(3/2:ℝ) ∂B.configurationLaw) ≤ C)
    (cap : ∀ᵐ y ∂μcell, B.primitiveDensity y ≤ U) :
    ∃ electronic : Fin 3 → Cell → ℂ, (∀ j, MemLp (electronic j) p₀ μcell) ∧
      (∑ j, lpNorm (electronic j) p₀ μcell) ≤
        3*(Real.sqrt U.toNNReal*(Real.sqrt 2*(C + M.q*v^(3/2:ℝ)))/Λ.vol)^(2/3:ℝ) ∧
      ∀ m j, HasSum (fun t => B.forceTerm m j t (fun i x => spinMark S i x *
        electronPairEnergy M l (symmetricSmearPair (Λ.supercell l hl) B.green η) x))
        (-((Λ.vol:ℂ)*coeff (electronic j) m)) := by
  let P i x := B.restoredForce η i x + smoothNuclearGradient M H η ha (l • (x i).1)
  have cP i : Continuous (P i) := (B.continuous_restoredFieldMark η i).add
    ((continuous_smoothNuclearGradient M hH η ha).comp (by fun_prop))
  have cQ i : Continuous (fun x => ‖P i x‖^(3/2:ℝ)) := (cP i).norm.rpow_const fun _ => Or.inr (by norm_num)
  have iP i : Integrable (P i) B.configurationLaw :=
    (cP i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have iQ i : Integrable (fun x => ‖P i x‖^(3/2:ℝ)) B.configurationLaw :=
    (cQ i).integrable_of_hasCompactSupport (.of_compactSpace _)
  let G i x := spinMark S i x • P i x
  have hg i : Measurable (G i) := (measurable_spinMark S i).smul (cP i).measurable
  have gP i x : ‖G i x‖ ≤ ‖P i x‖ := norm_spinMark_smul_le S i x _
  have gQ i x : ‖G i x‖^(3/2:ℝ) ≤ ‖P i x‖^(3/2:ℝ) := Real.rpow_le_rpow (norm_nonneg _) (gP i x) (by norm_num)
  have gi i : Integrable (G i) B.configurationLaw :=
    (iP i).norm.mono' (hg i).aestronglyMeasurable (ae_of_all _ (gP i))
  have gh i : Integrable (fun x => ‖G i x‖^(3/2:ℝ)) B.configurationLaw :=
    (iQ i).mono' ((hg i).norm.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact gQ i x)
  have cap' : ∀ᵐ y ∂cellMeasure Λ, B.primitiveDensity y ≤ (U.toNNReal:ℝ) :=
    Measure.smul_absolutelyContinuous.ae_le (cap.mono fun y hy => hy.trans (Real.le_coe_toNNReal U))
  obtain ⟨F, hF, windows, bound⟩ := B.folded_mark_force_three_halves hg gi gh cap'
  have l0 : (0:ℝ) < (l:ℝ)^3 := pow_pos (Nat.cast_pos.mpr hl) 3
  have each i : (∫ x, ‖G i x‖^(3/2:ℝ) ∂B.configurationLaw) ≤
      Real.sqrt 2*((∫ x, ‖B.restoredForce η i x‖^(3/2:ℝ) ∂B.configurationLaw) + v^(3/2:ℝ)) := by
    have iR : Integrable (fun x => ‖B.restoredForce η i x‖^(3/2:ℝ)) B.configurationLaw :=
      ((B.continuous_restoredFieldMark η i).norm.rpow_const
        fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have e : Real.sqrt 2*((∫ x, ‖B.restoredForce η i x‖^(3/2:ℝ) ∂B.configurationLaw) + v^(3/2:ℝ)) =
        ∫ x, Real.sqrt 2*(‖B.restoredForce η i x‖^(3/2:ℝ) + v^(3/2:ℝ)) ∂B.configurationLaw := by
      rw [integral_const_mul, integral_add iR (integrable_const _)]
      simp
    rw [e]
    refine integral_mono (gh i) ((iR.add (integrable_const _)).const_mul _) fun x => (gQ i x).trans ?_
    have v0 : 0 ≤ v := (norm_nonneg _).trans (hv 0)
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow ‖B.restoredForce η i x‖₊ ⟨v, v0⟩ (p := 3/2) (by norm_num)
    have h' : (‖B.restoredForce η i x‖ + v)^(3/2:ℝ) ≤
        2^((3/2:ℝ)-1)*(‖B.restoredForce η i x‖^(3/2:ℝ) + v^(3/2:ℝ)) := by exact_mod_cast h
    rw [Real.sqrt_eq_rpow, show (1/2:ℝ) = 3/2 - 1 by norm_num]
    exact (Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add_right (hv _) _))
      (by norm_num)).trans h'
  refine ⟨_, B.force_rows hg gi hF windows (bound.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)))
    fun i j k t => ?_⟩
  · calc _ ≤ ((l:ℝ)^3)⁻¹ * ∑ i : Fin N, Real.sqrt 2*
          ((∫ x, ‖B.restoredForce η i x‖^(3/2:ℝ) ∂B.configurationLaw) + v^(3/2:ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => each i) (by positivity)
      _ = Real.sqrt 2*(((l:ℝ)^3)⁻¹ * (∑ i, ∫ x, ‖B.restoredForce η i x‖^(3/2:ℝ) ∂B.configurationLaw) +
          M.q*v^(3/2:ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp
      _ ≤ _ := by gcongr
  · exact spin_force_identity S i j k (g := fun x => P i x j)
      (fun _ hu => B.long_electronic_current η ha hH i j k hu) (B.graph t)

end ThermalCrystals.Interacting

namespace ThermalCrystals.Interacting
open ForceBalance

/-- **Uniform bound of the long-range part** of the electron–electron force, from the field energy
near an electron, the uniform bound of the tagged Hessian and the exponential moment of the count.
-/
theorem uniformLongPairForce_of_collar {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {𝒮 : StateFamily M β} (η : NeutralSmear) {a : ℝ} (ha : GreenSmear a η.profile)
    (collar : UniformCollarEnergy 𝒮 η (Metric.closedBall 0 (2*a)))
    (hessian : UniformTaggedHessian 𝒮) {c E : ℝ} (hc : 0 < c)
    (count : ∀ l (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ z : Phys,
      (∫ x, Real.exp (c * (electronCount (N := M.q*l^3)
        (torusBall (Λ.supercell l hl) z a) x)^(5/4:ℝ)) ∂B.configurationLaw) ≤ E) :
    UniformLongPairForce 𝒮 η := by
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨U,_,reg⟩ := spin_density_of_intensive_hessian Λ M H
  obtain ⟨Mη,hMη⟩ := η.smooth.continuous.bddAbove_range_of_hasCompactSupport η.compact
  obtain ⟨C,restored⟩ := intensive_restored_moment η ha collar
    (Mη^4 * ((Nat.factorial 4 * Real.exp (2*c) / c^4) * E)).toNNReal
  obtain ⟨Gp,hGp,_⟩ := periodicGreen_exists Λ
  obtain ⟨v,hv⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_smoothNuclearGradient M hGp η ha).continuousOn
  obtain ⟨l₀,chart⟩ := ForceBalance.eventual_collision_chart Λ ha.radius_pos.le
  use 3*(Real.sqrt U.toNNReal*(Real.sqrt 2*(C + M.q*v^(3/2:ℝ)))/Λ.vol)^(2/3:ℝ)
  filter_upwards [hH, eventually_ge_atTop l₀] with l h hl₀ hl B hB S
  obtain ⟨summ,bd⟩ := h hl B hB
  obtain ⟨D,_,ae,bound,_⟩ := reg B Finset.univ summ bd
  obtain ⟨electronic, mem, le, rows⟩ := B.long_spin_force S η ha hGp (fun y => hv y (mem_univ y))
    (restored l hl B hB fun p => (B.smearWindow_fourth_moment η ha le_rfl _ (chart l hl₀ hl)
      (fun v => hMη ⟨v, rfl⟩) hc (count l hl B hB) p).trans (Real.le_coe_toNNReal _))
    (B.spinDensity_univ ▸ ae.mono fun x hx => hx ▸ (le_abs_self _).trans (bound x))
  exact ⟨electronic, mem, le, fun m _ => rows m⟩

end ThermalCrystals.Interacting
