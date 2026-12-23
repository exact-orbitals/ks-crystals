module

public import ThermalCrystals.Ground.AngularCoercivity

/-! # Angular tails, Hardy energy, and the fixed exterior mass -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Apply the spectator operator to the tail that removes all degrees below `k`.
The radial cutoff depends on physical radius and can include the other tag's cutoff. -/
def localizedTail (k : ℕ) (u : Lp H 2 (volume : Measure Phys)) (J : H →L[ℂ] H)
    (χ : ℝ → ℝ) (x : Phys) : H := (χ ‖x‖ : ℂ) • J.compLp (angularTail k u) x

/-- The bounded radial cutoff and spectator operator preserve every low-degree cancellation. -/
theorem localizedTail_orthogonal (k : ℕ) (u : Lp H 2 (volume : Measure Phys)) (J : H →L[ℂ] H)
    (χ : ℝ → ℝ) (hf : MemLp (localizedTail k u J χ) 2 (volume : Measure Phys)) :
    ∀ d < k, angularProj d (hf.toLp _) = 0 := by
  intro d hd
  let v := J.compLp (angularTail k u)
  let φ (r : ℝ) : ℂ := (χ r : ℝ)
  have hz : angularProj d v = 0 := by
    simp [v,angularProj_compLp,angularProj_angularTail,hd]
    exact (J.compLpL 2 (volume : Measure Phys)).map_zero
  have hzero : (fun x : Phys => φ ‖x‖ • (angularProj d v x)) =ᵐ[volume] 0 := by
    rw [hz]
    filter_upwards with x
    simp
  have hlow : MemLp (fun x : Phys => φ ‖x‖ • (angularProj d v x)) 2 (volume : Measure Phys) :=
    (MemLp.zero (μ := volume)).ae_eq hzero.symm
  have hφ : MemLp (fun x : Phys => φ ‖x‖ • v x) 2 (volume : Measure Phys) := hf
  have eq := angularProj_radial_smul d φ v hφ hlow
  have ht : hφ.toLp _ = hf.toLp _ := rfl
  rw [←ht,eq]
  apply Lp.ext
  exact hlow.coeFn_toLp.trans (hzero.trans (Lp.coeFn_zero H 2 (volume : Measure Phys)).symm)

/-- The sharp Hardy bound on the localized angular tail. -/
theorem localizedTail_hardy [TopologicalSpace.SeparableSpace H] (k : ℕ) (u : Lp H 2 (volume : Measure Phys)) (J : H →L[ℂ] H)
    (χ : ℝ → ℝ) (hf : MemLp (localizedTail k u J χ) 2 (volume : Measure Phys))
    {g : Fin 3 → Phys → H} (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys))
    (hw : HasHilbertWeakGradient (localizedTail k u J χ) g) :
    Integrable (fun x => ‖localizedTail k u J χ x‖^2 / ‖x‖^2) (volume : Measure Phys) ∧
      (∫ x, ‖localizedTail k u J χ x‖^2/‖x‖^2) ≤ ((k+1/2:ℝ)⁻¹^2)*∫ x, ∑ j, ‖g j x‖^2 :=
  angular_hardy_integral k hf hg hw (localizedTail_orthogonal k u J χ hf)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Regularized mass splitting in an arbitrary physical chart. The exterior is the
entire fixed set `ρ ≤ r`, including the region where all chart cutoffs equal one. -/
theorem angularWeight_mass_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {r : Ω → ℝ} (hr : Measurable r) (hn : ∀ᵐ w ∂μ, 0 < r w) (F : Ω → H)
    {a δ ρ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hρ : 0 < ρ) :
    (∫⁻ w, ENNReal.ofReal ((angularWeight a δ (r w))^2 * ‖F w‖^2) ∂μ) ≤
      ENNReal.ofReal (ρ^2)*(∫⁻ w, ENNReal.ofReal ((angularWeight a δ (r w))^2 * ‖F w‖^2 / (r w)^2) ∂μ) +
      ENNReal.ofReal (ρ^(-2*a))*(∫⁻ w in {w | ρ ≤ r w}, ENNReal.ofReal (‖F w‖^2) ∂μ) := by
  let E := {w | ρ ≤ r w}
  have hE : MeasurableSet E := measurableSet_le measurable_const hr
  let D (w : Ω) := (angularWeight a δ (r w))^2 * ‖F w‖^2
  have hn' : (∫⁻ w in Eᶜ, ENNReal.ofReal (D w) ∂μ) ≤ ENNReal.ofReal (ρ^2)*
      ∫⁻ w, ENNReal.ofReal (D w/(r w)^2) ∂μ := by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
    filter_upwards [ae_restrict_mem hE.compl,ae_restrict_of_ae hn] with w hw hp
    have hsmall : r w < ρ := lt_of_not_ge hw
    rw [←ENNReal.ofReal_mul (sq_nonneg ρ)]
    apply ENNReal.ofReal_le_ofReal
    rw [←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hp),mul_comm (D w)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by dsimp [D]; positivity)
  have ho : (∫⁻ w in E, ENNReal.ofReal (D w) ∂μ) ≤ ENNReal.ofReal (ρ^(-2*a))*
      ∫⁻ w in E, ENNReal.ofReal (‖F w‖^2) ∂μ := by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hE
    intro w hw
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := pow_le_pow_left₀ (angularWeight_pos a hδ _).le (angularWeight_le_of_le a ha δ hρ hw) 2
    rw [←Real.rpow_natCast (ρ^(-a)),←Real.rpow_mul hρ.le] at h
    convert h using 2
    ring
  change (∫⁻ w, ENNReal.ofReal (D w) ∂μ) ≤ _
  rw [←lintegral_add_compl (fun w => ENNReal.ofReal (D w)) hE]
  simpa only [add_comm] using add_le_add ho hn'

end ThermalCrystals.Ground.ColumnRegularity
