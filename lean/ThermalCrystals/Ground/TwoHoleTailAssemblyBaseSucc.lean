import ThermalCrystals.Ground.TwoHoleTailAssemblyPadPays
import ThermalCrystals.Ground.PartialWaveGradientLinearity
import ThermalCrystals.Ground.HilbertSobolevCutoff
import ThermalCrystals.Ground.SobolevTraceBase
import ThermalCrystals.Ground.PartialWaveRadialGradientBase

/-!
# The base slot of a nonempty word is paid inside the induction

For a word `v :: w`, the column satisfies `E(column (v::w)) = v.ofGradient (dx w)`, and the
conormal coefficients are at most `‖x‖`. On the support of a cutoff `ψ` (radius at most one),
`ψ T E(column (v::w))` is thus dominated by `ψ T ∇(E column w)`, and the product rule gives
`ψ T ∇u = ∇(ψ T u) − (∇ψ) T u`. The first term is the x-energy of a base section of `w` with
cutoff `ψ` and operator `T`; the second is the mass of `w` under a wider cutoff `ψ₂` and operator
`T₂` (`|∇ψ| ≤ c₀ ψ₂`, `‖T h‖² ≤ B₂ ‖T₂ h‖²`). Both are shorter-word quantities
(`pays_base_successor`). The masses are paid by energies when the cutoff stays in the unit ball
(`mass_le_energy_of_supp`), and the payment passes to the per-pad infima
(`pays_secEnergy_successor`).
-/

noncomputable section

open MeasureTheory Filter Topology Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ}
  {A : AngularEnergyFibre H Q ny}

/-- A section whose cutoff stays in the unit ball has mass at most its energy. -/
theorem mass_le_energy_of_supp {k : ℕ} {a δ : ℝ} (D : AngularEnergySection A k a δ) (ha : 0 ≤ a)
    (hδ : 0 < δ) (supp : ∀ r, D.χ r ≠ 0 → r ≤ 1) : D.mass ≤ D.energy := by
  have h := D.mass_split ha hδ one_pos
  have ho : D.outerMass 1 = 0 := by
    unfold AngularEnergySection.outerMass
    apply setIntegral_eq_zero_of_ae_eq_zero
    have hs : (volume : Measure Phys) (sphere (0:Phys) 1) = 0 := Measure.addHaar_sphere _ _ _
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with x hx hx1
    have hx1' : (1:ℝ) ≤ ‖x‖ := hx1
    have hlt : 1 < ‖x‖ := lt_of_le_of_ne hx1' (fun e => hx (by simp [e]))
    have hχ : D.χ ‖x‖ = 0 := by
      by_contra hc; linarith [supp _ hc]
    simp [AngularEnergySection.bare, localizedTail, hχ]
  rw [ho] at h
  simp only [one_pow, one_mul, Real.one_rpow, mul_zero, add_zero] at h
  linarith [invEnergy_le_energy D]

omit [TopologicalSpace.SeparableSpace H] in
theorem xEnergy_le_energy {k : ℕ} {a δ : ℝ} (D : AngularEnergySection A k a δ) : D.xEnergy ≤ D.energy := by
  have h2 : 0 ≤ D.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ D.yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ D.formEnergy := integral_nonneg fun _ => sq_nonneg _
  unfold AngularEnergySection.energy; linarith

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The conormal derivative of a gradient commutes with a bounded operator. -/
theorem ofGradient_map (V : ConormalGenerator) (T : H →L[ℂ] H) (g : Fin 3 → Phys → H) (x : Phys) :
    T (V.ofGradient g x) = V.ofGradient (fun j y => T (g j y)) x := by
  simp only [ConormalGenerator.ofGradient, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (T.restrictScalars ℝ).map_smul _ _

omit [TopologicalSpace.SeparableSpace H] in
/-- The weighted localized base tail is the cut-off column. -/
theorem weighted_base_ae {δ : ℝ} (D : AngularEnergySection A 0 0 δ) :
    D.weighted =ᵐ[μ] fun x => (D.χ ‖x‖ : ℂ) • D.J (D.u x) := by
  have h0 : angularTail 0 D.u = D.u := by simp [angularTail]
  filter_upwards [D.J.coeFn_compLp D.u] with x hx
  simp only [AngularEnergySection.weighted, localizedTail, h0, angularWeight_zero, one_mul, hx]

omit [TopologicalSpace.SeparableSpace H] in
/-- **Base payment of a successor word.** -/
theorem pays_base_successor {δ : ℝ} (V : ConormalGenerator) {u u' : Lp H 2 μ} {g : Fin 3 → Lp H 2 μ}
    (hg : HasHilbertWeakGradient u (fun j => g j))
    (succ : ⇑u' =ᵐ[μ] V.ofGradient (fun j => g j))
    (D D₂ : AngularEnergySection A 0 0 δ) (hu : D.u = u) (hu₂ : D₂.u = u)
    {T T₂ : H →L[ℂ] H} {ψ ψ₂ : ℝ → ℝ} (hJ : D.J = T) (hJ₂ : D₂.J = T₂) (hχ : D.χ = ψ) (hχ₂ : D₂.χ = ψ₂)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => ψ ‖x‖)) (compact : HasCompactSupport (fun x : Phys => ψ ‖x‖))
    (supp : ∀ r, ψ r ≠ 0 → r ≤ 1)
    {c₀ B₂ : ℝ}
    (hder : ∀ x j, |fderiv ℝ (fun z : Phys => ψ ‖z‖) x (EuclideanSpace.single j 1)| ≤ c₀ * |ψ₂ ‖x‖|)
    (hval : ∀ h, ‖T h‖^2 ≤ B₂ * ‖T₂ h‖^2) :
    Pays (fun r => ψ r * angularWeight 0 δ r) T (angularTail 0 u')
      (2 * D.xEnergy + 6 * (c₀^2 * B₂) * D₂.mass) := by
  subst hJ hJ₂ hχ hχ₂ hu
  have hw2 := weighted_base_ae D₂
  rw [hu₂] at hw2
  set u := D.u
  set T := D.J
  set ψ := D.χ
  -- the product-rule gradient of `ψ T u`
  let d : Fin 3 → Phys → ℝ := fun j x => fderiv ℝ (fun z : Phys => ψ ‖z‖) x (EuclideanSpace.single j 1)
  let G : Fin 3 → Phys → H := fun j x => d j x • T (u x) + ψ ‖x‖ • T (g j x)
  have uli : LocallyIntegrable (fun x => T (u x)) μ :=
    (T.comp_memLp u).locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have gli : ∀ j, LocallyIntegrable (fun x => T (g j x)) μ :=
    fun j => (T.comp_memLp (g j)).locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have prod : HasHilbertWeakGradient (fun x => ψ ‖x‖ • T (u x)) G := by
    have hT := (hasHilbertWeakGradientN_three_iff.mpr hg).map_clm
      ((Lp.memLp u).locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2)) (fun j => (Lp.memLp (g j)).locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2))
      (T.restrictScalars ℝ)
    exact hasHilbertWeakGradientN_three_iff.mp (hT.smooth_smul uli gli smooth)
  have Gli : ∀ j, LocallyIntegrable (G j) μ := fun j =>
    ((uli.integrable_smul_left_of_hasCompactSupport
      ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const) (HasCompactSupport.fderiv_apply ℝ compact _)).add
      ((gli j).integrable_smul_left_of_hasCompactSupport smooth.continuous compact)).locallyIntegrable
  have weq : D.weighted =ᵐ[μ] fun x => ψ ‖x‖ • T (u x) := by
    filter_upwards [weighted_base_ae D] with x hx
    rw [hx]; exact (Complex.coe_smul _ _)
  have dxeq : ∀ j, D.dx j =ᵐ[μ] G j := fun j =>
    weakGradientN_unique weq (fun i => (D.dx_mem i).locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2)) Gli
      (hasHilbertWeakGradientN_three_iff.mpr D.dx_weak) (hasHilbertWeakGradientN_three_iff.mpr prod) j
  -- the pointwise bound
  have point : ∀ᵐ x ∂μ, (ψ ‖x‖)^2 * ‖T (u' x)‖^2 ≤
      2 * ∑ j, ‖D.dx j x‖^2 + 6 * (c₀^2 * B₂) * ‖D₂.weighted x‖^2 := by
    filter_upwards [succ, hw2, ae_all_iff.mpr dxeq] with x hs hw₂ hdx
    have hsplit : ∀ j, ψ ‖x‖ • T (g j x) = D.dx j x - d j x • T (u x) := fun j => by
      rw [hdx j]; simp only [G]; abel
    have hgrad : ‖T (u' x)‖^2 ≤ ‖x‖^2 * ∑ j, ‖T (g j x)‖^2 := by
      rw [hs, ofGradient_map]; exact V.ofGradient_sq_le _ x
    have hmass₂ : ‖D₂.weighted x‖^2 = (D₂.χ ‖x‖)^2 * ‖D₂.J (u x)‖^2 := by
      rw [hw₂, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hj : ∀ j, ‖ψ ‖x‖ • T (g j x)‖^2 ≤ 2 * ‖D.dx j x‖^2 + 2 * (c₀^2 * B₂) * ((D₂.χ ‖x‖)^2 * ‖D₂.J (u x)‖^2) := by
      intro j
      rw [hsplit j]
      have t1 := norm_sub_le (D.dx j x) (d j x • T (u x))
      have t2 : ‖d j x • T (u x)‖^2 ≤ c₀^2 * B₂ * ((D₂.χ ‖x‖)^2 * ‖D₂.J (u x)‖^2) := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow]
        have e1 := pow_le_pow_left₀ (abs_nonneg _) (hder x j) 2
        rw [mul_pow, sq_abs (D₂.χ ‖x‖)] at e1
        calc |d j x|^2 * ‖T (u x)‖^2 ≤ (c₀^2 * (D₂.χ ‖x‖)^2) * (B₂ * ‖D₂.J (u x)‖^2) :=
              mul_le_mul e1 (hval _) (sq_nonneg _) (by positivity)
          _ = _ := by ring
      nlinarith [norm_nonneg (D.dx j x), norm_nonneg (d j x • T (u x)), norm_nonneg (D.dx j x - d j x • T (u x)),
        sq_nonneg (‖D.dx j x‖ - ‖d j x • T (u x)‖)]
    have hsum : ∑ j, ‖ψ ‖x‖ • T (g j x)‖^2 ≤
        2 * ∑ j, ‖D.dx j x‖^2 + 6 * (c₀^2 * B₂) * ((D₂.χ ‖x‖)^2 * ‖D₂.J (u x)‖^2) := by
      calc ∑ j, ‖ψ ‖x‖ • T (g j x)‖^2 ≤ ∑ j : Fin 3, (2 * ‖D.dx j x‖^2 +
            2 * (c₀^2 * B₂) * ((D₂.χ ‖x‖)^2 * ‖D₂.J (u x)‖^2)) := Finset.sum_le_sum fun j _ => hj j
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
    have hleft : (ψ ‖x‖)^2 * ‖T (u' x)‖^2 ≤ ∑ j, ‖ψ ‖x‖ • T (g j x)‖^2 := by
      have e : ∑ j, ‖ψ ‖x‖ • T (g j x)‖^2 = (ψ ‖x‖)^2 * ∑ j, ‖T (g j x)‖^2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [e]
      by_cases h0 : ψ ‖x‖ = 0
      · simp [h0]
      · have hx1 : ‖x‖^2 ≤ 1 := by
          have := supp _ h0
          nlinarith [norm_nonneg x]
        have hS : 0 ≤ ∑ j, ‖T (g j x)‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc (ψ ‖x‖)^2 * ‖T (u' x)‖^2 ≤ (ψ ‖x‖)^2 * (‖x‖^2 * ∑ j, ‖T (g j x)‖^2) :=
              mul_le_mul_of_nonneg_left hgrad (sq_nonneg _)
          _ ≤ (ψ ‖x‖)^2 * (1 * ∑ j, ‖T (g j x)‖^2) := by gcongr
          _ = _ := by ring
    rw [hmass₂]
    exact hleft.trans hsum
  -- integrate
  intro f B hB f0 fm bound
  have i1 : Integrable (fun x => ∑ j, ‖D.dx j x‖^2) μ :=
    integrable_finsetSum _ fun j _ => (D.dx_mem j).integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun x => ‖D₂.weighted x‖^2) μ :=
    D₂.weighted_mem.integrable_norm_pow (by norm_num)
  have i3 : Integrable (fun x => B * (2 * ∑ j, ‖D.dx j x‖^2 + 6 * (c₀^2 * B₂) * ‖D₂.weighted x‖^2)) μ :=
    ((i1.const_mul 2).add (i2.const_mul _)).const_mul B
  have hle : f ≤ᵐ[μ] fun x => B * (2 * ∑ j, ‖D.dx j x‖^2 + 6 * (c₀^2 * B₂) * ‖D₂.weighted x‖^2) := by
    filter_upwards [bound, point] with x hb hp
    refine hb.trans ?_
    have h0 : angularTail 0 u' = u' := by simp [angularTail]
    rw [h0, angularWeight_zero, mul_one]
    exact mul_le_mul_of_nonneg_left hp hB
  calc ∫ x, f x ≤ ∫ x, B * (2 * ∑ j, ‖D.dx j x‖^2 + 6 * (c₀^2 * B₂) * ‖D₂.weighted x‖^2) :=
        integral_mono_of_nonneg (.of_forall f0) i3 hle
    _ = B * (2 * D.xEnergy + 6 * (c₀^2 * B₂) * D₂.mass) := by
        rw [integral_const_mul, integral_add (i1.const_mul 2) (i2.const_mul _), integral_const_mul,
          integral_const_mul]
        rfl

end ThermalCrystals.Ground.ColumnEngine
