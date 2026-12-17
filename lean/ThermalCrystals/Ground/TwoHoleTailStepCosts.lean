import ThermalCrystals.Ground.GenericConormalPaddedTransition
import ThermalCrystals.Ground.GenericAngularPhysicalForm
import ThermalCrystals.Ground.GenericAngularChartTest
import ThermalCrystals.Ground.GenericConormalLocalQuotientEnergy
import ThermalCrystals.Ground.PhysicalConormalScalarRow

/-!
# The Lemma E costs paid by the padded preceding degree

Lemma E (`angular_energy_of_row`) bounds the regularized energy at degree `k+1` by four
cutoff costs: the spectator IMS loss, the radial transition, the transverse (y) cutoff
cost and the outer mass. Each is an integral of the target's next tail against the
stronger weight `w_{a_{k+1}}` and a cutoff or a cutoff derivative.

If a preceding section `D'` at degree `k` has a wider radial cutoff and a wider spectator
operator, every one of these costs is a multiple of `D'.invEnergy`
(`angularRadialMass_predecessor`: `w_{a_{k+1}}² ≤ w_{a_k}²/r²` and `E_{k+1} ≤ E_k`).
At the first weighted degree the same costs are paid by the unweighted base section's
mass and inverse-radius energy (`angularRadialMass_base`).

`angular_energy_paid_source_centered` treats a general source and retains the outer
mass and transition bound.
The constants are uniform in `δ`.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground.ColumnEngine
local notation "μ" => (volume : Measure Phys)

section core
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- A nonnegative integrand dominated pointwise by a radial mass integrand. -/
theorem integral_le_of_radialMass {f : Phys → ℝ} (f0 : ∀ x, 0 ≤ f x) (fm : AEStronglyMeasurable f μ)
    (wide : ℝ → ℝ) (v : Lp H 2 μ) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (bound : ∀ᵐ x ∂μ, f x ≤ B * ((wide ‖x‖)^2 * ‖v x‖^2))
    (mass : angularRadialMass wide v ≤ ENNReal.ofReal M) :
    ∫ x, f x ≤ B * M := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall f0) fm]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB hM)
  calc ∫⁻ x, ENNReal.ofReal (f x) ≤ ∫⁻ x, ENNReal.ofReal B * ENNReal.ofReal ((wide ‖x‖)^2 * ‖v x‖^2) := by
        apply lintegral_mono_ae
        filter_upwards [bound] with x hx
        rw [← ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal hx
    _ = ENNReal.ofReal B * angularRadialMass wide v := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal M := by gcongr
    _ = _ := (ENNReal.ofReal_mul hB).symm

/-- `X` pays every nonnegative integrand dominated by `wide² ‖T v‖²`, with the same factor. -/
def Pays (wide : ℝ → ℝ) (T : H →L[ℂ] H) (v : Lp H 2 μ) (X : ℝ) : Prop :=
  ∀ (f : Phys → ℝ) (B : ℝ), 0 ≤ B → (∀ x, 0 ≤ f x) → AEStronglyMeasurable f μ →
    (∀ᵐ x ∂μ, f x ≤ B * ((wide ‖x‖)^2 * ‖T (v x)‖^2)) → ∫ x, f x ≤ B * X

omit [CompleteSpace H] in
/-- The radial mass itself pays its dominated integrands. -/
theorem pays_radialMass (wide : ℝ → ℝ) (T : H →L[ℂ] H) (v : Lp H 2 μ) {X : ℝ} (hX : 0 ≤ X)
    (mass : angularRadialMass wide (T.compLp v) ≤ ENNReal.ofReal X) : Pays wide T v X := by
  intro f B hB f0 fm bound
  apply integral_le_of_radialMass f0 fm wide (T.compLp v) hB hX _ mass
  filter_upwards [bound, T.coeFn_compLp v] with x hx hj
  rwa [hj]

theorem weight_continuous (a : ℝ) {δ : ℝ} (hδ : 0 < δ) : Continuous (angularWeight a δ) :=
  continuous_iff_continuousAt.mpr fun r => (angularWeight_deriv a hδ r).continuousAt

end core

namespace AngularEnergySection
variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q] {n : ℕ}
  {A : AngularEnergyFibre H Q n} {ε δ : ℝ}

/-- **Predecessor payment.** An integrand dominated by the stronger weight, the wider
cutoff and the wider spectator operator on the next tail is paid by the inverse-radius
energy of the preceding section. -/
theorem pays_previous_inv {k : ℕ} (D : AngularEnergySection A k (angularExponent k ε) δ)
    (hδ : 0<δ) (hχ : Measurable D.χ) (pos : ∀ r, 0≤D.χ r) :
    Pays (fun r => D.χ r * angularWeight (angularExponent (k+1) ε) δ r) D.J
      (angularTail (k+1) D.u) D.invEnergy := by
  intro f B hB f0 fm bound
  have prev := angularRadialMass_predecessor k ε hδ D.χ hχ pos D.J D.u
  rw [D.invEnergy_radialMass] at prev
  apply integral_le_of_radialMass f0 fm _ (D.J.compLp (angularTail (k+1) D.u)) hB
    (integral_nonneg fun x => div_nonneg (sq_nonneg _) (sq_nonneg _)) _ prev
  filter_upwards [bound, D.J.coeFn_compLp (angularTail (k+1) D.u)] with x hx hj
  rwa [hj]

/-- **Base payment.** At the first weighted degree the dominated integrand is paid by
the unweighted section's mass and inverse-radius energy. -/
theorem pays_base (D : AngularEnergySection A 0 0 δ) (hδ : 0<δ) (hε : 0<ε) (he : ε<1/4)
    (hχ : Measurable D.χ) :
    Pays (fun r => D.χ r * angularWeight (angularExponent 0 ε) δ r) D.J
      (angularTail 0 D.u) (D.mass + D.invEnergy) := by
  intro f B hB f0 fm bound
  have base := angularRadialMass_base hε he hδ D.χ hχ (D.J.compLp (angularTail 0 D.u))
  have inv := D.invEnergy_radialMass
  simp only [angularWeight,neg_zero,zero_div,Real.rpow_zero,mul_one] at inv
  rw [D.unweighted_mass_radialMass,inv] at base
  have pos₀ : 0≤D.mass := integral_nonneg (fun x : Phys => sq_nonneg _)
  have pos₁ : 0≤D.invEnergy := integral_nonneg (fun x : Phys => div_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [←ENNReal.ofReal_add pos₀ pos₁] at base
  apply integral_le_of_radialMass f0 fm _ (D.J.compLp (angularTail 0 D.u)) hB (add_nonneg pos₀ pos₁) _ base
  filter_upwards [bound, D.J.coeFn_compLp (angularTail 0 D.u)] with x hx hj
  rwa [hj]

omit [TopologicalSpace.SeparableSpace H] in
/-- **Outer mass.** The bare exterior mass of a target section is paid like its cutoff. -/
theorem outerMass_le_of_pays {Q' : Type*} [NormedAddCommGroup Q'] [NormedSpace ℂ Q']
    {A' : AngularEnergyFibre H Q' n} {k : ℕ} {a δ : ℝ} (Dt : AngularEnergySection A' k a δ)
    (T : H →L[ℂ] H) {wide : ℝ → ℝ} {K B X : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hval : ∀ h, ‖Dt.J h‖^2 ≤ B * ‖T h‖^2) (cut : ∀ r, 0 ≤ r → (Dt.χ r)^2 ≤ K * (wide r)^2)
    (pay : Pays wide T (angularTail k Dt.u) X) (ρ : ℝ) : Dt.outerMass ρ ≤ (K*B) * X := by
  have integ := (memLp_two_iff_integrable_sq_norm Dt.bare_mem.aestronglyMeasurable).mp Dt.bare_mem
  change Integrable (fun x => ‖Dt.bare x‖^2) μ at integ
  unfold outerMass
  apply (setIntegral_le_integral integ (.of_forall fun _ => sq_nonneg _)).trans
  apply pay _ _ (mul_nonneg hK hB) (fun x => sq_nonneg _) integ.aestronglyMeasurable
  filter_upwards [Dt.J.coeFn_compLp (angularTail k Dt.u)] with x hj
  simp only [bare, localizedTail, hj, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  calc _ ≤ (K * (wide ‖x‖)^2) * (B * ‖T (angularTail k Dt.u x)‖^2) :=
        mul_le_mul (cut _ (norm_nonneg _)) (hval _) (sq_nonneg _) (mul_nonneg hK (sq_nonneg _))
    _ = _ := by ring

end AngularEnergySection

/-- On the unit chart, a cutoff inside a wider one is a bounded multiple of the wider one
times any regularized angular weight with `δ ≤ 1`. -/
theorem cut_sq_le_weighted {χ χ' : ℝ → ℝ} (cut : ∀ r, |χ r| ≤ χ' r) (supp : ∀ r, χ r ≠ 0 → r ≤ 1)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (r : ℝ) (hr : 0 ≤ r) :
    (χ r)^2 ≤ (2:ℝ)^a * (χ' r * angularWeight a δ r)^2 := by
  by_cases z : χ r = 0
  · rw [z, zero_pow two_ne_zero]; positivity
  have r1 := supp r z
  have base : 0 < r^2+δ^2 := by positivity
  have hw : (angularWeight a δ r)^2 = (r^2+δ^2)^(-a) := by
    unfold angularWeight
    rw [← Real.rpow_natCast, ← Real.rpow_mul base.le]
    congr 1
    push_cast
    ring
  have le2 : r^2+δ^2 ≤ 2 := by nlinarith
  have h2 : (2:ℝ)^(-a) ≤ (r^2+δ^2)^(-a) := Real.rpow_le_rpow_of_nonpos base le2 (by linarith)
  have one : 1 ≤ (2:ℝ)^a * (r^2+δ^2)^(-a) := by
    calc (1:ℝ) = (2:ℝ)^a * (2:ℝ)^(-a) := by rw [← Real.rpow_add two_pos]; simp
      _ ≤ _ := by gcongr
  have sq : (χ r)^2 ≤ (χ' r)^2 := by
    rw [← sq_abs (χ r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (cut r) 2
  calc (χ r)^2 ≤ (χ' r)^2 := sq
    _ ≤ (χ' r)^2 * ((2:ℝ)^a * (r^2+δ^2)^(-a)) := le_mul_of_one_le_right (sq_nonneg _) one
    _ = _ := by rw [mul_pow, hw]; ring

section costs
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

omit [CompleteSpace H] in
theorem spectator_tail_ae (G : AngularChartDomain F Q H n) (k : ℕ) (u : Lp F 2 μ) :
    ⇑(angularTail k (G.spectator.compLp u)) =ᵐ[μ] fun x => G.spectator (angularTail k u x) := by
  rw [angularTail_compLp_between]
  exact G.spectator.coeFn_compLp _

omit [CompleteSpace Q] in
theorem kinetic_tail_ae (G : AngularChartDomain F Q H n) (k : ℕ) (u : Lp F 2 μ) :
    ⇑(angularTail k (G.kinetic.compLp u)) =ᵐ[μ] fun x => G.kinetic (angularTail k u x) := by
  rw [angularTail_compLp_between]
  exact G.kinetic.coeFn_compLp _

/-- **IMS loss.** If the summed spectator derivatives of the chart form are dominated by a
wider spectator operator, the loss is paid like that operator's weighted tail mass. The bound
is summed over all spectator directions, so it does not grow with their number. -/
theorem loss_le_of_pays (G : AngularChartDomain F Q H n) (J : G.Mask) {U : Set Phys} {k' m : ℕ}
    {σ C₁ C₂ : ℝ} (A : J.ChartForm U k' m σ C₁ C₂) (k : ℕ) (u : Lp F 2 μ) {g wide : ℝ → ℝ}
    (hg : Measurable g) {G₀ : ℝ} (hgb : ∀ x : Phys, |g ‖x‖| ≤ G₀)
    (cut : ∀ r, (g r)^2 ≤ (wide r)^2) (T : H →L[ℂ] H) {B X : ℝ} (hB : 0 ≤ B)
    (der : ∀ f, (∑ i, ‖A.derivative i f‖^2) ≤ B * ‖T (G.embed f)‖^2)
    (pay : Pays wide T (angularTail k (G.kinetic.compLp u)) X) :
    A.loss k u g ≤ B * X := by
  unfold AngularChartDomain.Mask.ChartForm.loss
  let p := angularTail k (G.spectator.compLp u)
  let f := fun (i : Fin m) (x : Phys) => ‖g ‖x‖ • A.derivative i (p x)‖^2
  have fm (i : Fin m) : AEStronglyMeasurable (f i) μ :=
    ((hg.comp measurable_norm).aestronglyMeasurable.smul
      ((A.derivative i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).norm.pow 2
  have fi (i : Fin m) : Integrable (f i) μ := by
    have pm := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p)).mp (Lp.memLp p)
    refine (pm.const_mul ((G₀*‖A.derivative i‖)^2)).mono' (fm i) (.of_forall fun x => ?_)
    simp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs]
    have h1 := (A.derivative i).le_opNorm (p x)
    have h2 : |g ‖x‖| * ‖A.derivative i (p x)‖ ≤ G₀*‖A.derivative i‖*‖p x‖ := by
      calc _ ≤ G₀ * (‖A.derivative i‖*‖p x‖) :=
            mul_le_mul (hgb x) h1 (norm_nonneg _) ((abs_nonneg _).trans (hgb x))
        _ = _ := by ring
    calc (|g ‖x‖| * ‖A.derivative i (p x)‖)^2 ≤ (G₀*‖A.derivative i‖*‖p x‖)^2 :=
          pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) h2 2
      _ = _ := by ring
  change (∑ i, ∫ x, f i x) ≤ _
  rw [← integral_finsetSum _ (fun i _ => fi i)]
  apply pay _ B hB (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
  · exact (integrable_finsetSum _ fun i _ => fi i).aestronglyMeasurable
  · filter_upwards [spectator_tail_ae G k u, kinetic_tail_ae G k u] with x hs hk
    simp only [p]
    rw [hs, hk]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
    calc (g ‖x‖)^2 * (∑ i, ‖A.derivative i (G.spectator (angularTail k u x))‖^2)
        ≤ (wide ‖x‖)^2 * (B * ‖T (G.embed (G.spectator (angularTail k u x)))‖^2) :=
          mul_le_mul (cut _) (der _) (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by simp only [AngularChartDomain.kinetic, ContinuousLinearMap.comp_apply]; ring

omit [CompleteSpace H] in
/-- **Radial transition.** The weighted cutoff derivative on the target's tail is paid
like a wider operator's tail mass. -/
theorem transition_le_of_pays (S T : H →L[ℂ] H) (v : Lp H 2 μ) {a δ : ℝ} (hδ : 0 < δ) (χ : ℝ → ℝ)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖)) {wide : ℝ → ℝ} {c B X : ℝ} (hB : 0 ≤ B)
    (hval : ∀ h, ‖S h‖^2 ≤ B * ‖T h‖^2)
    (hder : ∀ x j, |angularWeight a δ ‖x‖ * fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1)|
      ≤ c * |wide ‖x‖|)
    (pay : Pays wide T v X) :
    radialTransitionCost (fun x => S (v x)) a δ χ ≤ (3*(c^2*B)) * X := by
  unfold radialTransitionCost
  have cB : 0 ≤ c^2*B := mul_nonneg (sq_nonneg c) hB
  have each (j : Fin 3) : (∫ x : Phys, ‖(angularWeight a δ ‖x‖ *
      fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1)) • S (v x)‖^2) ≤ (c^2*B) * X := by
    apply pay _ _ cB (fun x => sq_nonneg _)
    · have hc : Continuous fun x : Phys => angularWeight a δ ‖x‖ *
          fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1) :=
        ((weight_continuous a hδ).comp continuous_norm).mul
          ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
      exact (hc.aestronglyMeasurable.smul
        (S.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))).norm.pow 2
    · filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hder x j) 2
      rw [mul_pow, sq_abs (wide ‖x‖)] at h1
      calc _ ≤ (c^2 * (wide ‖x‖)^2) * (B * ‖T (v x)‖^2) :=
            mul_le_mul h1 (hval _) (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = _ := by ring
  calc _ ≤ ∑ _j : Fin 3, (c^2*B) * X := Finset.sum_le_sum fun j _ => each j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit [CompleteSpace H] in
/-- **Transverse cutoff.** Dominated y-cutoff derivatives are paid like the wider operator. -/
theorem transverse_le_of_pays (der : Fin n → H →L[ℂ] H) (T : H →L[ℂ] H) (v : Lp H 2 μ)
    (p : Phys → H) (hp : p =ᵐ[μ] ⇑v) {g wide : ℝ → ℝ} (hg : Measurable g)
    (cut : ∀ r, (g r)^2 ≤ (wide r)^2) {B X : ℝ} (hB : 0 ≤ B)
    (pad : ∀ j f, ‖der j f‖^2 ≤ B * ‖T f‖^2) (pay : Pays wide T v X) :
    angularTransverseCost p g der ≤ ((n:ℝ)*B) * X := by
  unfold angularTransverseCost
  have each (j : Fin n) : (∫ x : Phys, ‖g ‖x‖ • der j (p x)‖^2) ≤ B * X := by
    apply pay _ B hB (fun x => sq_nonneg _)
    · exact ((hg.comp measurable_norm).aestronglyMeasurable.smul
        ((der j).continuous.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable v).congr hp.symm))).norm.pow 2
    · filter_upwards [hp] with x hx
      rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      calc _ ≤ (wide ‖x‖)^2 * (B * ‖T (v x)‖^2) := mul_le_mul (cut _) (pad j _) (sq_nonneg _) (sq_nonneg _)
        _ = _ := by ring
  calc _ ≤ ∑ _j : Fin n, B * X := Finset.sum_le_sum fun j _ => each j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Lower modes.** The Taylor term of Lemma E at degree `k` is paid by the form energies of
the sections at the lower degrees `d < k` with the same mask and cutoff. -/
theorem lower_le_formEnergy (G : AngularChartDomain F Q H n) (J : G.Mask) (u : Lp F 2 μ)
    (χ : ℝ → ℝ) (hχ : Measurable χ) {ε δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    (D : ∀ d : Fin k, AngularEnergySection G.fibre d (angularExponent d ε) δ)
    (form : ∀ d, (D d).formRep =ᵐ[μ] fun x =>
      (angularWeight (angularExponent d ε) δ ‖x‖ * χ ‖x‖) • J.form (G.spectator (angularTail d u x))) :
    AngularChartDomain.Mask.ChartForm.lower (J:=J) k u χ ε δ ≤ ∑ d, (D d).formEnergy := by
  unfold AngularChartDomain.Mask.ChartForm.lower
  apply Finset.sum_le_sum
  intro d _
  let a := fun r => |angularWeight (angularExponent d ε) δ r * χ r|
  have ha : Measurable a := ((weight_continuous _ hδ).measurable.mul hχ).abs
  let P := J.form.compLp (angularProj d.val (G.spectator.compLp u))
  let V := J.form.compLp (angularTail d.val (G.spectator.compLp u))
  have sub := (angularRadialMass_subprojections a ha (fun r => abs_nonneg _) d.val
    (J.form.compLp (G.spectator.compLp u))).2
  rw [angularProj_compLp, angularTail_compLp] at sub
  have fe : angularRadialMass a V = ENNReal.ofReal (D d).formEnergy := by
    have integ := (memLp_two_iff_integrable_sq_norm (D d).form_mem.aestronglyMeasurable).mp (D d).form_mem
    unfold AngularEnergySection.formEnergy
    rw [ofReal_integral_eq_lintegral_ofReal integ (.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [form d, J.form.coeFn_compLp (angularTail d.val (G.spectator.compLp u)),
      spectator_tail_ae G d.val u] with x hf hv hs
    rw [hf, hv, hs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [fe] at sub
  have e0 : 0 ≤ (D d).formEnergy := integral_nonneg fun _ => sq_nonneg _
  have r := integral_le_of_radialMass (f := fun x : Phys => (angularWeight (angularExponent d.val ε) δ ‖x‖)^2 *
      ‖χ ‖x‖ • J.form (angularProj d.val (G.spectator.compLp u) x)‖^2)
    (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ a P zero_le_one e0 ?_ sub
  · simpa using r
  · exact (((weight_continuous _ hδ).comp continuous_norm).aestronglyMeasurable.pow 2).mul
      (((hχ.comp measurable_norm).aestronglyMeasurable.smul (J.form.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _))).norm.pow 2)
  · filter_upwards [J.form.coeFn_compLp (angularProj d.val (G.spectator.compLp u))] with x hp
    rw [hp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_mul]
    simp only [a, sq_abs, mul_pow]
    ring_nf
    rfl

end costs

section source
open scoped InnerProductSpace

/-- **Lemma E for an inhomogeneous row.** If the row of the column against every real test
and every twice-masked spectator vector is a continuous antilinear functional `source` of the
real product test, the energy section of the masked angular tail is bounded by `|source t|` at
the squared localized test `t`, plus the costs of `angular_energy_of_row`. -/
theorem angular_energy_of_row_source (k : ℕ) {a ε Zmax ζmax κmax σmax C₁ C₂ : ℝ}
    (ha : 0≤a) (hab : a<(k:ℝ)+1/2) (he : ε<1/4) (stage : k=0 ∨ a=angularExponent k ε)
    (hZmax : 0≤Zmax) (hζmax : 0≤ζmax) (hκmax : 0≤κmax) (hσmax : 0≤σmax) (hc₁ : 0≤C₁) (hc₂ : 0≤C₂) :
    ∃ ρ C : ℝ, 0<ρ ∧ ρ≤1 ∧ 0≤C ∧
    ∀ {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {n m : ℕ} {Z ζ κ σ : ℝ}, 0≤Z → Z≤Zmax → 0≤ζ → ζ≤ζmax → 0≤κ → κ≤κmax → 0≤σ → σ≤σmax →
      ∀ (G : AngularChartDomain F Q H n) (J : G.Mask) (vel : J.Velocity)
      {U O : Set Phys} (openU : IsOpen U) (_openO : IsOpen O) (_OU : O ⊆ U)
      {radius : ℝ} (_hr : 0≤radius) (_ballO : closedBall (0:Phys) radius ⊆ O)
      (A : J.ChartForm O k m σ C₁ C₂) (F₀ : ConormalChartForm F U)
      (_same : ∀ x∈O, F₀.val x=A.full x)
      (χ : ℝ → ℝ),
      ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) → HasCompactSupport (fun x : Phys => χ ‖x‖) →
      (∀ r>radius, χ r=0) → (∀ r>0, DifferentiableAt ℝ χ r) →
      ∀ (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ), HasHilbertWeakGradient (G.kinetic.compLp u) (fun j => du j) →
      ∀ source : ProductChartGraph 3 F H →L⋆[ℂ] ℂ,
      (∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ f,
        tagFormRow G.kinetic Z (F₀.addConstant openU
          (angularTransverseForm G.kinetic G.dy vel.derivative ζ κ)).val u φ (J.full (J.full f)) =
            source (realChartTensor G.kinetic hs hc (J.full (J.full f)))) →
      ∀ {δ : ℝ}, 0<δ →
      let g := fun r => angularWeight a δ r*χ r
      let v := angularTail k u
      ∃ (D : AngularEnergySection G.fibre k a δ) (t : ProductChartGraph 3 F H),
        D.u=G.kinetic.compLp u ∧ D.χ=χ ∧ D.J=J.value ∧
        (D.formRep =ᵐ[μ] fun x => g ‖x‖ • J.form (G.spectator (v x))) ∧
        (⇑t.1 =ᵐ[μ] fun x => (g ‖x‖)^2 • J.full (J.full (v x))) ∧
        t∈productChartCore G.kinetic O (fun f => f∈Set.range (J.full.comp J.full)) ∧
        D.energy ≤ C*(|(source t).re| + A.loss k u g/2 +
          (((k:ℝ)+1/2)/((k:ℝ)+1/2-a))*radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ χ/2 +
          angularTransverseCost (fun x => G.kinetic (v x)) g J.derivative + D.outerMass ρ +
          AngularChartDomain.Mask.ChartForm.lower (J:=J) k u χ ε δ) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,est⟩ := angular_energy_of_masked_equation k ha hab he stage
    hZmax hζmax hκmax hσmax hc₁ hc₂
  refine ⟨ρ,C,hρ,hρ1,hC,?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ n m Z ζ κ σ hZ zmax hζ vmax hκ kmax hσ smax G J vel U O openU openO OU
    radius hr ballO A F₀ same χ smooth compact vanishes diff u du weak source law δ hδ g v
  have smoothA := fun p q => A.continuous (G.spectator p) (G.spectator q)
  obtain ⟨L,action⟩ := exists_angular_physical_action A.full openO.measurableSet smoothA
    (C:=(‖A.frozen‖+C₁+C₂)*‖G.spectator‖^2) (by positivity) (A.full_cap hc₁ hc₂)
    G.kinetic G.dy vel.derivative u du weak Z ζ κ
  -- real scalar tests on `O`
  have real (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hO : tsupport φ⊆O)
      (a' : F) (ha' : a' ∈ Set.range (J.full.comp J.full)) :
      L (realChartTensor G.kinetic hs hc a')=source (realChartTensor G.kinetic hs hc a') := by
    obtain ⟨f,rfl⟩ := ha'
    change L (realChartTensor G.kinetic hs hc (J.full (J.full f))) =
      source (realChartTensor G.kinetic hs hc (J.full (J.full f)))
    let p := realChartTensor G.kinetic hs hc (J.full (J.full f))
    have val := (realChartTensor_spec G.kinetic hs hc (J.full (J.full f))).1
    have off : ∀ᵐ x ∂μ, x∉O → p.1 x=0 := val.mono fun x hx out => by
      rw [show p.1 x=φ x • _ from hx,image_eq_zero_of_notMem_tsupport (fun mem => out (hO mem)),zero_smul]
    rw [action p off]
    have agree : (∫ x : Phys, A.full x (p.1 x) (u x))=(∫ x : Phys, F₀.val x (p.1 x) (u x)) := by
      apply integral_congr_ae
      filter_upwards [off] with x out
      by_cases yes : x∈O
      · rw [same x yes]
      · simp [out yes]
    have matchAction : angularPhysicalAction A.full G.kinetic G.dy vel.derivative u du Z ζ κ p=
        angularPhysicalAction F₀.val G.kinetic G.dy vel.derivative u du Z ζ κ p := by
      simp only [angularPhysicalAction,agree]
    rw [matchAction,← conormal_scalar_energy_eq openU F₀ G.kinetic G.dy vel.derivative u du weak Z ζ κ hs hc
      (hO.trans OU) (J.full (J.full f)),law φ hs hc (hO.trans OU) f]
  have eq (φ : Phys → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hO : tsupport φ⊆O) (f : F) :
      let t := productChartTensor G.kinetic hs hc (J.full (J.full f))
      angularPhysicalAction A.full G.kinetic G.dy vel.derivative u du Z ζ κ t=
        source t := by
    intro t
    have val := productChartTensor_spec G.kinetic hs hc (J.full (J.full f))
    have off : ∀ᵐ x ∂μ, x∉O → t.1 x=0 := val.1.mono fun x hx out => by
      dsimp only at hx
      rw [show t.1 x=_ from hx,image_eq_zero_of_notMem_tsupport (fun h => out (hO h)),zero_smul]
    exact (action t off).symm.trans
      (complex_product_action_of_real G.kinetic L source real φ hs hc hO (J.full (J.full f)) ⟨f,rfl⟩)
  obtain ⟨D,t,urep,chi,mask,form,mem,trep,_,bound⟩ := est hZ zmax hζ vmax hκ kmax hσ smax G J vel openO hr ballO A χ
    smooth compact vanishes diff u du weak source eq hδ
  exact ⟨D,t,urep,chi,mask,form,trep,mem,bound⟩

set_option maxHeartbeats 1600000 in
/-- **Paid Lemma E with a source.** The source contributes at the squared localized
test `t`. We also retain the outer mass at radius one and the transition cost for the
centered word estimates. -/
theorem angular_energy_paid_source_centered (k : ℕ) {a ε Zmax ζmax κmax σmax C₁ C₂ : ℝ}
    (ha : 0≤a) (hab : a<(k:ℝ)+1/2) (he : ε<1/4) (stage : k=0 ∨ a=angularExponent k ε)
    (hZmax : 0≤Zmax) (hζmax : 0≤ζmax) (hκmax : 0≤κmax) (hσmax : 0≤σmax) (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    {B c : ℝ} (hB : 0≤B) :
    ∃ C : ℝ, 0≤C ∧
    ∀ {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {n m : ℕ} {Z ζ κ σ : ℝ}, 0≤Z → Z≤Zmax → 0≤ζ → ζ≤ζmax → 0≤κ → κ≤κmax → 0≤σ → σ≤σmax →
      ∀ (G : AngularChartDomain F Q H n) (J : G.Mask) (vel : J.Velocity)
      {U O : Set Phys} (openU : IsOpen U) (_openO : IsOpen O) (_OU : O ⊆ U)
      {radius : ℝ} (_hr : 0≤radius) (_ballO : closedBall (0:Phys) radius ⊆ O)
      (A : J.ChartForm O k m σ C₁ C₂) (F₀ : ConormalChartForm F U)
      (_same : ∀ x∈O, F₀.val x=A.full x)
      (χ : ℝ → ℝ),
      ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) → HasCompactSupport (fun x : Phys => χ ‖x‖) →
      (∀ r>radius, χ r=0) → (∀ r>0, DifferentiableAt ℝ χ r) → Measurable χ →
      ∀ (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ), HasHilbertWeakGradient (G.kinetic.compLp u) (fun j => du j) →
      ∀ source : ProductChartGraph 3 F H →L⋆[ℂ] ℂ,
      (∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ f,
        tagFormRow G.kinetic Z (F₀.addConstant openU
          (angularTransverseForm G.kinetic G.dy vel.derivative ζ κ)).val u φ (J.full (J.full f)) =
            source (realChartTensor G.kinetic hs hc (J.full (J.full f)))) →
      ∀ {δ : ℝ}, 0<δ → δ≤1 →
      ∀ (T : H →L[ℂ] H) (ψ : ℝ → ℝ) {X : ℝ}, 0≤X →
      Pays (fun r => ψ r*angularWeight a δ r) T (angularTail k (G.kinetic.compLp u)) X →
      (∀ r, |χ r|≤ψ r) → (∀ r, χ r≠0 → r≤1) →
      (∀ f, (∑ i, ‖A.derivative i f‖^2)≤B*‖T (G.embed f)‖^2) →
      (∀ j h, ‖J.derivative j h‖^2≤B*‖T h‖^2) → (∀ h, ‖J.value h‖^2≤B*‖T h‖^2) →
      (∀ x j, |fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1)|≤c*ψ ‖x‖) →
      ∀ (Dl : ∀ d : Fin k, AngularEnergySection G.fibre d (angularExponent d ε) δ),
      (∀ d, (Dl d).formRep =ᵐ[μ] fun x =>
        (angularWeight (angularExponent d ε) δ ‖x‖*χ ‖x‖) • J.form (G.spectator (angularTail d u x))) →
      let g := fun r => angularWeight a δ r*χ r
      let v := angularTail k u
      ∃ (D : AngularEnergySection G.fibre k a δ) (t : ProductChartGraph 3 F H),
        D.u=G.kinetic.compLp u ∧ D.χ=χ ∧ D.J=J.value ∧
        (D.formRep =ᵐ[μ] fun x => g ‖x‖ • J.form (G.spectator (v x))) ∧
        (⇑t.1 =ᵐ[μ] fun x => (g ‖x‖)^2 • J.full (J.full (v x))) ∧
        t∈productChartCore G.kinetic O (fun f => f∈Set.range (J.full.comp J.full)) ∧
        D.outerMass 1+radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ D.χ ≤
          ((2:ℝ)^a*B+3*(c^2*B))*X ∧
        D.energy ≤ C*(((n:ℝ)+1)*X+∑ d, (Dl d).formEnergy) + C*|(source t).re| := by
  obtain ⟨ρ,C,hρ,hρ1,hC,est⟩ := angular_energy_of_row_source k ha hab he stage hZmax hζmax hκmax hσmax hc₁ hc₂
  let fac := ((k:ℝ)+1/2)/((k:ℝ)+1/2-a)
  have hfac : 0≤fac := div_nonneg (by positivity) (by linarith)
  let K := B/2+fac*(3*(c^2*B))/2+B+(2:ℝ)^a*B+1
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ n m Z ζ κ σ hZ zmax hζ vmax hκ kmax hσ smax G J vel U O openU openO OU
    radius hr ballO A F₀ same χ smooth compact vanishes diff hχm u du weak source law δ hδ hδ1 T ψ X hX pay cut supp
    der pad hval hder Dl form g v
  obtain ⟨D,t,urep,chi,mask,frm,trep,tweak,bound⟩ := est hZ zmax hζ vmax hκ kmax hσ smax G J vel openU openO OU hr ballO
    A F₀ same χ smooth compact vanishes diff u du weak source law hδ
  refine ⟨D,t,urep,chi,mask,frm,trep,tweak,?_⟩
  have hg : Measurable g := (weight_continuous a hδ).measurable.mul hχm
  have gcut (r : ℝ) : (g r)^2≤(ψ r*angularWeight a δ r)^2 := by
    rw [mul_pow,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [←sq_abs (χ r)]; exact pow_le_pow_left₀ (abs_nonneg _) (cut r) 2) (sq_nonneg _)
  obtain ⟨χb,hχb⟩ := compact.exists_bound_of_continuous smooth.continuous
  have hgb (x : Phys) : |g ‖x‖| ≤ δ^(-a)*χb := by
    have w0 := (angularWeight_pos a hδ ‖x‖).le
    rw [abs_mul, abs_of_nonneg w0]
    exact mul_le_mul (angularWeight_bounded ha hδ _) (by simpa [Real.norm_eq_abs] using hχb x)
      (abs_nonneg _) (by positivity)
  have Lloss := loss_le_of_pays G J A k u hg hgb gcut T hB der pay
  have payD : Pays (fun r => ψ r*angularWeight a δ r) T (angularTail k D.u) X := urep ▸ pay
  have Ltrans := transition_le_of_pays D.J T (angularTail k D.u) hδ χ smooth (c:=c) hB
    (fun h => by rw [mask]; exact hval h)
    (fun x j => by
      have w0 := angularWeight_pos a hδ ‖x‖
      have p0 : 0≤ψ ‖x‖ := (abs_nonneg _).trans (cut _)
      rw [abs_mul,abs_of_pos w0,abs_mul,abs_of_pos w0,abs_of_nonneg p0]
      calc angularWeight a δ ‖x‖*|fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1)| ≤ angularWeight a δ ‖x‖*(c*ψ ‖x‖) := mul_le_mul_of_nonneg_left (hder x j) w0.le
        _ = _ := by ring)
    payD
  have Ly := transverse_le_of_pays J.derivative T (angularTail k (G.kinetic.compLp u))
    (fun x => G.kinetic (v x)) (kinetic_tail_ae G k u).symm hg gcut hB pad pay
  have outer := D.outerMass_le_of_pays T (K:=(2:ℝ)^a) (by positivity) hB
    (fun h => by rw [mask]; exact hval h)
    (fun r hr0 => by rw [chi]; exact cut_sq_le_weighted cut supp ha hδ hδ1 r hr0) payD
  have Lout := outer ρ
  have Llow := lower_le_formEnergy G J u χ hχm hδ k Dl form
  have e1 : 0≤((n:ℝ)+1) := by positivity
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have n1 : (n:ℝ)≤(n:ℝ)+1 := by linarith
  have one : (1:ℝ)≤(n:ℝ)+1 := by linarith
  have S0 : 0≤∑ d, (Dl d).formEnergy := Finset.sum_nonneg fun d _ => integral_nonneg fun _ => sq_nonneg _
  have Xn := mul_le_mul_of_nonneg_right n1 hX
  have X1 := mul_le_mul_of_nonneg_right one hX
  have total : A.loss k u g/2 + fac*radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ χ/2 +
      angularTransverseCost (fun x => G.kinetic (v x)) g J.derivative + D.outerMass ρ +
      AngularChartDomain.Mask.ChartForm.lower (J:=J) k u χ ε δ ≤ K*(((n:ℝ)+1)*X+∑ d, (Dl d).formEnergy) := by
    have t1 : A.loss k u g/2 ≤ (B/2)*(((n:ℝ)+1)*X) := by
      have := mul_le_mul_of_nonneg_left X1 hB; nlinarith
    have t2 : fac*radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ χ/2 ≤
        (fac*(3*(c^2*B))/2)*(((n:ℝ)+1)*X) := by
      have h3 : 0≤3*(c^2*B) := by positivity
      have := mul_le_mul_of_nonneg_left X1 h3
      have := mul_le_mul_of_nonneg_left Ltrans hfac
      nlinarith
    have t3 : angularTransverseCost (fun x => G.kinetic (v x)) g J.derivative ≤ B*(((n:ℝ)+1)*X) := by
      have := mul_le_mul_of_nonneg_left Xn hB; nlinarith
    have t4 : D.outerMass ρ ≤ ((2:ℝ)^a*B)*(((n:ℝ)+1)*X) := by
      have h2 : 0≤(2:ℝ)^a*B := by positivity
      have := mul_le_mul_of_nonneg_left X1 h2; nlinarith
    have hrest : 0≤(B/2+fac*(3*(c^2*B))/2+B+(2:ℝ)^a*B)*(((n:ℝ)+1)*X) := by positivity
    have : K*(((n:ℝ)+1)*X+∑ d, (Dl d).formEnergy) =
        (B/2)*(((n:ℝ)+1)*X)+(fac*(3*(c^2*B))/2)*(((n:ℝ)+1)*X)+B*(((n:ℝ)+1)*X)+
        ((2:ℝ)^a*B)*(((n:ℝ)+1)*X)+(((n:ℝ)+1)*X+∑ d, (Dl d).formEnergy)
          + (B/2+fac*(3*(c^2*B))/2+B+(2:ℝ)^a*B)*(∑ d, (Dl d).formEnergy) := by
      dsimp only [K]; ring
    have hs : 0≤(B/2+fac*(3*(c^2*B))/2+B+(2:ℝ)^a*B)*(∑ d, (Dl d).formEnergy) := by positivity
    have hx0 : 0≤((n:ℝ)+1)*X := mul_nonneg e1 hX
    rw [this]
    linarith
  have K1 : 1 ≤ K := by
    have : 0 ≤ B/2+fac*(3*(c^2*B))/2+B+(2:ℝ)^a*B := by positivity
    dsimp only [K]; linarith
  have s0 : 0 ≤ |(source t).re| := abs_nonneg _
  refine ⟨?_,?_⟩
  · rw [chi, add_mul]
    exact add_le_add (outer 1) Ltrans
  calc D.energy ≤ C*(|(source t).re| + A.loss k u g/2 + fac*radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ χ/2 +
        angularTransverseCost (fun x => G.kinetic (v x)) g J.derivative + D.outerMass ρ +
        AngularChartDomain.Mask.ChartForm.lower (J:=J) k u χ ε δ) := by
          convert bound using 3
    _ = C*(A.loss k u g/2 + fac*radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ χ/2 +
        angularTransverseCost (fun x => G.kinetic (v x)) g J.derivative + D.outerMass ρ +
        AngularChartDomain.Mask.ChartForm.lower (J:=J) k u χ ε δ) + C*|(source t).re| := by ring
    _ ≤ C*(K*(((n:ℝ)+1)*X+∑ d, (Dl d).formEnergy)) + (C*K)*|(source t).re| := by
          gcongr
          exact le_mul_of_one_le_right hC K1
    _ = _ := by ring

end source

end ThermalCrystals.Ground.ColumnEngine
