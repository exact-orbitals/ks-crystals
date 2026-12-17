import ThermalCrystals.Ground.TwoHoleTailPhysicalStep
import ThermalCrystals.Ground.TwoHoleTailBasePay
import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.PhysicalConormalGroundColumn

/-!
# The base payment on the physical chart

At the base stage (`k = 0`, `a = 0`) the paid Lemma E needs a quantity that
pays the wider gate's mass of the kinetic column. If the kinetic column has a joint
representative `u(x, y)`, the wider gate `J'` acts in `y` as the cutoff `η'` times the spectator
multiplier of `g'`, so the payment is the double integral of `η'(y)² ‖g' · u(x, y)‖²` over the
radial support of the cutoff (`pays_of_joint_base`).
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C D : ℝ}
local notation "L" => Λ.supercell l hl
local notation "μ" => (volume : Measure Phys)


/-- **Base payment.** The wider gate's mass of a kinetic column with a joint representative is
paid by the double integral of the representative under the gate. -/
theorem twoHole_gate_pays_of_joint (Q : Γ.NormingExteriorForm hN gr X Y δ C) (hD : 1≤D) {b : ℝ}
    (w : (conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)).Column)
    (u : Phys × Phys → ColumnSpace' L n)
    (hu : ∀ᵐ x ∂μ, ⇑(((conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)).kinetic.compLp w) x)
      =ᵐ[μ] fun y => u (x, y))
    {g' : Rep n} (d' : FirstDerivatives L g') (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π)=g' q)
    {η' : Phys → ℝ} (sm' : ContDiff ℝ ∞ η') (cp' : HasCompactSupport η')
    (meas : AEMeasurable (fun z : Phys × Phys => ENNReal.ofReal ((η' z.2) ^ 2) *
      ‖twoHoleColumnMult L g' (u z)‖ₑ ^ 2) ((volume : Measure Phys).prod (volume : Measure Phys)))
    (ψ : ℝ → ℝ) {ρ : ℝ} (hψ : ∀ r, |ψ r| ≤ 1) (hψρ : ∀ r, ρ<r → ψ r = 0) (δr : ℝ)
    {Xc : ℝ} (hX : 0≤Xc)
    (cap : ∫⁻ z in closedBall (0:Phys) ρ ×ˢ univ, ENNReal.ofReal ((η' z.2) ^ 2) *
      ‖twoHoleColumnMult L g' (u z)‖ₑ ^ 2 ∂((volume : Measure Phys).prod (volume : Measure Phys))
        ≤ ENNReal.ofReal Xc) :
    Pays (fun s => ψ s * angularWeight 0 δr s)
      (conormalGate Q (conormalAlpha_pos hD) (mYb b) d' sg' η' sm' cp').value
      (angularTail 0 ((conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)).kinetic.compLp w)) Xc := by
  have hT : ∀ h, ⇑((conormalGate Q (conormalAlpha_pos hD) (mYb b) d' sg' η' sm' cp').value h)
      =ᵐ[μ] fun y => η' y • twoHoleColumnMult L g' (h y) := fun h =>
    mask_value_ae _ _ _ _ _ _ _ η' sm' cp' h
  exact pays_of_joint_base ψ hψ hψρ δr _ _ η' hT _ u hu meas hX cap

section groundJet
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "nₛ" => M.q*l^3-2
variable {Γ : GroundCell M l hl}

/-- Under a gate inside the plateau of the column mask, the gated root jet is the gated chart
column times the cutoffs and the cusp gauge. -/
theorem groundJet_gate_eNorm (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (c R : Phys)
    (cut : FieldTagCutoffs S) (width ζ : ℝ) {g : Rep nₛ}
    (keep : ∀ q, twoHoleSmoothRep nₛ (greenProjection S c) (greenProjection S R) width q * g q = g q)
    (z : Phys × Phys) :
    ‖twoHoleColumnMult S g ((Γ.conormalGroundJet hn c R cut
        (twoHoleSmoothMask S nₛ (greenProjection S c) (greenProjection S R) width) ζ).value z)‖ₑ =
      ENNReal.ofReal |cut.χ (z.1+c) * cut.η (z.2+R) * cuspGauge ζ z.2| *
        ‖twoHoleColumnMult S g (Γ.twoHoleChartColumn hn c R z)‖ₑ := by
  have hm : ∀ v, twoHoleColumnMult S g
      (twoHoleSmoothMask S nₛ (greenProjection S c) (greenProjection S R) width v) =
      twoHoleColumnMult S g v := by
    intro v
    rw [← twoHoleColumnMult_smoothRep, ← ContinuousLinearMap.comp_apply, ← twoHoleColumnMult_mul]
    congr 2
    ext q
    simp only [ContinuousMap.mul_apply]
    rw [mul_comm]
    exact keep q
  rw [conormalGroundJet_value, ContinuousLinearMap.map_smul_of_tower, hm, eNorm_smul,
    Real.eNorm_eq_ofReal_abs]
  rfl

/-- The base payment of the gated root jet is the gated chart mass on the transverse ball,
times the cutoff and cusp-gauge bounds. -/
theorem groundJet_gate_mass_le (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (c R : Phys)
    (cut : FieldTagCutoffs S) (width ζ : ℝ) {g : Rep nₛ}
    (keep : ∀ q, twoHoleSmoothRep nₛ (greenProjection S c) (greenProjection S R) width q * g q = g q)
    {η' : Phys → ℝ} (hη1 : ∀ y, |η' y| ≤ 1) {s ρ : ℝ} (hηs : ∀ y, s ≤ ‖y‖ → η' y = 0)
    {Cc : ℝ} (hcut : ∀ x y, |cut.χ (x+c) * cut.η (y+R)| ≤ Cc) (hζ : 0 ≤ ζ) :
    ∫⁻ z in closedBall (0:Phys) ρ ×ˢ univ, ENNReal.ofReal ((η' z.2) ^ 2) *
        ‖twoHoleColumnMult S g ((Γ.conormalGroundJet hn c R cut
          (twoHoleSmoothMask S nₛ (greenProjection S c) (greenProjection S R) width) ζ).value z)‖ₑ ^ 2
        ∂((volume : Measure Phys).prod (volume : Measure Phys)) ≤
      ENNReal.ofReal ((Cc * Real.exp (ζ * s)) ^ 2) *
        ∫⁻ z in closedBall (0:Phys) ρ ×ˢ ball (0:Phys) s,
          ‖twoHoleColumnMult S g (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2
          ∂((volume : Measure Phys).prod (volume : Measure Phys)) := by
  set A := ENNReal.ofReal ((Cc * Real.exp (ζ * s)) ^ 2)
  let F := fun z : Phys × Phys => A * ‖twoHoleColumnMult S g (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2
  have mB : MeasurableSet ((univ : Set Phys) ×ˢ ball (0:Phys) s) := MeasurableSet.univ.prod measurableSet_ball
  calc _ ≤ ∫⁻ z in closedBall (0:Phys) ρ ×ˢ univ, ((univ : Set Phys) ×ˢ ball (0:Phys) s).indicator F z
          ∂((volume : Measure Phys).prod (volume : Measure Phys)) := by
        apply lintegral_mono
        intro z
        beta_reduce
        by_cases hy : z.2 ∈ ball (0:Phys) s
        · rw [indicator_of_mem (show z ∈ (univ : Set Phys) ×ˢ ball (0:Phys) s from ⟨mem_univ _, hy⟩),
            groundJet_gate_eNorm Γ hn c R cut width ζ keep z, mul_pow, ← mul_assoc]
          show _ ≤ A * _
          gcongr ?_ * _
          rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have h1 : η' z.2 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hη1 _)
          have h2 : |cut.χ (z.1+c) * cut.η (z.2+R) * cuspGauge ζ z.2| ≤ Cc * Real.exp (ζ * s) := by
            rw [abs_mul, cuspGauge, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (hcut _ _)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hζ))
              (Real.exp_pos _).le ((abs_nonneg _).trans (hcut z.1 z.2))
          calc η' z.2 ^ 2 * |cut.χ (z.1+c) * cut.η (z.2+R) * cuspGauge ζ z.2| ^ 2
              ≤ 1 * (Cc * Real.exp (ζ * s)) ^ 2 :=
                mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) h2 2) (sq_nonneg _) zero_le_one
            _ = _ := one_mul _
        · rw [indicator_of_notMem (fun h : z ∈ (univ : Set Phys) ×ˢ ball (0:Phys) s => hy h.2),
            hηs z.2 (by simpa [mem_ball_zero_iff] using hy)]
          simp
    _ = ∫⁻ z in closedBall (0:Phys) ρ ×ˢ ball (0:Phys) s, F z
          ∂((volume : Measure Phys).prod (volume : Measure Phys)) := by
        rw [lintegral_indicator mB, Measure.restrict_restrict mB, prod_inter_prod, univ_inter, inter_univ]
    _ = _ := lintegral_const_mul' A _ ENNReal.ofReal_ne_top

/-- The gated root-jet integrand is measurable on the product of the two displacement spaces. -/
theorem groundJet_gate_aemeasurable (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (c R : Phys)
    (cut : FieldTagCutoffs S) (width ζ : ℝ) {g : Rep nₛ}
    (keep : ∀ q, twoHoleSmoothRep nₛ (greenProjection S c) (greenProjection S R) width q * g q = g q)
    {η' : Phys → ℝ} (hη : Continuous η') :
    AEMeasurable (fun z : Phys × Phys => ENNReal.ofReal ((η' z.2) ^ 2) *
        ‖twoHoleColumnMult S g ((Γ.conormalGroundJet hn c R cut
          (twoHoleSmoothMask S nₛ (greenProjection S c) (greenProjection S R) width) ζ).value z)‖ₑ ^ 2)
      ((volume : Measure Phys).prod (volume : Measure Phys)) := by
  simp_rw [groundJet_gate_eNorm Γ hn c R cut width ζ keep]
  have hpos : Measurable fun z : Phys × Phys =>
      (greenProjection S c + greenProjection S z.1, greenProjection S R + greenProjection S z.2) :=
    (measurable_const.add ((PhysicalSpectator.measurable_greenProjection S).comp measurable_fst)).prodMk
      (measurable_const.add ((PhysicalSpectator.measurable_greenProjection S).comp measurable_snd))
  have hcol : StronglyMeasurable fun z : Phys × Phys =>
      twoHoleColumnMult S g (Γ.twoHoleChartColumn hn c R z) :=
    (twoHoleColumnMult S g).continuous.comp_stronglyMeasurable
      ((Γ.twoColumn_stronglyMeasurable hn).comp_measurable hpos)
  have hcusp : Continuous fun y : Phys => cuspGauge ζ y := by
    unfold cuspGauge; fun_prop
  have hfac : Measurable fun z : Phys × Phys => cut.χ (z.1+c) * cut.η (z.2+R) * cuspGauge ζ z.2 :=
    (((cut.sx.continuous.comp (continuous_fst.add continuous_const)).mul
      (cut.sy.continuous.comp (continuous_snd.add continuous_const))).mul
      (hcusp.comp continuous_snd)).measurable
  apply Measurable.aemeasurable
  exact (ENNReal.measurable_ofReal.comp ((hη.comp continuous_snd).measurable.pow_const 2)).mul
    (((ENNReal.measurable_ofReal.comp hfac.abs).mul hcol.eNorm).pow_const 2)

end groundJet

/-- **Root payment.** If the kinetic fibres of a chart column are the root jet, a wider gate
inside the plateau of the root mask is paid at the base stage by the chart mass of its symbol
on `closedBall 0 ρ ×ˢ ball 0 s`, times the cutoff and cusp-gauge bounds. The column count is kept
generic (`e : N - 2 = n`); the root jet enters through any `u` heterogeneously equal to it. -/
theorem twoHole_root_pays (Q : Γ.NormingExteriorForm hN gr X Y δ C) (hD : 1≤D) {b : ℝ}
    (w : (conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)).Column)
    (hn : 2 ≤ M.q*l^3) (c R : Phys) (cut : FieldTagCutoffs L) (width ζ : ℝ) (hζ : 0 ≤ ζ)
    (e : M.q*l^3-2 = n) (u : Phys × Phys → ColumnSpace' L n)
    (hjet : HEq u (Γ.conormalGroundJet hn c R cut
      (twoHoleSmoothMask L (M.q*l^3-2) (greenProjection L c) (greenProjection L R) width) ζ).value)
    (hu : ∀ᵐ x ∂μ, ⇑(((conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)).kinetic.compLp w) x)
      =ᵐ[μ] fun y => u (x, y))
    {g' : Rep n} (d' : FirstDerivatives L g') (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π)=g' q)
    (keep : ∀ q, twoHoleSmoothRep n (greenProjection L c) (greenProjection L R) width q * g' q = g' q)
    {η' : Phys → ℝ} (sm' : ContDiff ℝ ∞ η') (cp' : HasCompactSupport η')
    (hη1 : ∀ y, |η' y| ≤ 1) {s ρ : ℝ} (hηs : ∀ y, s ≤ ‖y‖ → η' y = 0)
    {Cc : ℝ} (hcut : ∀ x y, |cut.χ (x+c) * cut.η (y+R)| ≤ Cc)
    (ψ : ℝ → ℝ) (hψ : ∀ r, |ψ r| ≤ 1) (hψρ : ∀ r, ρ<r → ψ r = 0) (δr : ℝ) {Cm : ℝ} (hCm : 0 ≤ Cm)
    (chartCap : ∫⁻ z in closedBall (0:Phys) ρ ×ˢ ball (0:Phys) s,
      ‖twoHoleColumnMult L g' (cast (by subst e; rfl) (Γ.twoHoleChartColumn hn c R z) : ColumnSpace' L n)‖ₑ ^ 2
        ∂((volume : Measure Phys).prod (volume : Measure Phys)) ≤ ENNReal.ofReal Cm) :
    Pays (fun r => ψ r * angularWeight 0 δr r)
      (conormalGate Q (conormalAlpha_pos hD) (mYb b) d' sg' η' sm' cp').value
      (angularTail 0 ((conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)).kinetic.compLp w))
      ((Cc * Real.exp (ζ * s)) ^ 2 * Cm) := by
  subst e
  have hu' := eq_of_heq hjet
  subst hu'
  refine twoHole_gate_pays_of_joint Q hD w _ hu d' sg' sm' cp'
    (groundJet_gate_aemeasurable Γ hn c R cut width ζ keep sm'.continuous) ψ hψ hψρ δr
    (mul_nonneg (sq_nonneg _) hCm) ?_
  calc _ ≤ _ := groundJet_gate_mass_le Γ hn c R cut width ζ keep hη1 hηs hcut hζ
    _ ≤ ENNReal.ofReal ((Cc * Real.exp (ζ * s)) ^ 2) * ENNReal.ofReal Cm := by gcongr; exact chartCap
    _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm


end GroundCell

end ThermalCrystals.Ground
