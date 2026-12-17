import ThermalCrystals.Ground.TwoHoleTailAssemblyLocalTrace
import ThermalCrystals.Ground.TwoHoleLogShellTrace
import ThermalCrystals.Ground.TheoremJLocalJetHolder

/-!
# T3 readout of a gauged high-degree jet

The shell-to-sphere estimate uses only the empty word and one dilation letter.
A physical application should run the engine with word allowance at least one
even when the frozen T1/T2 allowance is zero. The LogShellTrace inverse gauge is taken
using its explicit jet representative so the sphere energy is measurable.

The inputs are the actual bundled gauged jet and the cutoff-plateau identity.
In particular the lemma does not infer an ungauged jet from a bound on its value
alone.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace ThermalCrystals.Ground

/-- The exact T3 readout from the local ungauging theorem, on the physical chart. -/
def TailPlateauT3 {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ft : Phys × Phys → K) (r s γ C : ℝ) : Prop :=
  ∃ Jt : Phys → List (Fin 3) → Phys → K,
    (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
      (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), Jt x [] y = Ft (x, y)) ∧
      IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (Jt x)) ∧
    (∀ᵐ ρ ∂(volume : Measure ℝ).restrict (Ioc 0 (r/2)),
      Integrable (fun ω : sphere (0 : Phys) 1 =>
        localJetNormSq (ball (0 : Phys) s) (Jt (ρ • (ω : Phys))) 2) sphMeasure ∧
      ∫ ω, localJetNormSq (ball (0 : Phys) s) (Jt (ρ • (ω : Phys))) 2 ∂sphMeasure ≤ (C * ρ^γ)^2)

end ThermalCrystals.Ground

namespace ThermalCrystals.Ground.ColumnEngine

open private cuspGauge cuspDirection cuspDirectionDerivative cuspGaugeJet invNorm_ball_bound
  cuspGaugeJet_on_ball local_cusp_norm
  from ThermalCrystals.Ground.TwoHoleLogShellTrace

private def ungauge {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (ζ : ℝ)
    (J : List (Fin 3) → Phys → K) : List (Fin 3) → Phys → K :=
  cuspGaugeJet (cuspGauge (-ζ)) cuspDirection cuspDirectionDerivative (-ζ) J

private theorem ungauge_measurable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (ζ : ℝ) (J : List (Fin 3) → Phys × Phys → K) (hJ : ∀ w, StronglyMeasurable (J w))
    (w : List (Fin 3)) :
    StronglyMeasurable (fun z : Phys × Phys => ungauge ζ (fun v y => J v (z.1, y)) w z.2) := by
  have hg : StronglyMeasurable (fun z : Phys × Phys => cuspGauge (-ζ) z.2) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp
      continuous_snd).stronglyMeasurable
  have hd (i : Fin 3) : StronglyMeasurable (fun z : Phys × Phys => cuspDirection i z.2) :=
    (((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).continuous.measurable.div
      measurable_norm).comp measurable_snd).stronglyMeasurable
  have hdd (i j : Fin 3) :
      StronglyMeasurable (fun z : Phys × Phys => cuspDirectionDerivative i j z.2) := by
    unfold cuspDirectionDerivative
    exact ((measurable_const.sub ((hd i).measurable.mul (hd j).measurable)).div
      (measurable_norm.comp measurable_snd)).stronglyMeasurable
  have hf (i : Fin 3) :
      StronglyMeasurable (fun z : Phys × Phys => (-ζ) * cuspDirection i z.2) :=
    stronglyMeasurable_const.mul (hd i)
  match w with
  | [] =>
      have h : (fun z : Phys × Phys => ungauge ζ (fun v y => J v (z.1, y)) [] z.2) =
          (fun z : Phys × Phys => cuspGauge (-ζ) z.2) • J [] := rfl
      rw [h]
      exact hg.smul (hJ [])
  | [i] =>
      have h : (fun z : Phys × Phys => ungauge ζ (fun v y => J v (z.1, y)) [i] z.2) =
          (fun z : Phys × Phys => cuspGauge (-ζ) z.2) • J [i] +
            (fun z : Phys × Phys => (-ζ) * cuspDirection i z.2) •
              ((fun z : Phys × Phys => cuspGauge (-ζ) z.2) • J []) := rfl
      rw [h]
      exact (hg.smul (hJ [i])).add ((hf i).smul (hg.smul (hJ [])))
  | i :: j :: w =>
      let qc (z : Phys × Phys) : ℝ :=
        (-ζ) * cuspDirectionDerivative j i z.2 + (-ζ)^2 * cuspDirection j z.2 * cuspDirection i z.2
      have hsecond : StronglyMeasurable qc :=
        (stronglyMeasurable_const.mul (hdd j i)).add
          ((stronglyMeasurable_const.mul (hd j)).mul (hd i))
      let g (z : Phys × Phys) : ℝ := cuspGauge (-ζ) z.2
      let d (i : Fin 3) (z : Phys × Phys) : ℝ := (-ζ) * cuspDirection i z.2
      have h : (fun z : Phys × Phys => ungauge ζ (fun v y => J v (z.1, y)) (i :: j :: w) z.2) =
          g • J [i, j] + d i • (g • J [j]) + d j • (g • J [i]) + qc • (g • J []) := rfl
      rw [h]
      exact (((hg.smul (hJ [i, j])).add ((hf i).smul (hg.smul (hJ [j])))).add
        ((hf j).smul (hg.smul (hJ [i])))).add (hsecond.smul (hg.smul (hJ [])))

private theorem jetEnergy_measurable {K : Type*} [NormedAddCommGroup K]
    (J : List (Fin 3) → Phys × Phys → K) (hJ : ∀ w, StronglyMeasurable (J w)) (s : ℝ) :
    Measurable (fun x : Phys => localJetNormSq (ball (0 : Phys) s) (fun w y => J w (x, y)) 2) := by
  have hI (k : ℕ) (w : List (Fin 3)) :
      Measurable (fun x : Phys => localJetIntegral (ball (0 : Phys) s) (fun v y => J v (x, y)) k w) := by
    induction k generalizing w with
    | zero =>
      exact (((hJ w).norm.measurable.pow_const (2 : ℕ)).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure Phys).restrict (ball (0 : Phys) s))).measurable
    | succ k ih =>
      simp only [localJetIntegral]
      exact Finset.measurable_sum _ (fun j _ => ih (j :: w))
  exact Finset.measurable_sum _ (fun k _ => hI k [])

/-- The frozen readout uses the canonical real scalar structure of a complex fibre. -/
private theorem canonical_t3_jet {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] {U : Set Phys}
    {J : List (Fin 3) → Phys → K} (h : IsHilbertSobolevJetOn U 2 J) :
    @IsHilbertSobolevJetOn 3 K _ (NormedSpace.complexToReal : NormedSpace ℝ K) U 2 J := by
  have hm : (InnerProductSpace.toNormedSpace : NormedSpace ℝ K) = NormedSpace.complexToReal :=
    normedSpace_eq_complexToReal
  rw [← hm]
  exact h

/-- The T3-shaped jet after undoing the y-cusp gauge, conditional on the two
kinetic shell bounds and the actual gauged jet on the cutoff plateau. -/
theorem T3_ungauge_of_shells (ζ s B γ : ℝ) (hs : 0 < s) (hB : 0 ≤ B) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
        [IsScalarTower ℝ ℂ K] [CompleteSpace K]
        [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] [TopologicalSpace.SeparableSpace L]
        (R : ℝ) (Ft : Phys × Phys → K) (J : List (Fin 3) → Phys × Phys → K)
        (u d : Lp L 2 (volume : Measure Phys)),
        (∀ w, StronglyMeasurable (J w)) →
        ConormalGenerator.dilation.WeakDerivativeOn (ball (0 : Phys) R \ {0}) u d →
        (∀ t : ℝ, 0 < t → t ≤ R / 2 →
          let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
          (∫⁻ x in A, ‖u x‖ₑ^2) + (∫⁻ x in A, ‖d x‖ₑ^2) ≤
            ENNReal.ofReal (B * t^3 * t^(2*γ))) →
        (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R),
          (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
            J [] (x, y) = Real.exp (ζ * ‖y‖) • Ft (x, y)) ∧
          IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (fun w y => J w (x, y)) ∧
          localJetNormSq (ball (0 : Phys) s) (fun w y => J w (x, y)) 2 ≤ ‖u x‖^2) →
        TailPlateauT3 Ft R s γ C := by
  obtain ⟨D, hD, htrace⟩ := angular_halfChart_trace_of_dilation
  obtain ⟨C_H, hC_H, hHardy⟩ := invNorm_ball_bound hs
  let G := 1000 * (1 + Real.exp (|(-ζ)| * s) ^ 2) * (1 + (-ζ) ^ 4) * (1 + C_H)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let E := D.toReal * (B * 2^(2*γ))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨Real.sqrt (G * E), Real.sqrt_nonneg _, ?_⟩
  intro K L _ _ _ _ _ _ _ _ _ R Ft J u d hJ huw hsh hloc
  let Jt (x : Phys) := ungauge ζ (fun w y => J w (x, y))
  have hm : Measurable (fun x : Phys => localJetNormSq (ball (0 : Phys) s) (Jt x) 2) :=
    jetEnergy_measurable (fun w z => Jt z.1 w z.2) (ungauge_measurable ζ J hJ) s
  have aux : ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R),
      ((∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), Jt x [] y = Ft (x, y)) ∧
        IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (Jt x)) ∧
      localJetNormSq (ball (0 : Phys) s) (Jt x) 2 ≤ G * ‖u x‖^2 := by
    filter_upwards [hloc] with x hx
    obtain ⟨ha, hj, hle⟩ := hx
    have hb := hHardy (hj.memLp [] (by simp)) (fun i => hj.memLp [i] (by simp)) (hj.weak [] (by simp))
    have hHb : (∫ y in ball 0 s, ‖‖y‖⁻¹ • J [] (x, y)‖ ^ 2) ≤
        C_H * (localJetIntegral (ball 0 s) (fun w y => J w (x, y)) 0 [] +
          localJetIntegral (ball 0 s) (fun w y => J w (x, y)) 1 []) := by
      convert hb.2 using 1 <;> simp [localJetIntegral]
    have hJt : Jt x = cuspGaugeJet (cuspGauge (-ζ)) cuspDirection cuspDirectionDerivative (-ζ)
        (fun w y => J w (x, y)) := rfl
    have hjet : IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (Jt x) := by
      rw [hJt]
      exact cuspGaugeJet_on_ball hs (-ζ) _ hj hb.1
    refine ⟨⟨?_, hjet⟩, ?_⟩
    · filter_upwards [ha] with y hy
      have hbase : Jt x [] y = Real.exp ((-ζ) * ‖y‖) • J [] (x, y) := rfl
      rw [hbase]
      rw [hy, smul_smul, ← Real.exp_add, show (-ζ) * ‖y‖ + ζ * ‖y‖ = 0 by ring,
        Real.exp_zero, one_smul]
    · have hnorm : localJetNormSq (ball (0 : Phys) s) (Jt x) 2 ≤
          G * localJetNormSq (ball (0 : Phys) s) (fun w y => J w (x, y)) 2 := by
        rw [hJt]
        exact local_cusp_norm hs (-ζ) C_H hC_H _ hj hb.1 hHb
      exact hnorm.trans (mul_le_mul_of_nonneg_left hle hG)
  refine ⟨Jt, aux.mono (fun _ hx => ⟨hx.1.1, canonical_t3_jet hx.1.2⟩), ?_⟩
  have hpow := htrace u d (by positivity : 0 ≤ 2*γ) hB huw hsh
  have hpball : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 R →
      localJetNormSq (ball (0 : Phys) s) (Jt x) 2 ≤ G * ‖u x‖^2 :=
    (ae_restrict_iff' measurableSet_ball).mp (aux.mono fun _ hx => hx.2)
  have hps := ae_restrict_of_ae_restrict_of_subset
    (show Ioc (0:ℝ) (R/2) ⊆ Ioi 0 from fun _ hx => hx.1) (ae_sphere_of_ae hpball)
  filter_upwards [hpow, hps, ae_restrict_mem measurableSet_Ioc] with r hr hsp hmem
  let f (ω : sphere (0 : Phys) 1) := ‖u (r • (ω : Phys))‖ ^ 2
  let g (ω : sphere (0 : Phys) 1) := localJetNormSq (ball (0 : Phys) s) (Jt (r • (ω : Phys))) 2
  have hmap : Measurable (fun ω : sphere (0 : Phys) 1 => r • (ω : Phys)) :=
    measurable_subtype_coe.const_smul r
  have hf0 : 0 ≤ᵐ[sphMeasure] f := .of_forall fun _ => sq_nonneg _
  have he : D * ENNReal.ofReal (B * 2^(2*γ) * r^(2*γ)) = ENNReal.ofReal (E * r^(2*γ)) := by
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    dsimp only [E]
    ring
  have hflet : (∫⁻ ω, ENNReal.ofReal (f ω) ∂sphMeasure) ≤ ENNReal.ofReal (E * r^(2*γ)) := by
    rw [← he]
    simpa only [f, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hr
  have hfi : Integrable f sphMeasure :=
    ⟨(((Lp.stronglyMeasurable u).comp_measurable hmap).norm.measurable.pow_const (2 : ℕ)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hf0).mpr (hflet.trans_lt ENNReal.ofReal_lt_top)⟩
  have hfreal : (∫ ω, f ω ∂sphMeasure) ≤ E * r^(2*γ) := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hE (Real.rpow_nonneg hmem.1.le _))).mp
    rw [ofReal_integral_eq_lintegral_ofReal hfi hf0]
    exact hflet
  have hgv : ∀ᵐ ω ∂sphMeasure, g ω ≤ G * f ω := by
    filter_upwards [hsp] with ω hω
    apply hω
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hmem.1,
      norm_eq_of_mem_sphere ω, mul_one]
    linarith [hmem.1, hmem.2]
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => LocalJetHolder.localJetNormSq_nonneg' _ _ _
  have hgi : Integrable g sphMeasure := (hfi.const_mul G).mono' (hm.comp hmap).aestronglyMeasurable
    (hgv.mono fun ω hω => by rwa [Real.norm_of_nonneg (hg0 ω)])
  refine ⟨hgi, ?_⟩
  calc
    ∫ ω, g ω ∂sphMeasure ≤ ∫ ω, G * f ω ∂sphMeasure :=
      integral_mono_ae hgi (hfi.const_mul G) hgv
    _ = G * ∫ ω, f ω ∂sphMeasure := integral_const_mul _ _
    _ ≤ G * (E * r^(2*γ)) := mul_le_mul_of_nonneg_left hfreal hG
    _ = (Real.sqrt (G * E) * r^γ)^2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hG hE), pow_two (r^γ),
        ← Real.rpow_add hmem.1, show γ + γ = 2*γ by ring]
      ring

end ThermalCrystals.Ground.ColumnEngine
