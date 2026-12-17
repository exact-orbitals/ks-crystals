import ThermalCrystals.Ground.TheoremJBSourceTailSphere
import ThermalCrystals.Ground.TheoremJBSourceTermBound

/-!
# Theorem J (R-inst-B): sphere bounds of the masked field

`field_sphere_bounds`: the masked field `J₀ F` splits on every sphere into its degree-zero mode
`J₀ P₀ F(rω, y) = Y₀₀ J₀ a₀(r, y)` and the angular tail `J₀ E₁ F`. With a jet representing the
gauged degree-zero mode (the shape of the lifted-mode jet bound at degree `0`) and local `H²_y` jets of the tail with
a sphere bound (the shape of the high-degree sphere bound at `m₀ = 0`), for almost every receiver `y` (resp. pair
`y, y'`) and then almost every radius `r` in the chart:
* `∫_{S²} ‖J₀ F(rω, y)‖ dσ ≤ C (√N + √D(r))`;
* `∫_{S²} ‖J₀ F(rω, y) − J₀ F(rω, y')‖ dσ ≤ C (√N (3 + 2ζ) + √D(r)) √‖y − y'‖`,
written with lower Lebesgue integrals, so that the sets are measurable and transfer to every chart.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace ThermalCrystals.Ground

theorem Yk_zero_const (x : Phys) : Yk ⟨0, 0⟩ x = Yk ⟨0, 0⟩ 0 := by
  simpa using (sphHarm_smul 0 0 0 x).symm

section
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `∫ ‖c ω • V + E ω‖ ≤ σ(S²) c₀ ‖V‖ + ∫ ‖E‖`. -/
theorem integral_norm_smul_add_le {c : sphere (0 : Phys) 1 → ℂ} (hc : Continuous c) {c₀ : ℝ}
    (hc0 : ∀ ω, ‖c ω‖ ≤ c₀) (V : K) {E : sphere (0 : Phys) 1 → K}
    (hEm : AEStronglyMeasurable E sphMeasure)
    (hE : Integrable (fun ω => ‖E ω‖) sphMeasure) :
    Integrable (fun ω => ‖c ω • V + E ω‖) sphMeasure ∧
      ∫ ω, ‖c ω • V + E ω‖ ∂sphMeasure ≤
        sphMeasure.real univ * (c₀ * ‖V‖) + ∫ ω, ‖E ω‖ ∂sphMeasure := by
  have hdom : Integrable (fun ω => c₀ * ‖V‖ + ‖E ω‖) sphMeasure := (integrable_const _).add hE
  have hpt : ∀ ω, ‖c ω • V + E ω‖ ≤ c₀ * ‖V‖ + ‖E ω‖ := fun ω => by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hc0 ω) (norm_nonneg _)
  have hm : AEStronglyMeasurable (fun ω => ‖c ω • V + E ω‖) sphMeasure :=
    ((hc.smul continuous_const).aestronglyMeasurable.add hEm).norm
  have hI : Integrable (fun ω => ‖c ω • V + E ω‖) sphMeasure :=
    hdom.mono' hm (Eventually.of_forall fun ω => by rw [norm_norm]; exact hpt ω)
  refine ⟨hI, ?_⟩
  calc ∫ ω, ‖c ω • V + E ω‖ ∂sphMeasure ≤ ∫ ω, (c₀ * ‖V‖ + ‖E ω‖) ∂sphMeasure :=
        integral_mono hI hdom hpt
    _ = _ := by rw [integral_add (integrable_const _) hE, integral_const, smul_eq_mul]

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Degree-zero split of the masked field on a sphere.** -/
theorem masked_field_sphere_split (F : Phys × Phys → H) (J₀ : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (y : Phys) (ω : sphere (0 : Phys) 1) :
    J₀ (F (r • (ω : Phys), y)) =
      ((Yk ⟨0, 0⟩ (ω : Phys) : ℝ) : ℂ) • J₀ (angCoeff ⟨0, 0⟩ (fun x => F (x, y)) r) +
        J₀ (F (r • (ω : Phys), y) - partialWave 0 (fun x' => F (x', y)) (r • (ω : Phys))) := by
  rw [partialWave_smul_sphere 0 _ hr ω, map_sub]
  have h1 : (∑ i : Fin (2 * 0 + 1), Yk ⟨0, i⟩ (ω : Phys) • angCoeff ⟨0, i⟩ (fun x => F (x, y)) r) =
      Yk ⟨0, 0⟩ (ω : Phys) • angCoeff ⟨0, 0⟩ (fun x => F (x, y)) r := by
    simp
  rw [h1, ← Complex.coe_smul, J₀.map_smul]
  abel

/-- Joint strong measurability of the degree-zero tail of a two-variable field. -/
theorem stronglyMeasurable_partialWave_prod (d : ℕ) {F : Phys × Phys → H}
    (hF : StronglyMeasurable F) :
    StronglyMeasurable (fun p : Phys × Phys => partialWave d (fun x' => F (x', p.2)) p.1) := by
  unfold partialWave
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  have h1 : StronglyMeasurable fun p : Phys × Phys => Yk ⟨d, i⟩ (‖p.1‖⁻¹ • p.1) :=
    ((continuous_Yk _).measurable.comp (measurable_unitDir.comp measurable_fst)).stronglyMeasurable
  have h2 : StronglyMeasurable fun p : Phys × Phys =>
      angCoeff ⟨d, i⟩ (fun x' => F (x', p.2)) ‖p.1‖ := by
    have h0 := stronglyMeasurable_angCoeff_prod ⟨d, i⟩ hF
    have hm : Measurable fun p : Phys × Phys => ((‖p.1‖, p.2) : ℝ × Phys) :=
      measurable_fst.norm.prodMk measurable_snd
    have h3 := h0.comp_measurable hm
    exact h3
  exact StronglyMeasurable.smul (𝕜 := ℝ) h1 h2

end

theorem measurableSet_imp {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  convert hP.compl.union hQ using 1
  ext x
  simp only [mem_union, mem_compl_iff]
  show (P x → Q x) ↔ ¬ P x ∨ Q x
  tauto

section
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]

omit [InnerProductSpace ℂ K] in
/-- **Gauged Hölder difference.** -/
theorem gauged_diff_le {w : ℝ × Phys → K} {B κ ζ : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hwb : ∀ r y, ‖w (r, y)‖ ^ 2 ≤ B) (hwh : ∀ r y y', ‖w (r, y) - w (r, y')‖ ^ 2 ≤ B * ‖y - y'‖)
    {r : ℝ} (hr : 0 ≤ r) {y y' : Phys} (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) :
    ‖Real.exp (-(κ * r + ζ * ‖y‖)) • w (r, y) - Real.exp (-(κ * r + ζ * ‖y'‖)) • w (r, y')‖ ≤
      Real.sqrt B * (1 + 2 * ζ) * Real.sqrt ‖y - y'‖ := by
  set δ := ‖y - y'‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hδs : δ ≤ 2 * Real.sqrt δ := by
    have h1 : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0).symm
    have h2 : Real.sqrt δ ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [norm_sub_le y y']
    nlinarith [Real.sqrt_nonneg δ]
  let e : Phys → ℝ := fun y => Real.exp (-(κ * r + ζ * ‖y‖))
  have he1 : ∀ y, 0 ≤ e y ∧ e y ≤ 1 := fun y =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
      have := mul_nonneg hκ hr; have := mul_nonneg hζ (norm_nonneg y); linarith)⟩
  have hed : |e y - e y'| ≤ ζ * δ := by
    have eq : ∀ y, e y = Real.exp (-(κ * r)) * Real.exp (-(ζ * ‖y‖)) := fun y => by
      simp only [e]; rw [← Real.exp_add]; ring_nf
    rw [eq, eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(κ * r)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := abs_exp_neg_mul_sub_le hζ (norm_nonneg y) (norm_nonneg y')
    have h3 : |‖y‖ - ‖y'‖| ≤ δ := abs_norm_sub_norm_le y y'
    calc Real.exp (-(κ * r)) * |Real.exp (-(ζ * ‖y‖)) - Real.exp (-(ζ * ‖y'‖))|
        ≤ 1 * (ζ * |‖y‖ - ‖y'‖|) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ ≤ ζ * δ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h3 hζ
  have hwn : ‖w (r, y)‖ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le (hwb r y)
  have hwd : ‖w (r, y) - w (r, y')‖ ≤ Real.sqrt B * Real.sqrt δ := by
    rw [← Real.sqrt_mul hB]; exact Real.le_sqrt_of_sq_le (hwh r y y')
  have split : e y • w (r, y) - e y' • w (r, y') =
      (e y - e y') • w (r, y) + e y' • (w (r, y) - w (r, y')) := by
    rw [sub_smul, smul_sub]; abel
  show ‖e y • w (r, y) - e y' • w (r, y')‖ ≤ _
  rw [split]
  have hsB := Real.sqrt_nonneg B
  have hsδ := Real.sqrt_nonneg δ
  calc _ ≤ ‖(e y - e y') • w (r, y)‖ + ‖e y' • (w (r, y) - w (r, y'))‖ := norm_add_le _ _
    _ ≤ (ζ * δ) * Real.sqrt B + 1 * (Real.sqrt B * Real.sqrt δ) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (he1 y').1]
        exact add_le_add (mul_le_mul hed hwn (norm_nonneg _) (by positivity))
          (mul_le_mul (he1 y').2 hwd (norm_nonneg _) zero_le_one)
    _ ≤ (ζ * (2 * Real.sqrt δ)) * Real.sqrt B + 1 * (Real.sqrt B * Real.sqrt δ) := by
        gcongr
    _ = Real.sqrt B * (1 + 2 * ζ) * Real.sqrt δ := by ring

end

/-- **Sphere bounds of the masked field** (mode zero + tail), on every chart. -/
theorem field_sphere_bounds (hLeaf : mixed_pointValue_holder_statement.{0}) (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (F : Phys × Phys → K), StronglyMeasurable F → ∀ (J₀ : K →L[ℂ] K) (κ ζ a b ρ : ℝ),
      0 ≤ κ → 0 ≤ ζ →
      ∀ (J : List (Fin (2 * 0 + 3)) → List (Fin 3) → PartialWaveSpace 0 × Phys → K),
      IsMixedSobolevJet (0 + 2) 2 J →
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace 0 × Phys)), z.1 ∈ ball (0 : PartialWaveSpace 0) a →
          z.2 ∈ ball (0 : Phys) b →
          J [] [] z = J₀ (Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) •
            ((‖z.1‖⁻¹ ^ 0) • angCoeff ⟨0, 0⟩ (fun x => F (x, z.2)) ‖z.1‖))) →
      ∀ (Jt : Phys → List (Fin 3) → Phys → K) (D : ℝ → ℝ), Measurable D →
      (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 ρ),
        (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
          Jt x [] y = J₀ (F (x, y) - partialWave 0 (fun x' => F (x', y)) x)) ∧
        IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (Jt x)) →
      (∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 (ρ / 2)),
        Integrable (fun ω : sphere (0 : Phys) 1 =>
          localJetNormSq (ball (0 : Phys) s) (Jt (r • (ω : Phys))) 2) sphMeasure ∧
        ∫ ω, localJetNormSq (ball (0 : Phys) s) (Jt (r • (ω : Phys))) 2 ∂sphMeasure ≤ D r) →
      ∀ (m : ℕ),
      (∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)) × Phys)),
        ‖z.1‖ < a → ‖z.1‖ ≤ ρ / 2 → ‖z.2‖ < b → ‖z.2‖ < s / 2 →
          ∫⁻ ω, ‖J₀ (F (‖z.1‖ • (ω : Phys), z.2))‖ₑ ∂sphMeasure ≤
            ENNReal.ofReal (C * (Real.sqrt (mixedJetNormSq J (0 + 2) 2) + Real.sqrt (D ‖z.1‖)))) ∧
      (∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)) × (Phys × Phys))),
        ‖z.1‖ < a → ‖z.1‖ ≤ ρ / 2 → ‖z.2.1‖ < b → ‖z.2.2‖ < b →
          ‖z.2.1‖ < s / 2 → ‖z.2.2‖ < s / 2 → ‖z.2.1‖ ≤ 1 → ‖z.2.2‖ ≤ 1 →
          ∫⁻ ω, ‖J₀ (F (‖z.1‖ • (ω : Phys), z.2.1)) - J₀ (F (‖z.1‖ • (ω : Phys), z.2.2))‖ₑ
              ∂sphMeasure ≤
            ENNReal.ofReal (C * (Real.sqrt (mixedJetNormSq J (0 + 2) 2) * (3 + 2 * ζ) +
              Real.sqrt (D ‖z.1‖)) * Real.sqrt ‖z.2.1 - z.2.2‖)) := by
  obtain ⟨C₀, hC₀, hrep⟩ := masked_harmonicCoeff_rep hLeaf 0
  obtain ⟨Ct, hCt, htail⟩ := tail_sphere_bounds s hs
  set c₀ := |Yk ⟨0, 0⟩ (0 : Phys)| with hc₀
  set σ := sphMeasure.real (univ : Set (sphere (0 : Phys) 1)) with hσ
  have hσ0 : 0 ≤ σ := measureReal_nonneg
  refine ⟨σ * c₀ * Real.sqrt C₀ + Ct, by positivity, ?_⟩
  intro K _ _ _ _ _ F hF J₀ κ ζ a b ρ hκ hζ J hJ hrep0 Jt D hDm hJt hD m
  obtain ⟨w, hwc, hwb, hwh, -, hwae⟩ := hrep K F hF J₀ 0 κ ζ a b J hJ hrep0
  set N := mixedJetNormSq J (0 + 2) 2 with hN
  have hN0 : 0 ≤ N := mixedJetNormSq_nonneg _ _ _
  -- the tail field
  let Ft : Phys × Phys → K := fun p => J₀ (F p - partialWave 0 (fun x' => F (x', p.2)) p.1)
  have hFt : StronglyMeasurable Ft :=
    J₀.continuous.comp_stronglyMeasurable (hF.sub (stronglyMeasurable_partialWave_prod 0 hF))
  have hT := htail K Ft hFt Jt ρ D hJt hD
  -- the degree-zero mode in `(r, y)` form
  let A0 : ℝ × Phys → K := fun p => J₀ (angCoeff ⟨0, 0⟩ (fun x => F (x, p.2)) p.1)
  have hA0 : StronglyMeasurable A0 := by
    have h0 := stronglyMeasurable_angCoeff_prod ⟨0, 0⟩ hF
    exact J₀.continuous.comp_stronglyMeasurable h0
  let M0 : Set (ℝ × Phys) := {p | p.1 < a → ‖p.2‖ < b →
    A0 p = Real.exp (-(κ * p.1 + ζ * ‖p.2‖)) • w p}
  have hM0m : MeasurableSet M0 := by
    refine measurableSet_imp (measurableSet_lt measurable_fst measurable_const)
      (measurableSet_imp (measurableSet_lt measurable_snd.norm measurable_const) ?_)
    exact hA0.measurableSet_eq_fun
      (((by fun_prop : Continuous fun p : ℝ × Phys => Real.exp (-(κ * p.1 + ζ * ‖p.2‖))).stronglyMeasurable).smul
        hwc.stronglyMeasurable)
  have hM0 : ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), (r, y) ∈ M0 := by
    refine ae_prod_of_ae_prod_norm (volume : Measure (EuclideanSpace ℝ (Fin (0 + 1)))) hM0m ?_
    filter_upwards [hwae 0] with z hz h1 h2
    simpa [A0] using hz h1 h2
  have hM0' := (Measure.ae_ae_comm (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := (volume : Measure Phys)) (p := fun r y => (r, y) ∈ M0) hM0m).2 hM0
  -- pointwise split on spheres
  have hsplit : ∀ {r : ℝ}, 0 < r → ∀ (y : Phys) (ω : sphere (0 : Phys) 1),
      J₀ (F (r • (ω : Phys), y)) =
        ((Yk ⟨0, 0⟩ (ω : Phys) : ℝ) : ℂ) • A0 (r, y) + Ft (r • (ω : Phys), y) :=
    fun hr y ω => masked_field_sphere_split F J₀ hr y ω
  have hc : ∀ ω : sphere (0 : Phys) 1, ‖((Yk ⟨0, 0⟩ (ω : Phys) : ℝ) : ℂ)‖ ≤ c₀ := fun ω => by
    rw [Complex.norm_real, Real.norm_eq_abs, Yk_zero_const]
  have hYc : Continuous fun ω : sphere (0 : Phys) 1 => ((Yk ⟨0, 0⟩ (ω : Phys) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_Yk _).comp continuous_subtype_val)
  have hEm : ∀ (r : ℝ) (y : Phys),
      AEStronglyMeasurable (fun ω : sphere (0 : Phys) 1 => Ft (r • (ω : Phys), y)) sphMeasure :=
    fun r y => (hFt.comp_measurable
      ((measurable_subtype_coe.const_smul r).prodMk measurable_const)).aestronglyMeasurable
  have hwn : ∀ r y, ‖w (r, y)‖ ≤ Real.sqrt C₀ * Real.sqrt N := fun r y => by
    rw [← Real.sqrt_mul hC₀]; exact Real.le_sqrt_of_sq_le (hwb r y)
  -- measurability of the target sets
  have hL1 : Measurable fun p : ℝ × Phys =>
      ∫⁻ ω, ‖J₀ (F (p.1 • (ω : Phys), p.2))‖ₑ ∂sphMeasure := by
    have hm : Measurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 =>
        ((q.1.1 • (q.2 : Phys), q.1.2) : Phys × Phys) :=
      (measurable_fst.fst.smul (measurable_subtype_coe.comp measurable_snd)).prodMk
        measurable_fst.snd
    exact ((J₀.continuous.comp_stronglyMeasurable (hF.comp_measurable hm)).eNorm).lintegral_prod_right'
  have hL2 : Measurable fun p : ℝ × (Phys × Phys) =>
      ∫⁻ ω, ‖J₀ (F (p.1 • (ω : Phys), p.2.1)) - J₀ (F (p.1 • (ω : Phys), p.2.2))‖ₑ ∂sphMeasure := by
    have hm1 : Measurable fun q : (ℝ × (Phys × Phys)) × sphere (0 : Phys) 1 =>
        ((q.1.1 • (q.2 : Phys), q.1.2.1) : Phys × Phys) :=
      (measurable_fst.fst.smul (measurable_subtype_coe.comp measurable_snd)).prodMk
        measurable_fst.snd.fst
    have hm2 : Measurable fun q : (ℝ × (Phys × Phys)) × sphere (0 : Phys) 1 =>
        ((q.1.1 • (q.2 : Phys), q.1.2.2) : Phys × Phys) :=
      (measurable_fst.fst.smul (measurable_subtype_coe.comp measurable_snd)).prodMk
        measurable_fst.snd.snd
    exact (((J₀.continuous.comp_stronglyMeasurable (hF.comp_measurable hm1)).sub
      (J₀.continuous.comp_stronglyMeasurable (hF.comp_measurable hm2))).eNorm).lintegral_prod_right'
  have hTr := ae_restrict_of_ae (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
    ((ae_restrict_iff' measurableSet_Ioc).1 hT)
  constructor
  · let SB : Set (ℝ × Phys) := {p | p.1 < a → p.1 ≤ ρ / 2 → ‖p.2‖ < b → ‖p.2‖ < s / 2 →
      ∫⁻ ω, ‖J₀ (F (p.1 • (ω : Phys), p.2))‖ₑ ∂sphMeasure ≤
        ENNReal.ofReal ((σ * c₀ * Real.sqrt C₀ + Ct) * (Real.sqrt N + Real.sqrt (D p.1)))}
    have hSBm : MeasurableSet SB := by
      refine measurableSet_imp (measurableSet_lt measurable_fst measurable_const)
        (measurableSet_imp (measurableSet_le measurable_fst measurable_const)
        (measurableSet_imp (measurableSet_lt measurable_snd.norm measurable_const)
        (measurableSet_imp (measurableSet_lt measurable_snd.norm measurable_const) ?_)))
      exact measurableSet_le hL1 (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (measurable_const.add (Real.continuous_sqrt.measurable.comp (hDm.comp measurable_fst)))))
    have hr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ y ∂(volume : Measure Phys), (r, y) ∈ SB := by
      filter_upwards [hM0', hTr, ae_restrict_mem measurableSet_Ioi] with r hr0 hrT hrpos
      by_cases hrρ : r ≤ ρ / 2
      · obtain ⟨hT1, -⟩ := hrT ⟨hrpos, hrρ⟩
        have hT1' := (ae_restrict_iff' measurableSet_ball).1 hT1
        filter_upwards [hr0, hT1'] with y hy0 hyT
        intro ha _ hb hs2
        obtain ⟨hyI, hyle⟩ := hyT (mem_ball_zero_iff.2 hs2)
        have hA : A0 (r, y) = Real.exp (-(κ * r + ζ * ‖y‖)) • w (r, y) := hy0 ha hb
        obtain ⟨hI, hle⟩ := integral_norm_smul_add_le hYc hc (A0 (r, y)) (hEm r y) hyI
        have hAn : ‖A0 (r, y)‖ ≤ Real.sqrt C₀ * Real.sqrt N := by
          rw [hA, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have h1 : Real.exp (-(κ * r + ζ * ‖y‖)) ≤ 1 := Real.exp_le_one_iff.2 (by
            have := mul_nonneg hκ hrpos.le; have := mul_nonneg hζ (norm_nonneg y); linarith)
          calc _ ≤ 1 * (Real.sqrt C₀ * Real.sqrt N) :=
                mul_le_mul h1 (hwn r y) (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
        have hvm : AEStronglyMeasurable (fun ω : sphere (0 : Phys) 1 =>
            ((Yk ⟨0, 0⟩ (ω : Phys) : ℝ) : ℂ) • A0 (r, y) + Ft (r • (ω : Phys), y)) sphMeasure :=
          (hYc.smul continuous_const).aestronglyMeasurable.add (hEm r y)
        have hIv := (integrable_norm_iff hvm).1 hI
        show ∫⁻ ω, ‖J₀ (F (r • (ω : Phys), y))‖ₑ ∂sphMeasure ≤
          ENNReal.ofReal ((σ * c₀ * Real.sqrt C₀ + Ct) * (Real.sqrt N + Real.sqrt (D r)))
        have heq : ∫⁻ ω, ‖J₀ (F (r • (ω : Phys), y))‖ₑ ∂sphMeasure =
            ∫⁻ ω, ‖((Yk ⟨0, 0⟩ (ω : Phys) : ℝ) : ℂ) • A0 (r, y) + Ft (r • (ω : Phys), y)‖ₑ
              ∂sphMeasure :=
          lintegral_congr fun ω => by rw [hsplit hrpos y ω]
        rw [heq, ← ofReal_integral_norm_eq_lintegral_eNorm hIv]
        refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
        have hsD := Real.sqrt_nonneg (D r)
        have hsN := Real.sqrt_nonneg N
        have hsC := Real.sqrt_nonneg C₀
        have hc0 : 0 ≤ c₀ := abs_nonneg _
        calc σ * (c₀ * ‖A0 (r, y)‖) + ∫ ω, ‖Ft (r • (ω : Phys), y)‖ ∂sphMeasure
            ≤ σ * (c₀ * (Real.sqrt C₀ * Real.sqrt N)) + Ct * Real.sqrt (D r) := by
              gcongr
          _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hσ0 hc0) hsC, mul_nonneg hCt hsN]
      · exact Eventually.of_forall fun y _ h => absurd h hrρ
    have hy := (Measure.ae_ae_comm (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := (volume : Measure Phys)) (p := fun r y => (r, y) ∈ SB) hSBm).1 hr
    have := ae_prod_norm_of_ae' (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      (volume : Measure Phys) hSBm hy
    filter_upwards [this] with z hz
    exact hz
  · let SP : Set (ℝ × (Phys × Phys)) := {p | p.1 < a → p.1 ≤ ρ / 2 → ‖p.2.1‖ < b →
      ‖p.2.2‖ < b → ‖p.2.1‖ < s / 2 → ‖p.2.2‖ < s / 2 → ‖p.2.1‖ ≤ 1 → ‖p.2.2‖ ≤ 1 →
      ∫⁻ ω, ‖J₀ (F (p.1 • (ω : Phys), p.2.1)) - J₀ (F (p.1 • (ω : Phys), p.2.2))‖ₑ ∂sphMeasure ≤
        ENNReal.ofReal ((σ * c₀ * Real.sqrt C₀ + Ct) * (Real.sqrt N * (3 + 2 * ζ) +
          Real.sqrt (D p.1)) * Real.sqrt ‖p.2.1 - p.2.2‖)}
    have hSPm : MeasurableSet SP := by
      have hn1 : Measurable fun p : ℝ × (Phys × Phys) => ‖p.2.1‖ := measurable_snd.fst.norm
      have hn2 : Measurable fun p : ℝ × (Phys × Phys) => ‖p.2.2‖ := measurable_snd.snd.norm
      refine measurableSet_imp (measurableSet_lt measurable_fst measurable_const)
        (measurableSet_imp (measurableSet_le measurable_fst measurable_const)
        (measurableSet_imp (measurableSet_lt hn1 measurable_const)
        (measurableSet_imp (measurableSet_lt hn2 measurable_const)
        (measurableSet_imp (measurableSet_lt hn1 measurable_const)
        (measurableSet_imp (measurableSet_lt hn2 measurable_const)
        (measurableSet_imp (measurableSet_le hn1 measurable_const)
        (measurableSet_imp (measurableSet_le hn2 measurable_const) ?_)))))))
      refine measurableSet_le hL2 (ENNReal.measurable_ofReal.comp ?_)
      exact (measurable_const.mul (measurable_const.add
        (Real.continuous_sqrt.measurable.comp (hDm.comp measurable_fst)))).mul
        (Real.continuous_sqrt.measurable.comp (measurable_snd.fst.sub measurable_snd.snd).norm)
    have hr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        ∀ᵐ q ∂(volume : Measure (Phys × Phys)), (r, q) ∈ SP := by
      filter_upwards [hM0', hTr, ae_restrict_mem measurableSet_Ioi] with r hr0 hrT hrpos
      by_cases hrρ : r ≤ ρ / 2
      · obtain ⟨-, hT2⟩ := hrT ⟨hrpos, hrρ⟩
        rw [Measure.prod_restrict] at hT2
        have hT2' := (ae_restrict_iff' (measurableSet_ball.prod measurableSet_ball)).1 hT2
        have hq1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Phys))
          (ν := (volume : Measure Phys))).ae hr0
        have hq2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Phys))
          (ν := (volume : Measure Phys))).ae hr0
        filter_upwards [hq1, hq2, hT2'] with q h1 h2 hqT
        intro ha _ hb1 hb2 hs1 hs2 hy1 hy2
        obtain ⟨hqI, hqle⟩ := hqT ⟨mem_ball_zero_iff.2 hs1, mem_ball_zero_iff.2 hs2⟩
        have hA1 : A0 (r, q.1) = Real.exp (-(κ * r + ζ * ‖q.1‖)) • w (r, q.1) := h1 ha hb1
        have hA2 : A0 (r, q.2) = Real.exp (-(κ * r + ζ * ‖q.2‖)) • w (r, q.2) := h2 ha hb2
        have hEm2 : AEStronglyMeasurable (fun ω : sphere (0 : Phys) 1 =>
            Ft (r • (ω : Phys), q.1) - Ft (r • (ω : Phys), q.2)) sphMeasure :=
          (hEm r q.1).sub (hEm r q.2)
        obtain ⟨hI, hle⟩ := integral_norm_smul_add_le hYc hc (A0 (r, q.1) - A0 (r, q.2)) hEm2 hqI
        have hAd : ‖A0 (r, q.1) - A0 (r, q.2)‖ ≤
            Real.sqrt (C₀ * N) * (1 + 2 * ζ) * Real.sqrt ‖q.1 - q.2‖ := by
          rw [hA1, hA2]
          exact gauged_diff_le (mul_nonneg hC₀ hN0) hκ hζ hwb
            (fun r y y' => (hwh r y y').trans_eq (by ring)) hrpos.le hy1 hy2
        have hvm : AEStronglyMeasurable (fun ω : sphere (0 : Phys) 1 =>
            ((Yk ⟨0, 0⟩ (ω : Phys) : ℝ) : ℂ) • (A0 (r, q.1) - A0 (r, q.2)) +
              (Ft (r • (ω : Phys), q.1) - Ft (r • (ω : Phys), q.2))) sphMeasure :=
          (hYc.smul continuous_const).aestronglyMeasurable.add hEm2
        have hIv := (integrable_norm_iff hvm).1 hI
        show ∫⁻ ω, ‖J₀ (F (r • (ω : Phys), q.1)) - J₀ (F (r • (ω : Phys), q.2))‖ₑ ∂sphMeasure ≤
          ENNReal.ofReal ((σ * c₀ * Real.sqrt C₀ + Ct) * (Real.sqrt N * (3 + 2 * ζ) +
            Real.sqrt (D r)) * Real.sqrt ‖q.1 - q.2‖)
        have heq : ∫⁻ ω, ‖J₀ (F (r • (ω : Phys), q.1)) - J₀ (F (r • (ω : Phys), q.2))‖ₑ
              ∂sphMeasure =
            ∫⁻ ω, ‖((Yk ⟨0, 0⟩ (ω : Phys) : ℝ) : ℂ) • (A0 (r, q.1) - A0 (r, q.2)) +
              (Ft (r • (ω : Phys), q.1) - Ft (r • (ω : Phys), q.2))‖ₑ ∂sphMeasure :=
          lintegral_congr fun ω => by
            rw [hsplit hrpos q.1 ω, hsplit hrpos q.2 ω, smul_sub]; abel_nf
        rw [heq, ← ofReal_integral_norm_eq_lintegral_eNorm hIv]
        refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
        have hsD := Real.sqrt_nonneg (D r)
        have hsN := Real.sqrt_nonneg N
        have hsC := Real.sqrt_nonneg C₀
        have hsq := Real.sqrt_nonneg ‖q.1 - q.2‖
        have hc0 : 0 ≤ c₀ := abs_nonneg _
        rw [Real.sqrt_mul hC₀] at hAd
        have k1 : σ * (c₀ * ‖A0 (r, q.1) - A0 (r, q.2)‖) ≤
            σ * c₀ * Real.sqrt C₀ * (Real.sqrt N * (3 + 2 * ζ)) * Real.sqrt ‖q.1 - q.2‖ := by
          have : ‖A0 (r, q.1) - A0 (r, q.2)‖ ≤
              Real.sqrt C₀ * (Real.sqrt N * (3 + 2 * ζ)) * Real.sqrt ‖q.1 - q.2‖ :=
            hAd.trans (by
              have : Real.sqrt C₀ * Real.sqrt N * (1 + 2 * ζ) ≤
                  Real.sqrt C₀ * (Real.sqrt N * (3 + 2 * ζ)) := by
                nlinarith [mul_nonneg hsC hsN]
              exact mul_le_mul_of_nonneg_right this hsq)
          calc σ * (c₀ * ‖A0 (r, q.1) - A0 (r, q.2)‖)
              ≤ σ * (c₀ * (Real.sqrt C₀ * (Real.sqrt N * (3 + 2 * ζ)) * Real.sqrt ‖q.1 - q.2‖)) := by
                gcongr
            _ = _ := by ring
        have k2 : (σ * c₀ * Real.sqrt C₀ + Ct) * (Real.sqrt N * (3 + 2 * ζ) + Real.sqrt (D r)) *
              Real.sqrt ‖q.1 - q.2‖ =
            σ * c₀ * Real.sqrt C₀ * (Real.sqrt N * (3 + 2 * ζ)) * Real.sqrt ‖q.1 - q.2‖ +
              (Ct * Real.sqrt (D r) * Real.sqrt ‖q.1 - q.2‖ +
                (σ * c₀ * Real.sqrt C₀ * Real.sqrt (D r) +
                  Ct * (Real.sqrt N * (3 + 2 * ζ))) * Real.sqrt ‖q.1 - q.2‖) := by ring
        have k3 : 0 ≤ (σ * c₀ * Real.sqrt C₀ * Real.sqrt (D r) +
            Ct * (Real.sqrt N * (3 + 2 * ζ))) * Real.sqrt ‖q.1 - q.2‖ := by positivity
        rw [k2]
        linarith
      · exact Eventually.of_forall fun q _ h => absurd h hrρ
    have hy := (Measure.ae_ae_comm (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := (volume : Measure (Phys × Phys))) (p := fun r q => (r, q) ∈ SP) hSPm).1 hr
    have := ae_prod_norm_of_ae' (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      (volume : Measure (Phys × Phys)) hSPm hy
    filter_upwards [this] with z hz
    exact hz

end ThermalCrystals.Ground
