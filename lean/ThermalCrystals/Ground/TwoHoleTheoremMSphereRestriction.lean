import ThermalCrystals.Ground.TwoHoleLeafStatements
import ThermalCrystals.Ground.AngularProjection

/-! # Restriction of a measurable sphere of receiver jets -/

noncomputable section

open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground

private theorem localJetIntegral_mono_domain {n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {U V : Set (EuclideanSpace ℝ (Fin n))} (hUV : U ⊆ V)
    {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H} (hJ : IsHilbertSobolevJetOn V p J) :
    ∀ k w, k + w.length ≤ p → localJetIntegral U J k w ≤ localJetIntegral V J k w := by
  intro k
  induction k with
  | zero =>
    intro w hw
    simp only [localJetIntegral]
    exact integral_mono_measure (Measure.restrict_mono hUV le_rfl)
      (ae_of_all _ fun _ => sq_nonneg _)
      ((hJ.memLp w (by simpa only [zero_add] using hw)).integrable_norm_pow (by norm_num))
  | succ k ih =>
    intro w hw
    simp only [localJetIntegral]
    exact Finset.sum_le_sum fun i _ => ih (i :: w) (by simp only [List.length_cons]; omega)

private theorem localJetIntegral_measurable {H : Type*} [NormedAddCommGroup H]
    (V : Set Phys) (J : Phys → List (Fin 3) → Phys → H)
    (hm : ∀ w, StronglyMeasurable (fun z : Phys × Phys => J z.1 w z.2)) :
    ∀ k w, Measurable (fun x => localJetIntegral V (J x) k w) := by
  intro k
  induction k with
  | zero =>
    intro w
    simpa only [localJetIntegral, Pi.pow_apply] using
      (((hm w).norm.pow 2).integral_prod_right' (ν := (volume : Measure Phys).restrict V)).measurable
  | succ k ih =>
    intro w
    simp only [localJetIntegral]
    exact Finset.measurable_fun_sum _ fun i _ => ih (i :: w)

private theorem theoremM_localJetIntegral_nonneg {H : Type*} [NormedAddCommGroup H]
    (U : Set Phys) (J : List (Fin 3) → Phys → H) :
    ∀ k w, 0 ≤ localJetIntegral U J k w := by
  intro k
  induction k with
  | zero => exact fun _ => integral_nonneg fun _ => sq_nonneg _
  | succ k ih => exact fun w => Finset.sum_nonneg fun i _ => ih (i :: w)

/-- Receiver restriction of the sphere-jet estimate when the jet witness has
jointly measurable levels. This makes explicit the measurability needed to
compare the two integrals on the sphere. -/
theorem theoremM_sphereTail_restrict_receiver {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {r s s' : ℝ} (hr : 0 < r) (hs : s' ≤ s)
    {f : Phys × Phys → H} {J : Phys → List (Fin 3) → Phys → H} {D : ℝ → ℝ}
    (hm : ∀ w, StronglyMeasurable (fun z : Phys × Phys => J z.1 w z.2))
    (hloc : ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
      (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), J x [] y = f (x, y)) ∧
      IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (J x))
    (hsph : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 (r / 2)),
      Integrable (fun ω : sphere (0 : Phys) 1 => localJetNormSq (ball (0 : Phys) s)
        (J (t • (ω : Phys))) 2) sphMeasure ∧
      integral sphMeasure (fun u : sphere (0 : Phys) 1 =>
        localJetNormSq (ball (0 : Phys) s) (J (t • (u : Phys))) 2) ≤ D t) :
    (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
      (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s'), J x [] y = f (x, y)) ∧
      IsHilbertSobolevJetOn (ball (0 : Phys) s') 2 (J x)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 (r / 2)),
      Integrable (fun ω : sphere (0 : Phys) 1 => localJetNormSq (ball (0 : Phys) s')
        (J (t • (ω : Phys))) 2) sphMeasure ∧
      integral sphMeasure (fun u : sphere (0 : Phys) 1 =>
        localJetNormSq (ball (0 : Phys) s') (J (t • (u : Phys))) 2) ≤ D t) := by
  have hsub : ball (0 : Phys) s' ⊆ ball 0 s := ball_subset_ball hs
  constructor
  · filter_upwards [hloc] with x hx
    exact ⟨ae_restrict_of_ae_restrict_of_subset hsub hx.1,
      ⟨fun w hw => (hx.2.memLp w hw).mono_measure (Measure.restrict_mono hsub le_rfl),
        fun w hw φ hφ hc hp v => hx.2.weak w hw φ hφ hc (hp.trans hsub) v⟩⟩
  have hgood : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball (0 : Phys) r →
      IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (J x) :=
    (ae_restrict_iff' measurableSet_ball).1 (hloc.mono fun _ hx => hx.2)
  have hmN : Measurable (fun x => localJetNormSq (ball (0 : Phys) s') (J x) 2) :=
    Finset.measurable_fun_sum _ fun k _ => localJetIntegral_measurable _ J hm k []
  have hcast := ae_restrict_of_ae_restrict_of_subset
    (show Ioc (0 : ℝ) (r / 2) ⊆ Ioi 0 from fun _ hx => hx.1) (ae_sphere_of_ae hgood)
  filter_upwards [hcast, hsph, ae_restrict_mem measurableSet_Ioc] with t hlocal ht htm
  have hcmp : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      localJetNormSq (ball (0 : Phys) s') (J (t • (ω : Phys))) 2 ≤
        localJetNormSq (ball (0 : Phys) s) (J (t • (ω : Phys))) 2 := by
    filter_upwards [hlocal] with ω hω
    have hx : t • (ω : Phys) ∈ ball (0 : Phys) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos htm.1,
        norm_eq_of_mem_sphere ω, mul_one]
      linarith [htm.2]
    exact Finset.sum_le_sum fun k hk => localJetIntegral_mono_domain hsub (hω hx) k [] (by
      have := Finset.mem_range.mp hk
      simp only [List.length_nil, add_zero]
      omega)
  have hmS : AEStronglyMeasurable (fun u : sphere (0 : Phys) 1 =>
      localJetNormSq (ball (0 : Phys) s') (J (t • (u : Phys))) 2) sphMeasure :=
    (hmN.comp (measurable_subtype_coe.const_smul t)).aestronglyMeasurable
  have hInt : Integrable (fun u : sphere (0 : Phys) 1 =>
      localJetNormSq (ball (0 : Phys) s') (J (t • (u : Phys))) 2) sphMeasure :=
    ht.1.mono' hmS (hcmp.mono fun ω hw => by
    have hn : 0 ≤ localJetNormSq (ball (0 : Phys) s') (J (t • (ω : Phys))) 2 :=
      Finset.sum_nonneg fun k _ => theoremM_localJetIntegral_nonneg _ _ k []
    simpa only [Real.norm_of_nonneg hn] using hw)
  exact ⟨hInt, (integral_mono_ae hInt ht.1 hcmp).trans ht.2⟩

end ThermalCrystals.Ground
