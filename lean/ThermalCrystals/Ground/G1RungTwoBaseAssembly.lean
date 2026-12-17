import ThermalCrystals.Ground.G1RungTwoSlicedAssembly
import ThermalCrystals.Ground.G1RungTwoPaidSliced
import ThermalCrystals.Ground.G2TopMixedCutoff

/-! # Assemble the common product using only the bottom receiver law -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

open private g1_slicedJet_measurable g1SlotSum g1SlotSum_nonneg g1_mixedSlotIntegral_le
  from ThermalCrystals.Ground.G1RungTwoSlicedAssembly
open private G2Top.mixed_of_axes from ThermalCrystals.Ground.G2TopMixedCutoff

private theorem g1_bottom_jet {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {k : ℕ} {R : ℝ} (χ : PartialWaveSpace k → ℝ)
    (U : ℕ → List (Fin 3) → ℝ → Phys → K)
    (h : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 R),
      IsHilbertSobolevJet 2 (fun v y => U 0 v (Real.log ‖x‖) y)) :
    ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)),
      IsHilbertSobolevJet 2 (fun v y => g1RungTwoSlicedJet k R χ U [] v (x,y)) := by
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp h] with x hx
  by_cases hmem : x ∈ ball (0 : PartialWaveSpace k) R
  · simpa only [g1RungTwoSlicedJet,chartCutoffJet_nil,indicator_of_mem hmem,
      DyadicAssembly.jet_nil] using (hx hmem).smul (χ x)
  · simpa only [g1RungTwoSlicedJet,chartCutoffJet_nil,indicator_of_notMem hmem,smul_zero] using
      (isHilbertSobolevJet_zero 2 : IsHilbertSobolevJet 2
        (fun _ : List (Fin 3) => fun _ : Phys => (0 : K)))

private theorem g1_slot_on_product {K : Type} [NormedAddCommGroup K] {k : ℕ}
    {f : PartialWaveSpace k × Phys → K} (hm : StronglyMeasurable f)
    {E : Phys → ℝ} (hi : Integrable (fun y => E y ^ 2)) {C : ℝ}
    (hs : ∀ᵐ y : Phys, MemLp (fun x => f (x,y)) 2 volume ∧
      (∫ x, ‖f (x,y)‖^2) ≤ C * E y ^ 2) :
    MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ C * ∫ y, E y ^ 2 := by
  let F := fun z => ‖f z‖^2
  have hF : StronglyMeasurable F := hm.norm.pow 2
  have outer : Integrable (fun y => ∫ x, F (x,y)) := by
    refine (hi.const_mul C).mono' hF.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hs] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hy.2
  have both : Integrable F ((volume : Measure (PartialWaveSpace k)).prod (volume : Measure Phys)) := by
    refine (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact hs.mono fun y h => h.1.integrable_norm_pow two_ne_zero
    · have nonnegNorm (z : PartialWaveSpace k × Phys) : ‖F z‖ = F z :=
        Real.norm_of_nonneg (sq_nonneg _)
      simpa only [nonnegNorm] using outer
  rw [Measure.volume_eq_prod]
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr both,?_⟩
  change (∫ z, F z ∂volume.prod volume) ≤ _
  rw [integral_prod_symm F both,← integral_const_mul]
  exact integral_mono_ae outer (hi.const_mul _) (hs.mono fun _ h => h.2)

/-- The full mixed jet follows from the scalar log laws for every
receiver word and the receiver jet for Euler order zero. All mixed
words already have their product L² cost before weak commutation. -/
theorem g1_rungTwo_base_assembly (k : ℕ) {R ε : ℝ} (hR : 0 < R) (hε : ε < 1/2)
    {χ : PartialWaveSpace k → ℝ} (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ ball 0 R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
      [CompleteSpace K] (P : ℕ → List (Fin 3) → ℝ → Phys → K) (E : Phys → ℝ),
      (∀ j v, StronglyMeasurable (fun z : ℝ × Phys => P j v z.1 z.2)) →
      G1CommonWindowControl k ε R P E →
      (∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys),
        ∀ j < k+1, HasLogShellDerivativeOn (Iio (Real.log (2*R)))
          (fun x => P j v x y) (fun x => P (j+1) v x y)) →
      (∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 R),
        IsHilbertSobolevJet 2 (fun v y => P 0 v (Real.log ‖x‖) y)) →
      let J := g1RungTwoSlicedJet k R χ P
      IsMixedSobolevJet (k+1) 2 J ∧ mixedJetNormSq J (k+1) 2 ≤ C * ∫ y, E y ^ 2 := by
  have margin : 0 < ((2*k+3 : ℕ) : ℝ) - 2 * ((k+1 : ℕ) : ℝ) + 2 * (-ε) := by
    push_cast
    linarith only [hε]
  obtain ⟨A,hA,assemble⟩ := ShellRates.quant_dyadic_assembly.{0} (2*k+3) (k+1) (by omega) hR margin
  choose D hD cost using fun w : List (Fin (2*k+3)) =>
    shellRates_global_cutoff_energy_level_uniform.{0} (p := k+1) hd hc 0 w
  let B := fun w => D w * A
  refine ⟨∑ i ∈ Finset.range (k+2), ∑ l ∈ Finset.range 3, g1SlotSum B i l [],
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      g1SlotSum_nonneg (fun w => mul_nonneg (hD w) hA) _ _ _,?_⟩
  intro K _ _ _ P E hm win radial base J
  have rows (v : List (Fin 3)) (hv : v.length ≤ 2) : ∀ᵐ y : Phys,
      IsHilbertSobolevJet (k+1) (fun w x => J w v (x,y)) ∧
      ∀ w, w.length ≤ k+1 → (∫ x, ‖J w v (x,y)‖ ^ 2) ≤ B w * E y ^ 2 := by
    filter_upwards [radial v hv,win.2.2.2] with y hy hwin
    let u := fun j x => P j v x y
    let G := DyadicAssembly.jet u (2*k+3)
    have hG : IsHilbertSobolevJetOn (ball 0 R) (k+1) G ∧
        localJetNormSq (ball 0 R) G (k+1) ≤ A * E y ^ 2 := by
      have h := assemble K u 0 (E y) (win.2.1 y) hy (hwin v hv)
      have hz : (fun w x => (if w = [] then (0 : K) else 0) + G w x) = G := by
        funext w x
        simp
      change IsHilbertSobolevJetOn (ball 0 R) (k+1)
          (fun w x => (if w = [] then (0 : K) else 0) + G w x) ∧
        localJetNormSq (ball 0 R) (fun w x => (if w = [] then (0 : K) else 0) + G w x)
          (k+1) ≤ A * (‖(0 : K)‖ + E y) ^ 2 at h
      rw [hz] at h
      simpa only [norm_zero,zero_add] using h
    refine ⟨shellRates_global_cutoff_jet measurableSet_ball hG.1 hd hc hs,?_⟩
    intro w hw
    have h := cost w K (ball 0 R) measurableSet_ball G hG.1 (by simpa using hw)
    change (∫ x, ‖J w v (x,y)‖ ^ 2) ≤ D w * localJetNormSq (ball 0 R) G (k+1) at h
    exact h.trans ((mul_le_mul_of_nonneg_left hG.2 (hD w)).trans_eq (mul_assoc _ _ _).symm)
  have mass (w : List (Fin (2*k+3))) (v : List (Fin 3)) (hw : w.length ≤ k+1)
      (hv : v.length ≤ 2) :
      MemLp (J w v) 2 volume ∧ mixedJetIntegral J 0 0 w v ≤ B w * ∫ y, E y ^ 2 := by
    simpa only [J,mixedJetIntegral] using
      (g1_slot_on_product (g1_slicedJet_measurable k R hd P (fun j _ b _ => hm j b) w v hw hv)
        win.2.2.1 ((rows v hv).mono fun _ h => ⟨h.1.memLp w hw,h.2 w hw⟩))
  refine ⟨G2Top.mixed_of_axes (p := k+1) (q := 2) (J := J) (mass [] [] (Nat.zero_le _) (Nat.zero_le _)).1 ?_ ?_,?_⟩
  · intro w v hw hv i
    have hx : HasMixedWeakGradientX (J w v) (fun a => J (a::w) v) :=
      mixedWeakGradientX_of_slices_holds ((mass w v hw.le hv).1.locallyIntegrable (by norm_num))
        (fun a => (mass (a::w) v hw hv).1.locallyIntegrable (by norm_num))
        ((rows v hv).mono fun _ h => h.1.weak w hw)
    refine ⟨(mass w v hw.le hv).1,(mass (i::w) v hw hv).1,?_⟩
    intro φ hφ hφc
    simpa [ite_smul] using hx φ hφ hφc (EuclideanSpace.single i 1)
  · intro v hv i
    have hy : HasMixedWeakGradientY (J [] v) (fun a => J [] (a::v)) :=
      mixedWeakGradientY_of_slices_holds ((mass [] v (Nat.zero_le _) hv.le).1.locallyIntegrable
        (by norm_num)) (fun a => (mass [] (a::v) (Nat.zero_le _) hv).1.locallyIntegrable (by norm_num))
        ((g1_bottom_jet χ P base).mono fun _ h => h.weak v hv)
    refine ⟨(mass [] v (Nat.zero_le _) hv.le).1,(mass [] (i::v) (Nat.zero_le _) hv).1,?_⟩
    intro φ hφ hφc
    simpa [ite_smul] using hy φ hφ hφc (EuclideanSpace.single i 1)
  · unfold mixedJetNormSq
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl => ?_
    exact g1_mixedSlotIntegral_le B J _ (fun w v hw hv => (mass w v hw hv).2)
      i l [] [] (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hl))

end ThermalCrystals.Ground
