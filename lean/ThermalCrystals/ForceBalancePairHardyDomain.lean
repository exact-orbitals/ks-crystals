module

public import ThermalCrystals.GibbsPairsHardy
public import ThermalCrystals.CellCoordinates

/-! # The Coulomb interaction of two electrons times a wave function -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace ThermalCrystals.ForceBalance
variable {N : ℕ}

/-- The inverse distance of two electrons in a chart times an `H¹` function is square integrable.
No assumption is made at coinciding positions of electrons of opposite spin. -/
theorem pair_hardy_domain (S : Lattice) (b : Fin 3 → ℝ) {U : Set Phys} (hU : MeasurableSet U)
    (hUD : U ⊆ hardyChartRegion S b) {χ : Phys → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hcD : tsupport χ ⊆ hardyChartRegion S b) (hone : ∀ y ∈ U, χ y = 1)
    (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) (i j : Fin N) (ne : j ≠ i) :
    let p (q : SectorConfig N) (k : Fin N) := chartLift S b (q k).1
    let W := {q : SectorConfig N | p q i ∈ U ∧ p q j ∈ U}
    MemLp (W.indicator (fun q => ‖p q j - p q i‖⁻¹ * ‖u q‖)) 2 (fermionConfigMeasure S N) := by
  intro p W
  classical
  let μ := fermionConfigMeasure S N
  let A := W.indicator (fun q => ‖p q j-p q i‖⁻¹ * ‖u q‖)
  have hp (k) : Measurable (fun q => p q k) :=
    (measurePreserving_hardyChartPosition S b).measurable.comp (measurable_fst.comp (measurable_pi_apply k))
  have mW : MeasurableSet W := (hU.preimage (hp i)).inter (hU.preimage (hp j))
  have mA : AEStronglyMeasurable A μ :=
    (((hp j).sub (hp i)).norm.inv.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).norm).indicator mW
  apply (memLp_two_iff_integrable_sq_norm mA).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable (mA.norm.pow 2) (ae_of_all _ fun _ => sq_nonneg _)).mp
  by_cases h : U.Nonempty
  · obtain ⟨x,hx⟩ := h
    have bnd := spectator_two_hardy_bounds_finite S b hU hU (Subset.rfl) hUD hχ hc hcD hone
      (ι:=Unit) (fun _ => 1) (by simp) (fun _ => u) (fun _ => hu) (ε:=1) one_pos x hx
    simp only [Finset.univ_unique,Finset.sum_singleton,one_mul] at bnd
    let c := ENNReal.ofReal (Real.exp (2*(N:ℝ)))
    let F q := hardyPairObservable 1 U U (p q) (p q) * ENNReal.ofReal (‖u q‖^2)
    have fin : (∫⁻ q, F q ∂μ) < ⊤ := lt_of_le_of_lt bnd.2.1 bnd.2.2
    have per (q : SectorConfig N) : ENNReal.ofReal (‖A q‖^2) ≤ c*F q := by
      by_cases active : q ∈ W
      · obtain ⟨hi,hj⟩ := active
        let n := (hardySpectators U (p q) i).card
        have card : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by simpa only [Fintype.card_fin] using Finset.card_le_univ (hardySpectators U (p q) i))
        have ec : 1 ≤ Real.exp (2*(N:ℝ))*((1+(n:ℝ))^2 * Real.exp (-(2*1*n))) := by
          calc
            1 ≤ Real.exp (2*(N:ℝ) + -(2*1*n)) := Real.one_le_exp (by linarith)
            _ = Real.exp (2*(N:ℝ))*Real.exp (-(2*1*n)) := Real.exp_add _ _
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
              calc
                _ = 1 * Real.exp (-(2*1*n)) := (one_mul _).symm
                _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (n:ℝ), (show (0:ℝ) ≤ n by positivity)]) (Real.exp_pos _).le
        have ct : 1 ≤ c * hardySpectatorWeight 1 n := by
          rw [← ENNReal.ofReal_one,hardySpectatorWeight,← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal ec
        let pole := ENNReal.ofReal (‖p q j-p q i‖^2)⁻¹
        have one := Finset.single_le_sum (f:=fun t => ENNReal.ofReal (‖p q t-p q i‖^2)⁻¹)
          (s:=hardySpectators U (p q) i) (fun _ _ => zero_le) ((mem_hardySpectators U _ i j).mpr ⟨ne,hj⟩)
        have outer := Finset.single_le_sum (s:=hardyWindowTags U (p q))
          (f:=fun k => hardySpectatorWeight 1 (hardySpectators U (p q) k).card *
            (∑ t ∈ hardySpectators U (p q) k, ENNReal.ofReal (‖p q t-p q k‖^2)⁻¹))
          (fun _ _ => zero_le) ((mem_hardyWindowTags U _ i).mpr hi)
        have dom : pole ≤ c * hardyPairObservable 1 U U (p q) (p q) := calc
          pole = 1*pole := (one_mul _).symm
          _ ≤ (c*hardySpectatorWeight 1 n)*pole := mul_le_mul_left ct _
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right ((mul_le_mul_right one _).trans outer) _
        change ENNReal.ofReal (‖W.indicator _ q‖^2) ≤ _
        rw [indicator_of_mem (show q ∈ W from ⟨hi,hj⟩)]
        simp only [Real.norm_eq_abs,sq_abs,mul_pow,inv_pow,ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
        simpa only [F,mul_assoc] using mul_le_mul_left dom (ENNReal.ofReal (‖u q‖^2))
      · simp [A,indicator_of_notMem active]
    apply (lt_of_le_of_lt (lintegral_mono per) _).ne
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin
  · have hW : W = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => h ⟨_,hq.1⟩
    simp [A,hW]

end ThermalCrystals.ForceBalance
