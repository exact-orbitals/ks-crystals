import ThermalCrystals.GibbsCellMass
import ThermalCrystals.DirectCountIntegral
import ThermalCrystals.CoverTailRecurrence

/-! # Direct local count moment of the physical Gibbs law

The envelope takes its supremum over centers at one fixed volume. Its support
ends at the actual number of electrons. The constants in the output do not
depend on this finite-volume cap.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

abbrev taggedCount {N : ℕ} (U : Set Cell) (x : Fin N → Cell × Fin 2) : ℝ :=
  regionTagCount (fun z i => (z i).1) U x

theorem measurable_taggedCount {N : ℕ} {U : Set Cell} (hU : MeasurableSet U) :
    Measurable (taggedCount (N := N) U) := by
  classical
  have he : taggedCount (N := N) U = fun x => ∑ i, U.indicator (fun _ => (1 : ℝ)) (x i).1 := by
    funext x
    simp [taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]
  rw [he]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))

private theorem count_le_particles {N : ℕ} (U : Set Cell) (x : Fin N → Cell × Fin 2) :
    taggedCount U x ≤ N := by
  classical
  unfold taggedCount regionTagCount
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun i => (x i).1 ∈ U)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

/-- The shifted count moment used by the Ward estimate is a genuine summable
spectral mixture. Its sum is the local moment of the canonical joint law. -/
theorem GibbsCell.spectralPatchMoment (B : GibbsCell M β l hl) {U : Set Cell}
    (hU : MeasurableSet U) (r : ℕ) :
    let moment := fun n => canonicalGibbs B.levels n *
      ∫ x, (1 + taggedCount U x)^r * ‖B.ψ n x‖^2 ∂fermionConfigMeasure (Λ.supercell l hl) _
    Summable moment ∧ ∑' n, moment n = ∫ x, (1 + taggedCount U x)^r ∂B.configurationLaw := by
  let F := fun x : Fin (M.q*l^3) → Cell × Fin 2 => (1 + taggedCount U x)^r
  have h := B.bounded_observable F
    ((measurable_const.add (measurable_taggedCount hU)).pow_const _)
    (C := (1 + ((M.q*l^3 : ℕ) : ℝ))^r) (fun x => by
      have hn : 0 ≤ taggedCount U x := Nat.cast_nonneg _
      exact ⟨pow_nonneg (by linarith) _, pow_le_pow_left₀ (by linarith)
        (add_le_add_right (count_le_particles U x) _) _⟩)
  simpa only [F, mul_comm (‖_‖^2)] using h

/-- Read the normalized layer-cake bound as the shifted spectral moment used
by Ward. The particle cap proves integrability only; it drops out of the bound. -/
theorem GibbsCell.spectralPatchMoment_bound (B : GibbsCell M β l hl) {U : Set Cell}
    (hU : MeasurableSet U) (k : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (raw : (∫⁻ x, ENNReal.ofReal (taggedCount U x ^ (k+1) / (k+1 : ℝ))
      ∂B.configurationLaw) ≤ ENNReal.ofReal K) :
    (∑' n, canonicalGibbs B.levels n *
      ∫ x, (1 + taggedCount U x)^(k+1) * ‖B.ψ n x‖^2 ∂fermionConfigMeasure (Λ.supercell l hl) _) ≤
      2^(k+1) * (1 + (k+1 : ℝ)*K) := by
  let X := taggedCount (N := M.q*l^3) U
  have hm : Measurable X := measurable_taggedCount hU
  have hn x : 0 ≤ X x := Nat.cast_nonneg _
  have hp : Integrable (fun x => X x^(k+1)) B.configurationLaw := by
    apply (integrable_const (((M.q*l^3 : ℕ) : ℝ)^(k+1))).mono' (hm.pow_const _).aestronglyMeasurable
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (pow_nonneg (hn x) _)).trans_le
      (pow_le_pow_left₀ (hn x) (count_le_particles _ x) _)
  have hk : 0 < (k+1 : ℝ) := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (hp.div_const (k+1 : ℝ))
    (ae_of_all _ fun x => div_nonneg (pow_nonneg (hn x) _) hk.le), integral_div] at raw
  have hbound := (div_le_iff₀ hk).mp ((ENNReal.ofReal_le_ofReal_iff hK).mp raw)
  have hshift x : (1 + X x)^(k+1) ≤ 2^(k+1) * (1 + X x^(k+1)) := by
    rcases le_total (X x) 1 with h | h
    · have h₁ := pow_le_pow_left₀ (show 0 ≤ 1 + X x by linarith [hn x])
        (show 1 + X x ≤ 2 by linarith) (k+1)
      nlinarith [mul_nonneg (show 0 ≤ (2 : ℝ)^(k+1) by positivity) (pow_nonneg (hn x) (k+1))]
    · have h₁ := pow_le_pow_left₀ (show 0 ≤ 1 + X x by linarith [hn x])
        (show 1 + X x ≤ 2 * X x by linarith) (k+1)
      rw [mul_pow] at h₁
      linarith [show 0 ≤ (2 : ℝ)^(k+1) by positivity]
  rw [(B.spectralPatchMoment hU (k+1)).2]
  have hi : Integrable (fun x => 2^(k+1) * (1 + X x^(k+1))) B.configurationLaw :=
    ((integrable_const (1 : ℝ)).add hp).const_mul _
  have hj : Integrable (fun x => (1 + X x)^(k+1)) B.configurationLaw :=
    hi.mono' ((measurable_const.add hm).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (pow_nonneg (by linarith [hn x]) _)).trans_le (hshift x))
  have hh := integral_mono hj hi hshift
  rw [integral_const_mul, integral_add (integrable_const _) hp] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end ThermalCrystals.PhysicalBoundary
