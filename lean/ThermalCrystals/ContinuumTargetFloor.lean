import ThermalCrystals.ContinuumTargetConstant
import ThermalCrystals.ContinuumTargetResolventLift
import ThermalCrystals.ContinuumTargetSpectralFloor
import ThermalCrystals.ContinuumTargetZoneFloor
import ThermalCrystals.ContinuumTargetResolventContraction
import ThermalCrystals.Uniqueness.GibbsL2Forms

/-! Positive temperature gives a strictly positive uniform density floor on
each real L² trial-potential ball, before prescribing the density or mass. -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open Passage ForwardRegularity

/-- At large shifts every interacting resolvent on an L² potential ball
has arbitrarily small L²→L∞ norm, uniformly over all Bloch fibres. -/
theorem small_resolvent_ball (L : Lattice) {W d : ℝ} (hW : 0 ≤ W) (hd : 0 < d) :
    ∃ S > (0:ℝ), ∀ (v : Lp ℝ 2 μcell), ‖v‖ ≤ W → ∀ κ : BZ, ∀ E : Eigenbasis L v κ.val,
      ∃ gap : ∀ i, 1 ≤ E.ε i+S, ∀ f, ∀ᵐ x ∂μcell,
        ‖spectralResolvent E S gap f x‖ ≤ d * ‖f‖ := by
  let a := min (d/2) (1/(2*(W+1)))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  obtain ⟨T,_,hb⟩ := l2_ball_common_shift L hW
  obtain ⟨S,hTS,hS,hR⟩ := ((eventually_ge_atTop T).and (eventually_norm_freeResolventTop_lt L ha)).exists
  refine ⟨S,by linarith,fun v hv κ E => ?_⟩
  have hv' : lpNorm (v:Cell→ℝ) 2 μcell ≤ W := by rwa [← toReal_eLpNorm,← Lp.norm_def]
  have gap (i) : 1 ≤ E.ε i+S := by
    have h := shifted_gap E (half_pos (kinCoercConst_pos L)).le
      (hb v (Lp.memLp v) hv' κ.val κ.property) i
    linarith
  refine ⟨gap,fun f => ?_⟩
  let R := freeResolventTop L κ S hS
  have hsmall : ‖R‖ * ‖potMul (Lp.memLp v)‖ ≤ 1/2 := by
    apply (mul_le_mul (hR κ).le ((potMul_norm_le _).trans hv') (norm_nonneg _) ha.le).trans
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _ : a ≤ _) hW).trans
    rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨y,hy,hN⟩ := fixed_solution R (potMul (Lp.memLp v)) hsmall f
  obtain ⟨hyD,hweak⟩ := physical_weak_of_fixed L κ.property (Lp.memLp v) hS R
    (freeResolventTop_coeff L κ S hS) f y hy
  have hsame := weak_eq_spectral E S gap f hyD hweak
  have hY : lpNorm (y:Cell→ℂ) ∞ μcell = ‖y‖ := by rw [← toReal_eLpNorm,Lp.norm_def]
  have hR' : 2*‖R‖ ≤ d := by linarith only [(hR κ).le.trans (min_le_left _ _)]
  filter_upwards [hsame,ae_le_lpNorm_exponent_top (Lp.memLp y)] with x hs hx
  rw [← hs]
  exact (hx.trans_eq hY).trans (hN.trans (mul_le_mul_of_nonneg_right hR' (norm_nonneg _)))

/-- The uniform physical floor of the grand-canonical continuum diagonal.
Each trial has its own filling. All fibres use the same real potential and
the same chemical level. -/
theorem trial_ball_density_floor (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {W : ℝ} (hW : 0 ≤ W) :
    ∃ m > (0:ℝ), ∀ (v : Lp ℝ 2 μcell), ‖v‖ ≤ W → ∀ r : Cell → ℝ,
      BlochFDRep L β μ v r → ∀ᵐ x ∂cellMeasure L, m ≤ r x := by
  obtain ⟨A,hA,graph⟩ := constant_graph_ball L W
  let d := 1/(4*(A+1))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨S,hS,res⟩ := small_resolvent_ball L hW hd
  refine ⟨(fd β μ S / 4) / L.vol,div_pos (div_pos (fd_pos β μ S) (by norm_num)) (vol_pos L),fun v hv r B => ?_⟩
  apply physical_floor_of_fibre_floor B
  intro k hk
  let κ : BZ := ⟨k,hk⟩
  let E := B.E k
  obtain ⟨g,hg,hcoef⟩ := graph v hv κ E
  obtain ⟨gap,hres⟩ := res v hv κ E
  have hsmall : d*(2*‖g‖) ≤ 1/2 := by
    dsimp [d]
    rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hs := ((Uniqueness.GibbsFormBounds.of_memLp_two (L:=L) (Lp.memLp v)).occupation hk E hβ μ).1
  exact fibre_floor_of_resolvent E hβ hS hs (B.summable k hk) gap g hcoef hd.le hsmall hres

end ThermalCrystals.ContinuumTarget
