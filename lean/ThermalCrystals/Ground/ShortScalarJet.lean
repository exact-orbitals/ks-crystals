import ThermalCrystals.Ground.ShortTraceDecay
import ThermalCrystals.Ground.ShortPhysicalLift
import ThermalCrystals.Ground.ShortFormJet
import ThermalCrystals.Ground.TheoremJScalarGainParts

/-! Scalar mixed energy for a bounded test on the outer masked harmonic column. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

private theorem undo_axis_gauge {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {ζ t L η : ℝ} (hζ : 0 ≤ ζ) (ht : t ≤ L) (v : K)
    (small : ‖Real.exp (-ζ * t) • v‖ ≤ η) : ‖v‖ ≤ Real.exp (ζ * L) * η := by
  calc
    ‖v‖ = ‖Real.exp (ζ * t) • Real.exp (-ζ * t) • v‖ := by
      rw [smul_smul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_smul]
    _ = Real.exp (ζ * t) * ‖Real.exp (-ζ * t) • v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hζ))
      small (norm_nonneg _) (Real.exp_pos _).le

private theorem undo_scalar_gauge {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K] (A : K →L[ℝ] ℂ) (P : K →L[ℂ] K)
    (κ ζ r t : ℝ) (v : K) :
    A (P v) = (Real.exp (-κ * r - ζ * t) : ℂ) *
      A (P (Real.exp (κ * r + ζ * t) • v)) := by
  rw [ContinuousLinearMap.map_smul_of_tower P (Real.exp (κ * r + ζ * t)) v,
    map_smul,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
    show -κ * r - ζ * t + (κ * r + ζ * t) = 0 by ring,Real.exp_zero,Complex.ofReal_one,one_mul]

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

theorem scalar_jet {s L ρ U : ℝ} {d : ℕ} {b : Fin (2*d+1)} {φ : ℕ → ℕ}
    (hd : d ≤ T.q) (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ)
    (x : ∀ n, T.TestColumn (φ n)) (bound : ∀ᶠ n in atTop, ‖x n‖ ≤ U) :
    ∃ N : ℕ, ∀ (ν : ℕ → ℕ), StrictMono ν → (∀ n, N ≤ ν n) →
      JOrigin.formEnergy (d := d) L (fun n z =>
        let j := φ (ν n)
        let E := T.seq.ensemble j
        inner ℂ (x (ν n)) (E.twoHolePhysicalSmoothMask c R (2*s)
          (E.twoHoleHarmonicCoeff (T.two j) c R d b ‖z.1‖ z.2))) := by
  obtain ⟨B,tail⟩ := lift d (by omega) b
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tail.and bound)
  refine ⟨N,?_⟩
  intro ν mono late
  choose J hJ using fun n => (hN (ν n) (late n)).1.1
  choose W hW using fun n => (hN (ν n) (late n)).1.2
  let A := fun n => (innerSL ℂ (x (ν n))).restrictScalars ℝ
  have cap (n : ℕ) : ‖A n‖ ≤ U := by
    rw [ContinuousLinearMap.norm_restrictScalars,innerSL_apply_norm]
    exact (hN (ν n) (late n)).2
  let F := fun n u v z => A n (W n u v z)
  refine ⟨twoHoleKappa Z d,M.charge T.p.1,U^2 * B^2,F,
    fun n => (hW n).1.map_clm (A n),?_,?_,?_⟩
  · intro n
    refine (mixedJetNormSq_map_clm_le (hW n).1 (A n)).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (cap n) 2)
      (hW n).2.1 (mixedJetNormSq_nonneg _ _ _) (sq_nonneg _)
  · intro n
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_ball]
    filter_upwards [(hW n).2.2.2] with z hz mem
    let j := φ (ν n)
    let E := T.seq.ensemble j
    let P := E.twoHolePhysicalSmoothMask c R (2*s)
    let V := E.twoHoleHarmonicCoeff (T.two j) c R d b ‖z.1‖ z.2
    have hx := mem_ball_zero_iff.mpr ((norm_fst_le z).trans_lt (mem_ball_zero_iff.mp mem))
    have hy := mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem))
    change A n (P V) = formGauge (twoHoleKappa Z d) (M.charge T.p.1) z * A n (W n [] [] z)
    rw [hz hx hy]
    exact undo_scalar_gauge (A n) P (twoHoleKappa Z d) (M.charge T.p.1) ‖z.1‖ ‖z.2‖ V
  · refine axis_mass (f := fun n => mixedPointValue (F n) 0) ?_
    intro δ hδ
    have hU := (norm_nonneg _).trans (cap 0)
    let D := (U+1) * Real.exp (M.charge T.p.1 * L)
    have hD : 0 < D := by unfold D; positivity
    filter_upwards [mono.tendsto_atTop.eventually (low (δ/D) (div_pos hδ hD))] with n hn
    intro y hy
    let j := φ (ν n)
    let E := T.seq.ensemble j
    have small := (hn d hd b y (hy.trans_le fit)).1
    rw [E.lift_trace (T.two j) c R Z (M.charge T.p.1) hs hL d b (hJ n) (hW n) hy] at small
    have row := undo_axis_gauge (M.charge_pos T.p.1).le hy.le _ small
    have eq : mixedPointValue (F n) 0 y = A n (mixedPointValue (W n) 0 y) :=
      mixedPointValue_clm (by omega) (by decide) (hW n).1 (A n) 0 y
    change ‖mixedPointValue (F n) 0 y‖ ≤ δ
    rw [eq]
    refine ((A n).le_opNorm _).trans ?_
    calc
      _ ≤ (U+1) * (Real.exp (M.charge T.p.1 * L) * (δ/D)) :=
        mul_le_mul ((cap n).trans (le_add_of_nonneg_right zero_le_one)) row
          (norm_nonneg _) (by positivity)
      _ = δ := by rw [← mul_assoc]; exact mul_div_cancel₀ δ hD.ne'

end ThermalCrystals.Ground.CFinalGDRetained

namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport JOrigin
open private choose_on_tail from ThermalCrystals.Ground.SelectedOriginLocal3
namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- The test column may be chosen separately in each cell. An almost everywhere
identity suffices for the jet, including when the test comes from a graph dual. -/
theorem physical_energy {s L ρ U : ℝ} {d : ℕ} {b : Fin (2*d+1)} {φ : ℕ → ℕ}
    (hd : d ≤ T.q) (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ k ≤ T.q, ∀ (a : Fin (2*k+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s k a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ)
    (f : ℕ → Chart d → ℂ)
    (repr : ∀ᶠ n in atTop, ∃ x : T.TestColumn (φ n), ‖x‖ ≤ U ∧
      f n =ᵐ[volume.restrict (ball 0 L)] fun z =>
        inner ℂ x ((T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
          ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R d b ‖z.1‖ z.2))) :
    ∃ N : ℕ, ∀ ν : ℕ → ℕ, StrictMono ν → (∀ n, N ≤ ν n) →
      formEnergy L (fun n => f (ν n)) := by
  obtain ⟨x,hx⟩ := choose_on_tail (V := fun n => T.TestColumn (φ n)) repr
  obtain ⟨N,energy⟩ := T.scalar_jet (b := b) hd fit low hs hL lift x (hx.mono fun _ h => h.1)
  obtain ⟨K,tail⟩ := eventually_atTop.mp hx
  refine ⟨max N K,fun ν hν late => ?_⟩
  obtain ⟨κ,ζ,B,J,reg,bd,read,axis⟩ := energy ν hν (fun n => (le_max_left _ _).trans (late n))
  refine ⟨κ,ζ,B,J,reg,bd,?_,axis⟩
  intro n
  exact (tail (ν n) ((le_max_right _ _).trans (late n))).2.trans (read n)

end CFinalGDRetained
end ThermalCrystals.Ground
