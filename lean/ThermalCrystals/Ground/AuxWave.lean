import ThermalCrystals.Ground.AuxTests
import ThermalCrystals.Ground.NormingPhysicalSupport
import ThermalCrystals.Ground.NormingWaveEnergy

/-! Split a form vector into a small ambient residual and a wave test with
an ambient representative for its form pairing. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ComplexOrder CStarAlgebra
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

private theorem wave_part {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ι : H →L[ℂ] V) (contract : ‖ι‖ ≤ 1) {h : ℝ} (hh : 0 < h) (θ : H) :
    ∃ w : H, ι w = normingWavePower ι h 0 (ι θ) ∧
      ∀ v : H, ‖inner ℂ w v‖ ≤ waveFilter_div_bound.choose / h^2 * ‖θ‖ * ‖ι v‖ := by
  let x := normingWavePower ι h 1 (ι θ)
  refine ⟨ContinuousLinearMap.adjoint ι x,?_,?_⟩
  · exact DFunLike.congr_fun (normingWavePower_factor ι hh (k := 0) (by decide)) (ι θ)
  · have nn := div_nonneg waveFilter_div_bound.choose_spec.1 (sq_nonneg h)
    have cap : ‖normingWavePower ι h 1‖ ≤ waveFilter_div_bound.choose / h^2 := by
      unfold normingWavePower
      apply norm_cfc_le nn
      intro ρ _
      simpa only [pow_one,Real.norm_eq_abs] using (waveFilter_div_bound.choose_spec.2 h hh ρ).1
    have ev := (ι.le_opNorm θ).trans (mul_le_of_le_one_left (norm_nonneg _) contract)
    have bound : ‖x‖ ≤ waveFilter_div_bound.choose / h^2 * ‖θ‖ :=
      ((normingWavePower ι h 1).le_opNorm _).trans (mul_le_mul cap ev (norm_nonneg _) nn)
    intro v
    rw [formResolvent_weak]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

private theorem shrink_symbol {X Y : Cell} {n : ℕ} {p : ColumnIndex' n} {b a : ℝ}
    (le : b ≤ a) (one : twoHoleSymbol X Y a n p = 1) :
    twoHoleSymbol X Y b n p = 1 := by
  have large : p ∈ twoHoleSupport X Y a n := by
    by_contra h
    simp [twoHoleSymbol,h] at one
  have small : p ∈ twoHoleSupport X Y b n := fun i =>
    ⟨(mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans (large i).1,
     (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans (large i).2⟩
  simp [twoHoleSymbol,small]

private theorem joint_bound {x y K : ℝ} (hK : 0 < K) (h : x^2 + y^2 < 8*K^2) :
    x ≤ 3*K ∧ y ≤ 3*K := by
  constructor
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg y]) (by positivity)
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg x]) (by positivity)

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- A uniform propagation interval works for every form realization and every
test supported on the original plateau. -/
theorem aux_wave {η : NeutralSmear} {r t s K : ℝ} (hη : GreenSmear t η.profile)
    (hs : 0 < s) (hK : 1 ≤ K) :
    ∃ h₀ > (0:ℝ), ∀ h > (0:ℝ), h ≤ h₀ → ∃ D ≥ (0:ℝ), ∀ᶠ j in atTop,
    ∀ {g : GreenLocalRepresentative S(j) (T.seq.ensemble j).cell.green} {C : ℝ}
      (Q : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm g
        (cellPoint S(j) c) (cellPoint S(j) R) ((s/4/2)/(T.seq.size j:ℝ)) C)
      (θ : Q.Carrier),
    (∀ᵐ p ∂columnMeasure' S(j) N(j), Q.evaluation θ p ≠ 0 → T.auxPlateau η r s K j p) →
    ∃ u : Q.Carrier, ‖Q.evaluation u‖ ≤ h * ‖θ‖ ∧
      (∀ᵐ p ∂columnMeasure' S(j) N(j),
        Q.evaluation u p ≠ 0 → T.auxPlateau η r (s/4) (3*K) j p) ∧
      ∀ v : Q.Carrier, ‖inner ℂ (θ-u) v‖ ≤ D * ‖θ‖ * ‖Q.evaluation v‖ := by
  obtain ⟨d,hd,J,propagate⟩ :=
    normingWavePower_physical_support Λ η hη r r (16*(s/4)) (by positivity)
  refine ⟨Real.sqrt 2*d,by positivity,?_⟩
  intro h hh reach
  refine ⟨waveFilter_div_bound.choose / h^2,
    div_nonneg waveFilter_div_bound.choose_spec.1 (sq_nonneg h),?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop J] with j hj
  intro g C Q θ source
  obtain ⟨w,ew,dual⟩ := wave_part Q.evaluation Q.contractive hh θ
  refine ⟨θ-w,?_,?_,?_⟩
  · rw [map_sub,ew]
    exact normingWave_approx Q.evaluation hh θ
  · let l := T.seq.size j
    let hl := T.seq.size_pos j
    let E := T.seq.ensemble j
    let X := cellPoint S(j) c
    let Y := cellPoint S(j) R
    let a := 16*(s/4)/(l:ℝ)
    let count := E.twoHoleCountSymbol c R
    let field := E.twoHoleFieldSymbol η c R Z (M.charge T.p.1) r
    let energy := fun p => (count p)^2 + (field p)^2
    have hI : ContDiffOn ℝ 1 (twoHoleRestoredIonic M l hl E.cell.green η c Z) (closedBall c r) :=
      (twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c Z).contDiffOn.of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hJ : ContDiffOn ℝ 1 (twoHoleRestoredIonic M l hl E.cell.green η R (M.charge T.p.1))
        (closedBall R r) :=
      (twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη R (M.charge T.p.1)).contDiffOn.of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)
    have width : 2*a ≤ 16*s/(l:ℝ) := by
      unfold a
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have src : ∀ᵐ p ∂columnMeasure' S(j) N(j), Q.evaluation θ p ≠ 0 →
        twoHoleSymbol X Y (2*a) N(j) p = 1 ∧ energy p ≤ 2*(3*K)^2 := by
      filter_upwards [source] with p hp nz
      obtain ⟨one,hc,hf⟩ := hp nz
      have nc : 0 ≤ count p := zero_le_one.trans
        (one_le_twoHoleCountMajorant l X Y (n := N(j)) (fun i => (p.2.2.2 i).1))
      have nf : 0 ≤ field p := by
        unfold field GroundCell.twoHoleFieldSymbol patchAmplitude
        exact Real.sqrt_nonneg _
      refine ⟨shrink_symbol width one,?_⟩
      rw [two_mul]
      exact add_le_add (pow_le_pow_left₀ nc hc 2) (pow_le_pow_left₀ nf hf 2)
    have vanish : ∀ᵐ p ∂columnMeasure' S(j) N(j),
        (twoHoleSymbol X Y a N(j) p = 0 ∨ 8*(3*K)^2 ≤ energy p) →
        Q.evaluation w p = 0 := by
      rw [ew]
      have both := propagate hj E (Nat.sub_add_cancel (T.two j)).symm g c R
        (isCompact_closedBall c r) (isCompact_closedBall R r) (Set.Subset.refl _)
        (Set.Subset.refl _) hI hJ (3*K) h ((s/4/2)/(l:ℝ)) C (by linarith) hh reach
        Q.evaluation Q.contractive Q.mem_domain_iff Q.represents (Q.evaluation θ) src
      exact both.mono fun p hp bad => (hp bad).1
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (Q.evaluation θ) (Q.evaluation w),src,vanish] with p he hi hv nz
    have good : ¬ (twoHoleSymbol X Y a N(j) p = 0 ∨ 8*(3*K)^2 ≤ energy p) := by
      intro bad
      have live : Q.evaluation θ p ≠ 0 := by
        intro zero
        exact nz (he.trans (by rw [Pi.sub_apply,zero,hv bad,sub_zero]))
      obtain ⟨one,low⟩ := hi live
      rcases bad with absent | high
      · have ha : 0 ≤ a := by unfold a; positivity
        exact zero_ne_one (absent.symm.trans (shrink_symbol (by linarith : a ≤ 2*a) one))
      · have pos : 0 < (3*K)^2 := pow_pos (by linarith) _
        linarith only [low,high,pos]
    have hgood := not_or.mp good
    exact ⟨(twoHoleSymbol_mem X Y a N(j) p).resolve_left hgood.1,
      joint_bound (x := count p) (y := field p) (K := 3*K) (by linarith) (lt_of_not_ge hgood.2)⟩
  · rw [sub_sub_cancel]
    exact dual

end ThermalCrystals.Ground.CFinalGDRetained
