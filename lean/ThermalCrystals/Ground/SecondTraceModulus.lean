module

public import ThermalCrystals.Ground.SecondTraceNearNucleus
public import ThermalCrystals.Ground.SupercellPointValueHolder

/-! # The trace of the second tag is uniformly continuous near a nucleus -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set Topology
namespace ThermalCrystals.Ground
open Interacting Transport

private theorem selected_norm_modulus (Λ : Lattice) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > (0 : ℝ), ∀ {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1)
      {r : ℝ} (hr : 0 < r) (R : Phys) (v : ColumnSpace (Λ.supercell l hl) n),
      let S := Λ.supercell l hl
      let coeff := columnSpectatorCoeff S hn (nucleusCutoff S hr R) v
      let f := UnitAddTorus.mFourierCoeff
        (fun θ => (nuclearChartCutoff S hr R θ : ℂ) • holdOneMoreL2 S hn v θ)
      Summable (fun k => supercellFourierWeight S k ^ (7/4 : ℝ) * ‖coeff k‖^2) →
      (n : ℝ) * supercellSobolevNormSq S (7/4) coeff ≤ K →
      ∀ y z : Phys, dist z y < τ →
        ‖spectatorPointValue f (reducePosition S (R+y)) -
          spectatorPointValue f (reducePosition S (R+z))‖ ≤ ε := by
  obtain ⟨C, hC, bound⟩ := spectatorPointValue_supercell_holder Λ
    (t := 7/4) (γ := 1/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let g := fun t : ℝ => C * t ^ (1/8 : ℝ) * Real.sqrt K
  have hg : Continuous g :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/8))).mul
      continuous_const
  have g0 : g 0 = 0 := by
    simp only [g,Real.zero_rpow (by norm_num : (1/8:ℝ) ≠ 0),mul_zero,zero_mul]
  obtain ⟨τ, hτ, close⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) ε hε
  refine ⟨τ, hτ, ?_⟩
  intro l hl n m hn r hr R v S coeff f hs hk y z hyz
  have weighted := (summable_columnSpectatorCoeff_iff_nuclearChartCutoff S hn hr (7/4) R v).mp hs
  have normK := (mul_supercellSobolevNormSq_columnSpectatorCoeff S hn hr
    (7/4) R v).ge.trans hk
  refine (bound hl f weighted (R+y) (R+z)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt normK)
    (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))).trans ?_
  rw [add_sub_add_left_eq_sub, ← dist_eq_norm, dist_comm y z]
  have ht := close (x := dist z y) (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    exact hyz)
  rw [g0, dist_zero_right, Real.norm_eq_abs] at ht
  exact (le_abs_self _).trans ht.le

private theorem mask_difference {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A B : H →L[ℂ] H) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) {u v : H} {ε : ℝ}
    (h : ‖u - v‖ ≤ ε) :
    ‖B (A u)‖ ≤ ‖B (A v)‖ + ε := by
  rw [← sub_le_iff_le_add']
  refine ((le_abs_self _).trans (abs_norm_sub_norm_le _ _)).trans ?_
  rw [← map_sub, ← map_sub]
  refine (B.le_of_opNorm_le hb _).trans ?_
  rw [one_mul]
  exact (A.le_of_opNorm_le ha _).trans (by rwa [one_mul])

set_option maxHeartbeats 800000 in
/-- The norm of the masked trace of the second tag has one modulus of continuity along the ground
sequence, for every width `w` of the outer mask. -/
theorem nuclearTrace_modulus
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p : (_ : M.Site) × (Fin 3 → ℤ))
    {ρ Z σ ζ δ r : ℝ} (hc : OneHoleCentre M c ρ Z)
    (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hδ : 0 < δ) (hσδ : 64 * σ ^ 2 ≤ 40 * δ ^ 2)
    (hr : 0 < r) (hρ : 2 * r ≤ ρ) (hcut : 2 * r ≤ oneHolePhysRadius Λ σ) (d : ℕ)
    (G : GroundSequence M) (two : ∀ j, 2 ≤ M.q * G.size j ^ 3)
    {b : ℝ} (hb : b ≤ 3 * r / 2)
    (hchart : ∀ᶠ j in atTop,
      let S := Λ.supercell (G.size j) (G.size_pos j)
      let R := crystalNucleus M p
      ‖toCoordCLM S‖ * b < 1 / 2 ∧ ‖toCoordCLM S‖ * b < δ / (G.size j : ℝ) ∧
      ∀ y : Phys, ‖y‖ < b →
        holeFactor (reducePosition S c) (σ / (G.size j : ℝ)) (reducePosition S (R+y)) = 1)
    (i : Fin (2*d+1)) (w : ℝ) :
    let R := crystalNucleus M p
    let P := fun j y => ‖(G.ensemble j).twoHoleSmoothMask c R w
      ((G.ensemble j).twoHoleSecondTrace (two j) c R Z ζ δ d i y)‖
    ∀ ε > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ᶠ j in atTop,
      ∀ y ∈ ball (0 : Phys) b, ∀ z ∈ ball (0 : Phys) b, dist z y < τ → P j y ≤ P j z + ε := by
  intro R P ε hε
  obtain ⟨L, trace⟩ := secondTrace_eq_near_nucleus M c p hc hσ hζ hδ hσδ hr hρ hcut d
  obtain ⟨K, L', _, data⟩ := maskedTrace_regular_near_nucleus M c ρ Z σ r hc hσ hr hρ hcut d
  obtain ⟨τ, hτ, close⟩ := selected_norm_modulus Λ K hε
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hchart, G.size_tendsto.eventually_ge_atTop L,
    G.size_tendsto.eventually_ge_atTop L'] with j hj late late'
  intro y hy z hz hyz
  let E := G.ensemble j
  let hn := GroundCell.spectators_eq_succ (M := M) (l := G.size j) (two j)
  have h := data _ (G.size_pos j) late' E hn i p
  have heq := (trace _ (G.size_pos j) late E (two j) i hb hj.1 hj.2.1 hj.2.2).1
  have diff := close (G.size_pos j) hn hr R (oneHoleMaskedTrace E c Z σ d i)
    h.1 h.2.1 y z hyz
  unfold P
  rw [heq y hy, heq z hz]
  exact mask_difference (E.twoHoleSmoothMask c R δ) (E.twoHoleSmoothMask c R w)
    (norm_twoHoleSmoothMask_le _ _ _ _ _) (norm_twoHoleSmoothMask_le _ _ _ _ _) diff

end ThermalCrystals.Ground
