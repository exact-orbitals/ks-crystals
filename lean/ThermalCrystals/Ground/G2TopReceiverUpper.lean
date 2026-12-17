import ThermalCrystals.Ground.G2TopPhysicalReceiverLastX
import ThermalCrystals.Ground.G2TopReceiverJoin

/-! # Select the physical upper chart for all receiver words from 2B -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- The strict receiver collar is reserved before fixing the smear.
Return the same 2B cell for the lower action. Every upper estimate is
uniform over the cell, the Green representative and the harmonic. -/
theorem g2_top_receiver_upper_of_2B (h2B : twoHole_conormal_tail_2B_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ) (hc : TwoHoleCentreData M c p_R r₀ s₀) (m₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    let R := crystalNucleus M p_R
    let Z := centreCharge M c
    let ζ : ℝ := M.charge p_R.1
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ rB sB r_obs : ℝ, 0 < r_obs ∧
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ r₁ ≤ rB ∧ r₁ ≤ 1 ∧
    ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ s₀ ∧ s₁ ≤ sB ∧
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (r s : ℝ), 0 < r → r ≤ r₁ → 0 < s → s ≤ s₁ →
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
    ∃ C_shift C : ℝ, 0 ≤ C_shift ∧ 0 ≤ C ∧
    ∃ L₀ : ℕ, ∃ A : Fin (m₀+1) → ℝ, (∀ d, 0 ≤ A d) ∧
    ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3),
    TwoHoleTailCell M c R Z ζ m₀ (2*m₀+2) 1 ε δ rB sB r_obs η ρ C_shift C l hl E hN ∧
    ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (d : Fin (m₀+1)) (a : Fin (2*d.val+1)),
      let rem := E.g2TopRemainder hN g η c R Z ζ (r_obs+ρ) δ d.val
      G2Top.ReceiverRows d.val r s (A d) (fun x y =>
        -(Real.exp (twoHoleKappa Z d.val * ‖x‖) * (‖x‖⁻¹ ^ d.val)) •
          angCoeff ⟨d.val,a⟩ (fun z => rem (z,y)) ‖x‖) := by
  classical
  intro R Z ζ
  have hRc : R ≠ c := hc.ne_centre
  obtain ⟨d,hd,LG,hG⟩ := eventually_dist_twoHoleProjection_ge Λ hRc.symm
  obtain ⟨δB,hδB,HB⟩ := twoHole_conormal_tail_2B_statement_iff.mp h2B M c p_R r₀ s₀ hc
    m₀ (2*m₀+2) 1 ε zero_le_one hε hε'
  refine ⟨min δB (d/2),lt_min hδB (half_pos hd),?_⟩
  intro δ hδ hδ₀
  obtain ⟨rB,hrB,hr₀,sB,hsB,hs₀,ρB,hρB,r_obs,ho,hcell⟩ :=
    HB δ hδ (hδ₀.trans (min_le_left _ _))
  let K := ‖toCoordCLM Λ‖
  have hK : 0 ≤ K := norm_nonneg _
  have hRc' : 0 < ‖R-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hRc)
  let T := min r₀ (min (‖R-c‖/4) (δ / (2*(K+1))))
  have hT : 0 < T := lt_min hc.r₀_pos (lt_min (by positivity) (by positivity))
  have ht := div_pos hT (by norm_num : (0:ℝ) < 4)
  have hD : T + T ≤ 4*r₀ := by linarith only [show T ≤ r₀ from min_le_left _ _, hT]
  have hTR : T ≤ ‖R-c‖/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hTK : T * (2*(K+1)) ≤ δ := (le_div_iff₀ (by positivity : 0 < 2*(K+1))).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have hfit : ‖toCoordCLM Λ‖ * (T+T) < 2*(δ/2) := by
    change K * (T+T) < 2*(δ/2)
    linarith only [hTK,hT]
  obtain ⟨LI,hI⟩ := exists_supercell_injectivity_gt Λ T
  let r₁ := min rB (min 1 (min r_obs (T/4)))
  let s₁ := min sB (T/8)
  have hr₁ : 0 < r₁ := lt_min hrB (lt_min zero_lt_one (lt_min ho ht))
  have hr₁B : r₁ ≤ rB := min_le_left _ _
  have hr₁1 : r₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₁B : s₁ ≤ sB := min_le_left _ _
  refine ⟨rB,sB,r_obs,ho,r₁,hr₁,hr₁B.trans hr₀,hr₁B,hr₁1,s₁,lt_min hsB (by positivity),
    hs₁B.trans hs₀,hs₁B,min ρB (T/4),lt_min hρB ht,?_⟩
  intro r s hr hrr hs hss η ρ hη hρ
  have hr' : r ≤ min r_obs (T/4) :=
    hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrT := hr'.trans (min_le_right _ _)
  have hsT : s < T/4 := lt_of_le_of_lt (hss.trans (min_le_right _ _)) (by linarith only [hT])
  have hρT := hρ.trans (min_le_right _ _)
  have hsep : s + T ≤ ‖R-c‖ / 2 := by linarith only [hsT,hTR,hT]
  have hrρ : r+ρ < T := by linarith only [hrT,hρT,hT]
  obtain ⟨C_shift,hshift,LB,C,hC,HC⟩ := hcell η hη (hρ.trans (min_le_left _ _))
  choose L A hA upper using fun i : Fin (m₀+1) =>
    g2_top_physical_receiver_last_x M c R hRc η hη i.val hr (hrr.trans hr₁1) hC hε'
  refine ⟨C_shift,C,hshift,hC,max (max LG LI) (max LB (Finset.univ.sup L)),A,hA,?_⟩
  intro l hl₀ hl E hN
  obtain ⟨hlG,hlI⟩ := max_le_iff.mp (max_le_iff.mp hl₀).1
  obtain ⟨hlB,hlU⟩ := max_le_iff.mp (max_le_iff.mp hl₀).2
  have hdist : 4 * ((δ/2)/(l:ℝ)) ≤
      dist (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) := by
    refine le_trans ?_ (hG l hl hlG)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hδ₀.trans (min_le_right _ _)]) (by positivity)
  have tail := HC l hlB hl E hN
  refine ⟨tail,?_⟩
  intro g i a rem
  have hi : i.val ≤ m₀ := Nat.le_of_lt_succ i.isLt
  have hl' := (Finset.le_sup (f := L) (Finset.mem_univ i)).trans hlU
  exact upper i ζ δ s T (4*r₀) hδ hrT hs hsT hsep hrρ hfit hc.sep_c hD l hl hl' hN E
    (hI l hl hlI) hdist g tail le_rfl hi (by omega) (hrr.trans hr₁B) (hss.trans hs₁B)
    (hr'.trans (min_le_left _ _)) a

end ThermalCrystals.Ground
