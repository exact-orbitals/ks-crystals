import ThermalCrystals.Ground.TheoremJTagMultGate
import ThermalCrystals.Ground.TheoremJTagMultBounds
import ThermalCrystals.Ground.TheoremJTagMultCoeff
import ThermalCrystals.Ground.NormingPhysicalPair
import ThermalCrystals.Ground.TwoHoleLiftBase

/-! # (C6-mult) The one-tag multipliers, from (C6-pair)

`theoremJ_tagMultiplier_of_pairDeriv` proves (C6-mult) `theoremJ_tagMultiplier_statement` from
(C6-pair) `theoremJ_pairDeriv_bounded_statement`. The hypothesis is discharged by
`supercell_green_partial_physCartesianDeriv_bound` (the producer named in the docstring of
(C6-pair)).

The statement fixes the multiplier radius `r_m` before the observation radius `r_obs`, so the
field symbol alone cannot bound the derivatives on `ball 0 r_m`. The proof uses:

* the derivatives of order `< K` at the centre, bounded by the field symbol through the kernel
  formula (`oneTag_centreCoeffs_le`);
* the derivative of order `K = max (j + 1) 5` on the ball, bounded by (C6-pair) and the count
  symbol for the spectators and uniformly for the nuclei (`oneTag_iteratedFDeriv_bounds`, M3);
* the mean value induction between them (`norm_iteratedFDeriv_le_of_top`, M4);
* the gates `χ · T_j`, with `χ` the norming test cutoff and `T_j` the smooth Taylor symbol
  (`oneTag_taylorGate`, M6), whose spectator gradient is bounded by (C6-pair)
  (`normingTaylorSymbol_first_sq_le`, M5). -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol

/-- The sharp two-hole symbol at a larger scale implies it at a smaller one. -/
theorem twoHoleSymbol_mono {c R : Cell} {δ₁ δ₂ : ℝ} (h : δ₂ ≤ δ₁) {n : ℕ} {p : ColumnIndex' n}
    (hp : twoHoleSymbol c R δ₁ n p = 1) : twoHoleSymbol c R δ₂ n p = 1 := by
  have mem : p ∈ twoHoleSupport c R δ₁ n := by
    by_contra h'
    simp [twoHoleSymbol, h'] at hp
  have mem' : p ∈ twoHoleSupport c R δ₂ n := fun i =>
    ⟨by linarith [(mem i).1], by linarith [(mem i).2]⟩
  simp [twoHoleSymbol, mem']

/-- The sum of the count kernels at one centre is below the count majorant minus one. -/
theorem countKernel_sum_le_left (l : ℕ) (c R : Cell) {n : ℕ} (q : Fin n → Cell) :
    ∑ i, twoHoleCountKernel l c (q i) ≤ twoHoleCountMajorant l c R q - 1 := by
  unfold twoHoleCountMajorant
  have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    le_add_of_nonneg_right (twoHoleCountKernel_pos l R (q i)).le (a := twoHoleCountKernel l c (q i))
  linarith

theorem countKernel_sum_le_right (l : ℕ) (c R : Cell) {n : ℕ} (q : Fin n → Cell) :
    ∑ i, twoHoleCountKernel l R (q i) ≤ twoHoleCountMajorant l c R q - 1 := by
  unfold twoHoleCountMajorant
  have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    le_add_of_nonneg_left (twoHoleCountKernel_pos l c (q i)).le (a := twoHoleCountKernel l R (q i))
  linarith

private theorem norm_single_one (i : Fin 3) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp

private theorem prod_norm_single {j : ℕ} (ι : Fin j → Fin 3) :
    ∏ t, ‖EuclideanSpace.single (ι t) (1 : ℝ)‖ = 1 := by
  simp only [norm_single_one, Finset.prod_const_one]

/-- **(C6-mult) from (C6-pair).** -/
theorem theoremJ_tagMultiplier_of_pairDeriv (hP : theoremJ_pairDeriv_bounded_statement) :
    theoremJ_tagMultiplier_statement := by
  intro Λ M c p_R r₀ s₀ hdata j_c j_R R Z ζ
  set T := ‖toCoordCLM Λ‖ with hTdef
  have hT : 0 ≤ T := norm_nonneg _
  obtain ⟨Dc, hDc, sepc⟩ := exists_crystalNucleus_clearance M c
  obtain ⟨DR, hDR, sepR⟩ := exists_crystalNucleus_clearance M R
  obtain ⟨ac, hac, boundsc⟩ := oneTag_iteratedFDeriv_bounds hP M c
  obtain ⟨aR, haR, boundsR⟩ := oneTag_iteratedFDeriv_bounds hP M R
  set inj₀ := greenInjectivityRadius Λ
  have hinj₀ : 0 < inj₀ := (greenInjectivityRadius_spec Λ).1
  refine ⟨1, one_pos, ?_⟩
  intro δ hδ _
  set ε := 4 * δ / (T + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hTε : T * ε < 4 * δ := by
    rw [hεdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  set r_m := min (min (ac / 2) (aR / 2)) (min ε (min 1 (1 / (4 * (T + 1))))) with hrm
  have hrm0 : 0 < r_m := by positivity
  have hrm_ac : r_m < ac := by
    have : r_m ≤ ac / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hrm_aR : r_m < aR := by
    have : r_m ≤ aR / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hrm_ε : r_m ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hrm_1 : r_m ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrm_T : T * r_m ≤ 1 / 4 := by
    have h : r_m ≤ 1 / (4 * (T + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc T * r_m ≤ T * (1 / (4 * (T + 1))) := mul_le_mul_of_nonneg_left h hT
      _ ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  set ρ₀ := min (min Dc DR / 3) (min (ε / 2) (inj₀ / 4)) with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  refine ⟨r_m, hrm0, ρ₀, hρ₀0, 1, one_pos, ?_⟩
  intro η ρ hη hρρ₀ r_obs hr_obs _ K₁
  have hρ : 0 < ρ := hη.radius_pos
  have hρDc : 3 * ρ ≤ Dc := by
    have : ρ ≤ min Dc DR / 3 := hρρ₀.trans (min_le_left _ _)
    linarith [min_le_left Dc DR]
  have hρDR : 3 * ρ ≤ DR := by
    have : ρ ≤ min Dc DR / 3 := hρρ₀.trans (min_le_left _ _)
    linarith [min_le_right Dc DR]
  have hρε : ρ ≤ ε / 2 := hρρ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρinj : ρ ≤ inj₀ / 4 := hρρ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have fit8 : T * (2 * ρ + ρ) < 2 * (8 * δ) := by nlinarith
  have fit16 : T * (2 * ρ + ρ) < 2 * (16 * δ) := by nlinarith
  have clc : 2 * ρ + ρ ≤ Dc := by linarith
  have clR : 2 * ρ + ρ ≤ DR := by linarith
  have fitε2 : T * (2 * ε) < 2 * (16 * δ) := by nlinarith
  have fitε : T * ε < 2 * (8 * δ) := by nlinarith
  have hρinj2 : 2 * ρ < inj₀ := by linarith
  -- the averaging smear and its derivative bounds
  set rκ := min ρ r_obs with hrκ
  have hrκ0 : 0 < rκ := lt_min hρ hr_obs
  obtain ⟨κ, hκ⟩ := exists_greenSmear hrκ0
  choose Bκ hBκ0 hBκ using fun d => GreenSmear.exists_iteratedFDeriv_bound hκ d
  have rκρ : rκ ≤ ρ := min_le_left _ _
  have rκt : rκ < 2 * ρ := by linarith
  have rκobs : rκ ≤ r_obs := min_le_right _ _
  set vol := (volume (closedBall (0 : Phys) rκ)).toReal
  have hvol : 0 ≤ vol := ENNReal.toReal_nonneg
  set K := max K₁ 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  have hK₁K : K₁ ≤ K := le_max_left _ _
  -- orders
  set Kc := max (j_c + 1) 5 with hKc
  set KR := max (j_R + 1) 5 with hKR
  have hKc5 : 5 ≤ Kc := le_max_right _ _
  have hKR5 : 5 ≤ KR := le_max_right _ _
  -- derivative bounds on the ball
  obtain ⟨Cc, hCc, Bc, hBc, derc⟩ := boundsc hKc5 hε hrm_ac hrm_ε hrm_1 hrm_T
  obtain ⟨CR, hCR, BR, hBR, derR⟩ := boundsR hKR5 hε hrm_aR hrm_ε hrm_1 hrm_T
  set bc := ∑ d ∈ Finset.range Kc, Bκ d * (vol + K ^ 2) / 2 with hbc
  set bR := ∑ d ∈ Finset.range KR, Bκ d * (vol + K ^ 2) / 2 with hbR
  have hbc0 : 0 ≤ bc := Finset.sum_nonneg fun d _ => by have := hBκ0 d; positivity
  have hbR0 : 0 ≤ bR := Finset.sum_nonneg fun d _ => by have := hBκ0 d; positivity
  -- gate constants
  obtain ⟨P, hP0, l₀, pairs⟩ := norming_physical_pair_cost Λ η hη r_obs r_obs
  obtain ⟨Bcut, hBcut, cutoffCost⟩ :=
    normingTestCutoff_cost Λ (a := 32 * δ) (by positivity) hP0
  have hρε' : ρ < ε := by linarith
  choose Lg hLg0 hLg using fun d : ℕ =>
    normingTaylorSymbol_first_sq_le hP M η hη (j := d + 1) (by omega) hρε'
  set J := j_c + 1 with hJ
  set V := ∑ d ∈ Finset.range J, Bκ d * (vol + (5 * K) ^ 2) / 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun d _ => by have := hBκ0 d; positivity
  set W := ∑ d ∈ Finset.range J,
    2 * (Bcut + ((d + 1).factorial : ℝ) ^ 2 * (Lg d * (5 * K))) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun d _ => by have := hLg0 d; positivity
  set C := 1 + ((Kc * bc + (Cc * K + Bc)) + (KR * bR + (CR * K + BR))) + V + W with hCdef
  have hC1 : 1 ≤ C := by
    have : 0 ≤ (Kc : ℝ) * bc + (Cc * K + Bc) := by positivity
    have : 0 ≤ (KR : ℝ) * bR + (CR * K + BR) := by positivity
    linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hderc_C : (Kc : ℝ) * bc + (Cc * K + Bc) ≤ C := by
    have : 0 ≤ (KR : ℝ) * bR + (CR * K + BR) := by positivity
    linarith
  have hderR_C : (KR : ℝ) * bR + (CR * K + BR) ≤ C := by
    have : 0 ≤ (Kc : ℝ) * bc + (Cc * K + Bc) := by positivity
    linarith
  have hV_C : V ≤ C := by
    have : 0 ≤ (Kc : ℝ) * bc + (Cc * K + Bc) := by positivity
    have : 0 ≤ (KR : ℝ) * bR + (CR * K + BR) := by positivity
    linarith
  have hW_C : W ≤ C := by
    have : 0 ≤ (Kc : ℝ) * bc + (Cc * K + Bc) := by positivity
    have : 0 ≤ (KR : ℝ) * bR + (CR * K + BR) := by positivity
    linarith
  refine ⟨max l₀ 2, C, hC0, ?_⟩
  intro l hlL hl E g S n X Y good u_c u_R
  have hl₀ : l₀ ≤ l := (le_max_left _ _).trans hlL
  have hl2 : 2 ≤ l := (le_max_right _ _).trans hlL
  have hq2 : 2 ≤ M.q * l ^ 3 := by
    have hq : 1 ≤ M.q := M.q_pos
    calc 2 ≤ 2 ^ 3 := by norm_num
      _ ≤ l ^ 3 := Nat.pow_le_pow_left hl2 3
      _ ≤ M.q * l ^ 3 := Nat.le_mul_of_pos_left _ hq
  have hN : M.q * l ^ 3 = n + 2 := (Nat.sub_add_cancel hq2).symm
  have hG := E.cell.green_eq
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have injS : inj₀ ≤ greenInjectivityRadius S := greenInjectivityRadius_le_supercell Λ l hl
  have inj2 : max (2 * ρ) ρ < greenInjectivityRadius S := by
    rw [max_eq_left (by linarith only [hρ])]; exact hρinj2.trans_le injS
  have inj1 : ρ < greenInjectivityRadius S :=
    (by linarith only [hρ] : ρ < 2 * ρ).trans (hρinj2.trans_le injS)
  have hZc : twoHoleSiteCharge M l hl (greenProjection S c) = Z :=
    twoHoleSiteCharge_cellPoint M l hl c
  have hZR : twoHoleSiteCharge M l hl (greenProjection S R) = ζ :=
    twoHoleSiteCharge_cellPoint_nucleus M l hl p_R
  -- the cutoff
  let O := closedBall c r_obs
  let V' := closedBall R r_obs
  let I := twoHoleRestoredIonic M l hl E.cell.green η c Z
  let J' := twoHoleRestoredIonic M l hl E.cell.green η R ζ
  have hO : IsCompact O := isCompact_closedBall _ _
  have hV' : IsCompact V' := isCompact_closedBall _ _
  have hI : ContDiffOn ℝ 1 I O :=
    ((twoHoleRestoredIonic_smooth M hl hG η hη c Z).of_le (by simp)).contDiffOn
  have hJ : ContDiffOn ℝ 1 J' V' :=
    ((twoHoleRestoredIonic_smooth M hl hG η hη R ζ).of_le (by simp)).contDiffOn
  let s := rep S _ (countSmooth S l X Y n)
  let m := rep S _ (patchAmplitude_smooth hG η hI hJ hO hV' (n := n))
  let f := normingPhysicalPair s m
  let F := normingPairDerivatives (first (countSmooth S l X Y n))
    (first (patchAmplitude_smooth hG η hI hJ hO hV' (n := n)))
  let b := 32 * δ / (l : ℝ)
  have hb : 0 < b := by positivity
  have hb4 : b / 4 = 8 * δ / (l : ℝ) := by ring
  let χ := normingTestCutoff X Y b K f
  let Gχ := normingTestCutoffFirst (S := S) X Y b K F
  have χrange (q : SectorConfig n) := normingTestCutoff_range X Y b K f q
  have χsym : ∀ (π : Equiv.Perm (Fin n)) q, χ (q ∘ π) = χ q := by
    intro π q
    apply normingTestCutoff_symm
    intro k π' q'
    fin_cases k
    · exact twoHoleCountMajorant_perm l X Y (fun i => (q' i).1) π'
    · exact patchAmplitude_perm hG η hI hJ hO hV' π' q'
  have χcost : ∀ q, ∑ i, ∑ j, (Gχ.d i j q) ^ 2 ≤ Bcut :=
    cutoffCost l hl n X Y f F hK1 (fun q =>
      pairs l hl₀ hl hG c R hO hV' (Subset.rfl (s := O)) (Subset.rfl (s := V')) hI hJ q)
  have weights (q : SectorConfig n) : normingJointSquare f q = (s q) ^ 2 + (m q) ^ 2 := by
    change (∑ j, (f j q) ^ 2) = _
    rw [Fin.sum_univ_two]; rfl
  -- facts on the active part of the cutoff
  have activeFacts (q : SectorConfig n) (nz : χ q ≠ 0) :
      twoHoleSymbol X Y (8 * δ / (l : ℝ)) n (0, 0, 0, q) = 1 ∧ s q ≤ 5 * K ∧ m q ≤ 5 * K := by
    obtain ⟨one, joint⟩ := normingTestCutoff_active hb hK0 f (0, 0, 0, q) nz
    rw [hb4] at one
    rw [weights] at joint
    refine ⟨one, ?_, ?_⟩
    · nlinarith only [joint, sq_nonneg (m q), hK0]
    · nlinarith only [joint, sq_nonneg (s q), hK0]
  -- facts on good indices
  have goodFacts (p : ColumnIndex' n) (hp : good p) :
      χ p.2.2.2 = 1 ∧ twoHoleSymbol X Y (8 * δ / (l : ℝ)) n p = 1 := by
    obtain ⟨one, cnt, fld⟩ := hp
    have one8 : twoHoleSymbol X Y (8 * δ / (l : ℝ)) n p = 1 :=
      twoHoleSymbol_mono (by gcongr; norm_num) one
    refine ⟨?_, one8⟩
    have hs1 : 1 ≤ s p.2.2.2 := one_le_twoHoleCountMajorant ..
    have hsK : s p.2.2.2 ≤ K := (show s p.2.2.2 = E.twoHoleCountSymbol c R p from rfl) ▸
      cnt.trans hK₁K
    have hm0 : 0 ≤ m p.2.2.2 := Real.sqrt_nonneg _
    have hmK : m p.2.2.2 ≤ K := (show m p.2.2.2 = E.twoHoleFieldSymbol η c R Z ζ r_obs p from rfl) ▸
      fld.trans hK₁K
    change twoHoleSmooth X Y (b / 4) n p * upperCountGate _ (normingJointSquare f p.2.2.2) = 1
    have h2 : twoHoleSymbol X Y (2 * (b / 4)) n p = 1 := by
      rw [hb4, show 2 * (8 * δ / (l : ℝ)) = 16 * δ / (l : ℝ) by ring]; exact one
    rw [twoHoleSmooth_eq_one (by positivity) h2, upperCountGate_one (by positivity), one_mul]
    rw [weights]
    nlinarith only [hs1, hsK, hm0, hmK, hK0]
  -- the field symbol at an index bounds both patch masses
  have patch (p : ColumnIndex' n) {A : ℝ} (hA : m p.2.2.2 ≤ A) :=
    E.fieldSymbol_patch_le η c R Z ζ r_obs p (K₁ := A) hA
  refine ⟨?_, ?_, ?_⟩
  · -- derivative bounds on the tag balls
    intro p hp
    obtain ⟨one, cnt, fld⟩ := hp
    have far (C' : Phys) (hC' : C' = c ∨ C' = R) (i : Fin n) :
        TorusDistGe S (2 * ε) ((p.2.2.2 i).1 - greenProjection S C') := by
      have h := twoHoleSymbol_torusDist hl (a := 16 * δ) (b := 2 * ε) fitε2 one i
      rcases hC' with rfl | rfl
      · exact h.1
      · exact h.2
    have hfK : E.twoHoleFieldSymbol η c R Z ζ r_obs p ≤ K := fld.trans hK₁K
    have masses := patch p hfK
    have cntK : twoHoleCountMajorant l X Y (fun i => (p.2.2.2 i).1) ≤ K := cnt.trans hK₁K
    -- centre coefficients
    have coeffc := oneTag_centreCoeffs_le M l hl hG g η hη hκ rκρ hN c R rκt fit16 sepc
      clc inj2 p one Kc hBκ0 hBκ rκobs (A := K ^ 2) (by rw [hZc]; exact masses.1)
    have oneR : twoHoleSymbol (greenProjection S R) (greenProjection S c) (16 * δ / (l : ℝ)) n p = 1 := by
      rw [twoHoleSymbol_comm]; exact one
    have coeffR := oneTag_centreCoeffs_le M l hl hG g η hη hκ rκρ hN R c rκt fit16 sepR
      clR inj2 p oneR KR hBκ0 hBκ rκobs (A := K ^ 2) (by rw [hZR]; exact masses.2)
    obtain ⟨smc, dc⟩ := derc l hl hG g p.2.2.2 (far c (.inl rfl)) hbc0 coeffc
    obtain ⟨smR, dR⟩ := derR l hl hG g p.2.2.2 (far R (.inr rfl)) hbR0 coeffR
    have sumc := (countKernel_sum_le_left l X Y (fun i => (p.2.2.2 i).1)).trans
      (by linarith only [cntK] : twoHoleCountMajorant l X Y (fun i => (p.2.2.2 i).1) - 1 ≤ K)
    have sumR := (countKernel_sum_le_right l X Y (fun i => (p.2.2.2 i).1)).trans
      (by linarith only [cntK] : twoHoleCountMajorant l X Y (fun i => (p.2.2.2 i).1) - 1 ≤ K)
    refine ⟨smc.of_le (by exact_mod_cast le_top), smR.of_le (by exact_mod_cast le_top), ?_, ?_⟩
    · intro j hj x hx
      refine (dc j (hj.trans (le_max_left _ _)) x hx).trans (le_trans ?_ hderc_C)
      gcongr
      exact sumc
    · intro j hj x hx
      refine (dR j (hj.trans (le_max_left _ _)) x hx).trans (le_trans ?_ hderR_C)
      gcongr
      exact sumR
  · -- the gates of the Taylor coefficients at c
    intro j hj1 hjc ι
    obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
    set v : Fin (d + 1) → Phys := fun t => EuclideanSpace.single (ι t) 1
    have hdJ : d ∈ Finset.range J := Finset.mem_range.mpr (by omega)
    have hVd : Bκ d * (vol + (5 * K) ^ 2) / 2 ≤ C :=
      (Finset.single_le_sum (fun d _ => by have := hBκ0 d; positivity) hdJ).trans hV_C
    obtain ⟨γ, Gγ, hγ1, hγs, hγg, hγeq⟩ := oneTag_taylorGate M l hl hG g η hη hN c R
      (a := 8 * δ) (t := 2 * ρ) (by positivity) fit8 sepc clc inj1 Gχ χrange χsym
      hBcut χcost (j := d + 1) (by omega) v hC1 (mul_nonneg (hLg0 d) (by positivity : (0:ℝ) ≤ 5 * K))
      (fun q nz => by
        obtain ⟨one, hs, hm⟩ := activeFacts q nz
        refine ⟨one, ?_, ?_⟩
        · have masses := patch (0, 0, 0, q) hm
          have hco := oneTag_centreCoeff_le M l hl hG g η hη hκ rκρ hN c R rκt fit8 sepc
            clc inj2 (0, 0, 0, q) one d (hBκ0 d) (hBκ d) rκobs (A := (5 * K) ^ 2)
            (by rw [hZc]; exact masses.1)
          refine le_trans ?_ hVd
          rw [← Real.norm_eq_abs]
          refine (ContinuousMultilinearMap.le_opNorm _ v).trans ?_
          rw [show ∏ t, ‖v t‖ = 1 from prod_norm_single ι, mul_one]
          exact hco
        · have clear := fun i =>
            (twoHoleSymbol_torusDist hl (a := 8 * δ) (b := ε) fitε one i).1
          have hg := hLg d l hl hG c v q clear
          rw [show ∏ t, ‖v t‖ = 1 from prod_norm_single ι, one_pow, mul_one] at hg
          refine hg.trans (mul_le_mul_of_nonneg_left ?_ (hLg0 d))
          have := countKernel_sum_le_left l X Y (fun i => (q i).1)
          change ∑ i, twoHoleCountKernel l X (q i).1 ≤ 5 * K
          linarith only [this, hs, show twoHoleCountMajorant l X Y (fun i => (q i).1) = s q from rfl])
    refine ⟨γ, Gγ, hγ1, hγs, fun q => (hγg q).trans ?_, fun p hp => ?_⟩
    · exact (Finset.single_le_sum (f := fun d => 2 * (Bcut + ((d + 1).factorial : ℝ) ^ 2 *
        (Lg d * (5 * K)))) (fun d _ => by have := hLg0 d; positivity) hdJ).trans hW_C
    · obtain ⟨hχ1, one8⟩ := goodFacts p hp
      exact hγeq p hχ1 one8
  · -- the gates of the first derivatives at R
    intro b'
    set v : Fin 1 → Phys := fun _ => EuclideanSpace.single b' 1
    have h0J : 0 ∈ Finset.range J := Finset.mem_range.mpr (by omega)
    have hV0' : Bκ 0 * (vol + (5 * K) ^ 2) / 2 ≤ C :=
      (Finset.single_le_sum (fun d _ => by have := hBκ0 d; positivity) h0J).trans hV_C
    obtain ⟨γ, Gγ, hγ1, hγs, hγg, hγeq⟩ := oneTag_taylorGate M l hl hG g η hη hN R c
      (a := 8 * δ) (t := 2 * ρ) (by positivity) fit8 sepR clR inj1 Gχ χrange χsym
      hBcut χcost (j := 1) le_rfl v hC1 (mul_nonneg (hLg0 0) (by positivity : (0:ℝ) ≤ 5 * K))
      (fun q nz => by
        obtain ⟨one, hs, hm⟩ := activeFacts q nz
        have oneR : twoHoleSymbol (greenProjection S R) (greenProjection S c) (8 * δ / (l : ℝ)) n
            (0, 0, 0, q) = 1 := by rw [twoHoleSymbol_comm]; exact one
        refine ⟨oneR, ?_, ?_⟩
        · have masses := patch (0, 0, 0, q) hm
          have hco := oneTag_centreCoeff_le M l hl hG g η hη hκ rκρ hN R c rκt fit8 sepR
            clR inj2 (0, 0, 0, q) oneR 0 (hBκ0 0) (hBκ 0) rκobs (A := (5 * K) ^ 2)
            (by rw [hZR]; exact masses.2)
          refine le_trans ?_ hV0'
          rw [← Real.norm_eq_abs]
          refine (ContinuousMultilinearMap.le_opNorm _ v).trans ?_
          rw [show ∏ t, ‖v t‖ = 1 from prod_norm_single (fun _ : Fin 1 => b'), mul_one]
          exact hco
        · have clear := fun i =>
            (twoHoleSymbol_torusDist hl (a := 8 * δ) (b := ε) fitε one i).2
          have hg := hLg 0 l hl hG R v q clear
          rw [show ∏ t, ‖v t‖ = 1 from prod_norm_single (fun _ : Fin 1 => b'), one_pow,
            mul_one] at hg
          refine hg.trans (mul_le_mul_of_nonneg_left ?_ (hLg0 0))
          have := countKernel_sum_le_right l X Y (fun i => (q i).1)
          change ∑ i, twoHoleCountKernel l Y (q i).1 ≤ 5 * K
          linarith only [this, hs, show twoHoleCountMajorant l X Y (fun i => (q i).1) = s q from rfl])
    refine ⟨γ, Gγ, hγ1, hγs, fun q => (hγg q).trans ?_, fun p hp => ?_⟩
    · exact (Finset.single_le_sum (f := fun d => 2 * (Bcut + ((d + 1).factorial : ℝ) ^ 2 *
        (Lg d * (5 * K)))) (fun d _ => by have := hLg0 d; positivity) h0J).trans hW_C
    · obtain ⟨hχ1, one8⟩ := goodFacts p hp
      have oneR : twoHoleSymbol (greenProjection S R) (greenProjection S c) (8 * δ / (l : ℝ)) n p
          = 1 := by rw [twoHoleSymbol_comm]; exact one8
      have e := hγeq p hχ1 oneR
      rw [iteratedFDeriv_one_apply] at e
      exact e

end ThermalCrystals.Ground
