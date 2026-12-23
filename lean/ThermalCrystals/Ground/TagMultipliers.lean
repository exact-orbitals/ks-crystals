module

public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.NormingLowerPairing
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS
public import ThermalCrystals.Ground.SobolevTraceMixedTrace
public import ThermalCrystals.Ground.TagIncrementMask
public import ThermalCrystals.Ground.TagIncrementBounds
public import ThermalCrystals.Ground.TagIncrementCoeff
public import ThermalCrystals.Ground.GreenDerivativeBound
public import ThermalCrystals.Ground.NormingPair
public import ThermalCrystals.Ground.TwoHoleLiftBase

/-! The field and count weights bound the Taylor multipliers of both tag potentials on the support
of one symmetric cutoff. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier SpectatorSymbol

private theorem min_pair_le (f : Bool → ℝ) (i : Bool) : min (f false) (f true) ≤ f i := by
  cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

set_option maxHeartbeats 1000000 in
/-- Uniform Taylor multipliers of both tag potentials on a common cutoff. -/
theorem tag_multiplier :
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
      (J : ℕ),
    ∃ δ₀ > (0 : ℝ), ∀ δ > (0 : ℝ), δ ≤ δ₀ → ∃ a > (0 : ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ a →
    ∀ r_obs > (0 : ℝ), r_obs ≤ a → ∀ K₁ : ℝ,
    ∃ L₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ l ≥ L₀, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
      let R := crystalNucleus M p_R
      let good : TwoColumnIndex (M.q * l ^ 3 - 2) → Prop := fun p =>
        twoHoleSymbol (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
          (16 * δ / (l : ℝ)) (M.q * l ^ 3 - 2) p = 1 ∧
        E.twoHoleCountSymbol c R p ≤ K₁ ∧
        E.twoHoleFieldSymbol η c R (centreCharge M c) (M.charge p_R.1) r_obs p ≤ K₁
      ∀ e : Phys, e = c ∨ e = R →
        let u : TwoColumnIndex (M.q * l ^ 3 - 2) → Phys → ℝ := fun p x =>
          twoHoleOneTagIncrement M l hl g (reducePosition (Λ.supercell l hl) e) x p.2.2.2
        (∀ p, good p → ContDiffOn ℝ (J + 1) (u p) (ball 0 a) ∧
          ∀ j ≤ J + 1, ∀ x ∈ ball (0 : Phys) a, ‖iteratedFDeriv ℝ j (u p) x‖ ≤ C) ∧
        ∀ j, 1 ≤ j → j ≤ J → ∀ ι : Fin j → Fin 3,
          ∃ (γ : Rep (M.q * l ^ 3 - 2)) (G : FirstDerivatives (Λ.supercell l hl) γ),
            (∀ q, |γ q| ≤ 1) ∧ (∀ (π : Equiv.Perm (Fin (M.q * l ^ 3 - 2))) q, γ (q ∘ π) = γ q) ∧
            (∀ q, ∑ i, ∑ b, (G.d i b q) ^ 2 ≤ C) ∧
            ∀ p, good p →
              iteratedFDeriv ℝ j (u p) 0 (fun t => EuclideanSpace.single (ι t) 1) = C * γ p.2.2.2 := by
  intro Λ M c p_R J
  let site (i : Bool) := if i then crystalNucleus M p_R else c
  have hP := greenDeriv_bounded
  choose D hD sep using fun i => exists_crystalNucleus_clearance M (site i)
  choose r hr bounds using fun i => oneTag_iteratedFDeriv_bounds M (site i)
  let T := ‖toCoordCLM Λ‖
  have hT : 0 ≤ T := norm_nonneg _
  let inj := greenInjectivityRadius Λ
  have hinj : 0 < inj := (greenInjectivityRadius_spec Λ).1
  refine ⟨1, one_pos, ?_⟩
  intro δ hδ _
  let ε := 4 * δ / (T + 1)
  have hε : 0 < ε := by positivity
  have hTε : T * ε < 4 * δ := by
    unfold ε
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  let a := min (min (min (r false) (r true) / 2) (min 1 (1 / (4 * (T + 1)))))
    (min (min (D false) (D true) / 3) (min (ε / 2) (inj / 4)))
  have ha : 0 < a := by
    have := hr false
    have := hr true
    have := hD false
    have := hD true
    positivity
  have ha' := le_refl a
  conv at ha' =>
    rhs
    unfold a
  simp only [le_min_iff] at ha'
  obtain ⟨⟨har, ha1, haT⟩, haD, haε, hainj⟩ := ha'
  have ar (i : Bool) : a < r i := by linarith only [ha, har, min_pair_le r i]
  have Ta : T * a ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left haT hT).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨a, ha, ?_⟩
  intro η ρ hη hρa o ho _ K₁
  have hρ := hη.radius_pos
  have clear (i : Bool) : 2 * ρ + ρ ≤ D i := by linarith only [hρa, haD, min_pair_le D i]
  have far : T * (2 * ε) < 2 * (8 * δ) := by nlinarith only [hTε, hδ]
  have fit : T * (2 * ρ + ρ) < 2 * (8 * δ) := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [hρa, haε, hε]) hT) far
  have hρε : ρ < 2 * ε := by linarith only [hρa, haε, hε]
  have hρinj : 2 * ρ < inj := by linarith only [hρa, hainj, hinj]
  -- Average inside the observation ball to control the lower orders at the centre.
  let t := min ρ o
  obtain ⟨κ, hκ⟩ := exists_greenSmear (show 0 < t from lt_min hρ ho)
  choose Bκ hBκ0 hBκ using fun d => GreenSmear.exists_iteratedFDeriv_bound hκ d
  have htρ : t ≤ ρ := min_le_left _ _
  have ht : t < 2 * ρ := by linarith
  have hto : t ≤ o := min_le_right _ _
  let K := max K₁ 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hK₁ : K₁ ≤ K := le_max_left _ _
  let N := max (J + 1) 5
  have hN5 : 5 ≤ N := le_max_right _ _
  choose A hA B _hB deriv using fun i => bounds i hN5 hε (ar i) (by linarith only [haε, hε]) ha1 Ta
  let vol := (volume (closedBall (0 : Phys) t)).toReal
  have hvol : 0 ≤ vol := ENNReal.toReal_nonneg
  let b := ∑ d ∈ Finset.range N, Bκ d * (vol + (5 * K) ^ 2) / 2
  have hb : 0 ≤ b := Finset.sum_nonneg fun d _ => by have := hBκ0 d; positivity
  let U (i : Bool) := (N : ℝ) * b + (A i * (5 * K) + B i)
  -- Fix the cutoff and multiplier costs before choosing the cell.
  obtain ⟨P, hP0, l₀, pairs⟩ := norming_pair_cost Λ η hη o o
  obtain ⟨Bcut, hBcut, cutoffCost⟩ :=
    normingTestCutoff_cost Λ (a := 32 * δ) (by positivity) hP0
  choose L hL grad using fun d : ℕ =>
    normingTaylorSymbol_first_sq_le M η hη (j := d + 1) (by omega) hρε
  let cost (d : ℕ) := 2 * (Bcut + ((d + 1).factorial : ℝ) ^ 2 * (L d * (5 * K)))
  have hcost (d : ℕ) : 0 ≤ cost d := by
    unfold cost
    have := hL d
    positivity
  let C := max (max 1 (∑ d ∈ Finset.range J, cost d)) (max (U false) (U true))
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hUC (i : Bool) : U i ≤ C := by
    refine le_trans ?_ (le_max_right _ _)
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨max l₀ 2, C, zero_le_one.trans hC1, ?_⟩
  intro l hlL hl E g R good e he
  obtain ⟨i, rfl⟩ : ∃ i, e = site i := he.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  intro u
  let S := Λ.supercell l hl
  let n := M.q * l ^ 3 - 2
  let X := greenProjection S c
  let Y := greenProjection S R
  let Z := centreCharge M c
  let ζ : ℝ := M.charge p_R.1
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
  have injS : inj ≤ greenInjectivityRadius S := greenInjectivityRadius_le_supercell Λ l hl
  have inj2 : max (2 * ρ) ρ < greenInjectivityRadius S := by
    rw [max_eq_left (by linarith only [hρ])]; exact hρinj.trans_le injS
  have inj1 : ρ < greenInjectivityRadius S :=
    (by linarith only [hρ] : ρ < 2 * ρ).trans (hρinj.trans_le injS)
  have hZc : twoHoleSiteCharge M l hl (greenProjection S (site false)) = Z :=
    twoHoleSiteCharge_reducePosition M l hl c
  have hZR : twoHoleSiteCharge M l hl (greenProjection S (site true)) = ζ :=
    twoHoleSiteCharge_reducePosition_nucleus M l hl p_R
  -- the cutoff
  let O := closedBall c o
  let V' := closedBall R o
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
  let f := normingPair s m
  let F := normingPairDerivatives (first (countSmooth S l X Y n))
    (first (patchAmplitude_smooth hG η hI hJ hO hV' (n := n)))
  let w := 32 * δ / (l : ℝ)
  have hw : 0 < w := by positivity
  have hw4 : w / 4 = 8 * δ / (l : ℝ) := by ring
  let χ := normingTestCutoff X Y w K f
  let Gχ := normingTestCutoffFirst (S := S) X Y w K F
  have χrange (q : SectorConfig n) := normingTestCutoff_range X Y w K f q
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
  have cutoff (p : TwoColumnIndex n) (hp : good p) : χ p.2.2.2 = 1 := by
    obtain ⟨one, cnt, fld⟩ := hp
    have hs1 : 1 ≤ s p.2.2.2 := one_le_twoHoleCountMajorant ..
    have hsK : s p.2.2.2 ≤ K := (show s p.2.2.2 = E.twoHoleCountSymbol c R p from rfl) ▸
      cnt.trans hK₁
    have hm0 : 0 ≤ m p.2.2.2 := Real.sqrt_nonneg _
    have hmK : m p.2.2.2 ≤ K := (show m p.2.2.2 = E.twoHoleFieldSymbol η c R Z ζ o p from rfl) ▸
      fld.trans hK₁
    change twoHoleSmooth X Y (w / 4) n p * upperCountCutoff _ (normingJointSquare f p.2.2.2) = 1
    have h2 : twoHoleSymbol X Y (2 * (w / 4)) n p = 1 := by
      rw [hw4, show 2 * (8 * δ / (l : ℝ)) = 16 * δ / (l : ℝ) by ring]; exact one
    rw [twoHoleSmooth_eq_one (by positivity) h2, upperCountCutoff_one (by positivity), one_mul]
    rw [weights]
    nlinarith only [hs1, hsK, hm0, hmK, hK]
  -- On the active set, put the selected centre first in the sharp symbol.
  let x := greenProjection S (site i)
  let y := greenProjection S (site (!i))
  have active (p : TwoColumnIndex n) (nz : χ p.2.2.2 ≠ 0) :
      twoHoleSymbol x y (8 * δ / (l : ℝ)) n p = 1 ∧
      (∑ k, twoHoleCountKernel l x (p.2.2.2 k).1) ≤ 5 * K ∧
      ContDiffOn ℝ (J + 1) (u p) (ball 0 a) ∧
      ∀ j ≤ J + 1, ∀ z ∈ ball (0 : Phys) a, ‖iteratedFDeriv ℝ j (u p) z‖ ≤ C := by
    obtain ⟨one, joint⟩ := normingTestCutoff_active hw hK f p nz
    rw [hw4] at one
    rw [weights] at joint
    have sharp : twoHoleSymbol x y (8 * δ / (l : ℝ)) n p = 1 := by
      cases i
      · exact one
      · rw [twoHoleSymbol_comm]
        exact one
    have cnt : s p.2.2.2 ≤ 5 * K := by nlinarith only [joint, sq_nonneg (m p.2.2.2), hK]
    have mass : E.twoHoleFieldSymbol η c R Z ζ o p ≤ 5 * K := by
      change m p.2.2.2 ≤ 5 * K
      nlinarith only [joint, sq_nonneg (s p.2.2.2), hK]
    have sum : (∑ k, twoHoleCountKernel l x (p.2.2.2 k).1) ≤ 5 * K := by
      refine le_trans ?_ cnt
      change _ ≤ twoHoleCountMajorant l X Y (fun k => (p.2.2.2 k).1)
      unfold twoHoleCountMajorant
      refine le_trans (Finset.sum_le_sum ?_) (le_add_of_nonneg_left zero_le_one)
      intro k _
      cases i
      · exact le_add_of_nonneg_right (twoHoleCountKernel_pos l Y (p.2.2.2 k).1).le
      · exact le_add_of_nonneg_left (twoHoleCountKernel_pos l X (p.2.2.2 k).1).le
    have masses := E.fieldSymbol_patch_le η c R Z ζ o p mass
    have coeff := oneTag_centreCoeffs_le M l hl hG g η hη hκ htρ hN (site i) (site (!i))
      ht fit (sep i) (clear i) inj2 p sharp N hBκ0 hBκ hto (A := (5 * K) ^ 2) (by
        cases i
        · rw [hZc]
          exact masses.1
        · rw [hZR]
          exact masses.2)
    have dist := fun k =>
      (twoHoleSymbol_torusDist hl (c := site i) (R := site (!i)) far sharp k).1
    obtain ⟨sm, du⟩ := deriv i l hl hG g p.2.2.2 dist hb coeff
    refine ⟨sharp, sum, sm.of_le (by exact_mod_cast le_top), ?_⟩
    intro j hj z hz
    refine (du j (hj.trans (le_max_left _ _)) z hz).trans (le_trans ?_ (hUC i))
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left sum (hA i)) le_rfl)
  constructor
  · intro p hp
    exact (active p (by rw [cutoff p hp]; exact one_ne_zero)).2.2
  intro j hj hjJ ι
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  let v : Fin (d + 1) → Phys := fun k => EuclideanSpace.single (ι k) 1
  have hv : ∏ k, ‖v k‖ = 1 := Finset.prod_eq_one fun k _ => by simp [v]
  obtain ⟨γ, G, hγ, sym, bound, eq⟩ := oneTag_taylorMultiplier M l hl hG g η hη hN
    (site i) (site (!i)) (a := 8 * δ) (t := 2 * ρ) (by positivity) fit (sep i) (clear i)
    inj1 Gχ χrange χsym hBcut χcost hj v hC1
    (mul_nonneg (hL d) (by positivity : (0 : ℝ) ≤ 5 * K)) (fun q nz => by
      obtain ⟨sharp, sum, _, du⟩ := active (0, 0, 0, q) nz
      refine ⟨sharp, ?_, ?_⟩
      · rw [← Real.norm_eq_abs]
        refine (ContinuousMultilinearMap.le_opNorm _ v).trans ?_
        rw [hv, mul_one]
        exact du (d + 1) (by omega) 0 (mem_ball_self ha)
      · have dist := fun k =>
          (twoHoleSymbol_torusDist hl (c := site i) (R := site (!i)) far sharp k).1
        have hg := grad d l hl hG (site i) v q dist
        rw [hv, one_pow, mul_one] at hg
        exact hg.trans (mul_le_mul_of_nonneg_left sum (hL d)))
  refine ⟨γ, G, hγ, sym, fun q => (bound q).trans ?_, fun p hp => ?_⟩
  · have hd : d ∈ Finset.range J := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (f := cost) (fun k _ => hcost k) hd).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · have one := cutoff p hp
    exact eq p one (active p (by rw [one]; exact one_ne_zero)).1

end ThermalCrystals.Ground
