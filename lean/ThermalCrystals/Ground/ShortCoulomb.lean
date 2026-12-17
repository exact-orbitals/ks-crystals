import ThermalCrystals.Ground.TheoremJScalarGainParts
import ThermalCrystals.Ground.ShortCoulombLimit
import ThermalCrystals.Ground.ShortMaskEight
import ThermalCrystals.Ground.TheoremJInstanceTests
import ThermalCrystals.Ground.TheoremJInstanceForm
import ThermalCrystals.Ground.TheoremJCuspAssembly
import ThermalCrystals.Ground.TheoremJCuspRegularityTools
import ThermalCrystals.Ground.TheoremJInstanceCore
import ThermalCrystals.Ground.TheoremJSecondTraceIdentification
import ThermalCrystals.Ground.TheoremJTestedEquation
import ThermalCrystals.Ground.TheoremJInstanceVolume
import ThermalCrystals.Ground.GenericMultiplierSelectedPair

/-! The finite M2 and M3 cusp argument on a single
retained form. All masks here use the trace width δ. The sharp support
of the test fixes the smooth mask at 8δ. No lower-mode hypothesis enters. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
/-- The test function on the iterated-derivative form of the Laplacian. -/
theorem sum_iteratedFDeriv_eq_laplacian (φ : Phys → ℝ) (y : Phys) :
    ∑ i : Fin 3, iteratedFDeriv ℝ 2 φ y (fun _ => EuclideanSpace.single i (1 : ℝ)) =
      Laplacian.laplacian φ y := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext j
  fin_cases j <;> simp

namespace CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)

set_option maxHeartbeats 4000000 in
/-- Derive the receiver cusp of a convergent contracted trace of the detector
or a first-tag test. Only the receiver ball is shrunk after selection. -/
theorem cusp_supply (hTL : twoHole_receiver_statement)
    (hMult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0 : ℝ), ∀ δ > (0 : ℝ), δ ≤ s₀ →
    ∃ ρ₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
    ∀ {η : NeutralSmear} {ρ r : ℝ}, GreenSmear ρ η.profile →
      ρ ≤ ρ₀ → 0 < r → r ≤ r₀ →
    ∀ {green : T.TestGreen} {β C K U B : ℝ} {ν : ℕ → ℕ} {Ξ : ∀ m, T.TestColumn (ν m)},
    StrictMono ν → 0 ≤ B → 0 ≤ U →
    (∀ᶠ m in atTop, T.firstFormAt green η r δ β C K U B (ν m) (Ξ m)) →
    ∀ (Θ : ∀ m, T.TestColumn (ν m)),
    (∀ m, Θ m = Ξ m ∨ ∃ i : Fin 3, Θ m = T.lowerTest green δ (ν m) (Ξ m) 1 (fun _ => i)) →
    ∀ (b : Fin (2*T.q+1)) (j : Fin 3) {π : Phys → ℂ}, Continuous π →
    ∀ {D : ℝ}, 0 < D → (∀ y : Phys, ‖y‖ < D →
      Tendsto (fun m => inner ℂ (Θ m)
        (∑ a : Fin (2*(T.q+1)+1), (theoremJ_gradCoeff T.q a b j : ℂ) •
          (T.seq.ensemble (ν m)).twoHoleSecondTrace (T.two (ν m)) c
            (crystalNucleus M T.p) (centreCharge M c) (M.charge T.p.1) δ (T.q+1) a y))
          atTop (𝓝 (π y))) →
    ∃ γ, CuspData (M.charge T.p.1) π γ := by
  have hId := theoremJ_secondTrace_identification_of_receiver hTL (Λ := Λ)
  have hcd := T.pair
  obtain ⟨δT, hδT, hTδ⟩ := hTL M c T.p T.r T.r hcd (T.q+1) (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨δI, hδI, hIδ⟩ := hId M c T.p T.r T.r hcd (T.q+1)
  obtain ⟨δM, hδM, hMδ⟩ := hMult M c T.p T.r T.r hcd 0 0
  obtain ⟨aP, haP, CP, hCP, LP, hP⟩ :=
    twoHoleSelectedPairIncrement_force Λ (c := c) (R := crystalNucleus M T.p) hcd.ne_centre.symm
  refine ⟨min δT (min δI δM), lt_min hδT (lt_min hδI hδM), fun δ hδ hδle => ?_⟩
  have hδT' : δ ≤ δT := hδle.trans (min_le_left _ _)
  have hδI' : δ ≤ δI := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδM' : δ ≤ δM := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨rT, hrT, -, sT, hsT, -, C_shift, hCs, LT, CT, hCT, hTl⟩ := hTδ δ hδ hδT'
  obtain ⟨rI, hrI, sI, hsI, LI, CI, hCI, hIl⟩ := hIδ δ hδ hδI'
  obtain ⟨rM, hrM, ρM, hρM, RM, hRM, hMη⟩ := hMδ δ hδ hδM'
  refine ⟨ρM, hρM, RM, hRM, ?_⟩
  intro η ρ r_obs hη hρ hr0 hrR green β C K U B ν Ξ mono hB hU forms Θ belongs b j π hπc D hD hπ
  obtain ⟨LM, CM, hCM, hMl⟩ := hMη η hη hρ r_obs hr0 hrR (3*K)
  let w : ℝ := min rM aP / 2
  have hw : 0 < w := by positivity
  let L := min D (min (min rT sT) (min (min rI sI) w))
  have hL : 0 < L := by unfold L; positivity
  have hLle : L ≤ min (min rT sT) (min (min rI sI) w) := min_le_right _ _
  have hLT : L ≤ min rT sT := hLle.trans (min_le_left _ _)
  have hLI : L ≤ min rI sI := hLle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hLw : L ≤ w := hLle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Lc, hLc⟩ := twoHoleCentres_eventually Λ (c := c) (R := crystalNucleus M T.p)
    hcd.ne_centre
  let Lmax : ℕ := max (max LT LI) (max LM (max LP Lc))
  let ζ : ℝ := M.charge T.p.1
  let Z : ℝ := centreCharge M c
  let R := crystalNucleus M T.p
  let cf : Fin (2*(T.q+1)+1) → ℂ := fun a => ((theoremJ_gradCoeff T.q a b j : ℝ) : ℂ)
  let G : Phys → ℂ := fun y => ((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ)
  let CΘ := B * U
  have hCΘ : 0 ≤ CΘ := mul_nonneg hB hU
  let V := fun m (a : Fin (2*(T.q+1)+1)) (y : Phys) => inner ℂ (Θ m)
    ((T.seq.ensemble (ν m)).twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y)
  obtain ⟨Ct3, hCt3, hMT3⟩ := mixed_trace.{0} (2*(T.q+1)+3) 3 ((T.q+1)+3) 3 (by omega)
  let B3 : ℝ := Ct3 * (CΘ ^ 2 * CT ^ 2)
  obtain ⟨Mq, key⟩ : ∃ Mq : ℝ, ∀ᶠ m in atTop, ReceiverJets ζ L B3 Mq (V m) := by
    obtain ⟨Ct2, hCt2, hMT2⟩ := mixed_trace.{0} (2*(T.q+1)+3) 3 ((T.q+1)+4) 2 (by omega)
    obtain ⟨CtQ, hCtQ, hMTQ⟩ := mixed_trace.{0} (2*(T.q+1)+3) 3 ((T.q+1)+3) 2 (by omega)
    obtain ⟨Cj, hCj, hjH⟩ := theoremJ_jet_halfHolder
    let Kθ : ℝ := (1 + max (C_shift - C) 0) * CΘ ^ 2
    have hKθ : 0 ≤ Kθ := by positivity
    let T₀ : ℝ := (CM + CP) * CΘ * (2 * w + 1)
    have hT₀ : 0 ≤ T₀ := by positivity
    let c2 : ℂ := ((twoHoleKappa Z (T.q+1) ^ 2 / 2 : ℝ) : ℂ)
    let Cs : ℂ := (C_shift : ℂ)
    let a1 : ℝ := Cj * (CΘ * CT)
    let a2 : ℝ := Cj * (Real.sqrt Ct2 * (CΘ * CT))
    let a3 : ℝ := Cj * (Real.sqrt CtQ * (Real.sqrt Kθ * CT))
    let a4 : ℝ := Cj * (Real.sqrt Ct2 * CT)
    let a5 : ℝ := T₀ * (1 + Real.sqrt (2 * L))
    let a6 : ℝ := (Real.exp (|-ζ| * L) * (1 + |-ζ|)) * (1 + Real.sqrt (2 * L))
    have ha1 : 0 ≤ a1 := by positivity
    have ha2 : 0 ≤ a2 := by positivity
    have ha3 : 0 ≤ a3 := by positivity
    have ha4 : 0 ≤ a4 := by positivity
    have ha5 : 0 ≤ a5 := by positivity
    have ha6 : 0 ≤ a6 := by positivity
    let A : ℝ := a1 + a2 + a3 + a4 + a5 + a6
    have hA : 0 ≤ A := by positivity
    have hA1 : a1 ≤ A := by simp only [A]; linarith
    have hA2 : a2 ≤ A := by simp only [A]; linarith
    have hA3 : a3 ≤ A := by simp only [A]; linarith
    have hA4 : a4 ≤ A := by simp only [A]; linarith
    have hA5 : a5 ≤ A := by simp only [A]; linarith
    have hA6 : a6 ≤ A := by simp only [A]; linarith
    refine ⟨A + (2 * A * (A + ‖Cs‖ * A + 2 * A * A) + ‖c2‖ * (2 * A * A)), ?_⟩
    have late := (T.seq.size_tendsto.comp mono.tendsto_atTop).eventually_ge_atTop Lmax
    filter_upwards [late, forms] with m hm form
    change Lmax ≤ T.seq.size (ν m) at hm
    simp only [Lmax, max_le_iff] at hm
    obtain ⟨⟨hnT, hnI⟩, hnM, hnP, hnc⟩ := hm
    let l := T.seq.size (ν m)
    let hl := T.seq.size_pos (ν m)
    let Γ := T.seq.ensemble (ν m)
    let S := Λ.supercell l hl
    have h2l : 2 ≤ M.q * l ^ 3 := T.two (ν m)
    have hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := by omega
    have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
    have hcR : cellPoint S R - cellPoint S c ≠ 0 := (hLc l hl hnc).2
    obtain ⟨gT, QT, hTd, -⟩ := hTl l hnT hl Γ (T.two (ν m))
    have hgood := (hMl l hnM hl Γ gT).1
    obtain ⟨Q,read⟩ := form
    obtain ⟨⟨θ,hθ,hθC⟩,hsupp⟩ := read (Θ m) (belongs m)
    have normΘ : ‖Θ m‖ ≤ CΘ := by
      rw [← hθ]
      exact (Q.evaluation.le_opNorm θ).trans
        ((mul_le_of_le_one_left (norm_nonneg _) Q.contractive).trans hθC)
    let _ : InnerProductSpace ℝ QT.Carrier := InnerProductSpace.rclikeToReal ℂ QT.Carrier
    -- transfer of the test to the realization
    have hsupp' : ∀ᵐ p ∂columnMeasure' S (M.q * l ^ 3 - 2), Q.evaluation θ p ≠ 0 →
        twoHoleSymbol (cellPoint S c) (cellPoint S R) (16 * δ / (l : ℝ)) (M.q * l ^ 3 - 2) p = 1 := by
      filter_upwards [hsupp] with p hp hne
      exact (hp (by rwa [← hθ])).1
    have hδT : (δ / 2) / (l : ℝ) ≤ 16 * δ / (l : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hl0.le
    obtain ⟨θ', hθ'e, hθ'n⟩ :=
      Γ.normingExteriorForm_transfer_symbol hcR hδT Q QT θ hsupp'
    have hΘe : QT.evaluation θ' = Θ m := hθ'e.trans hθ
    have hθ'K : ‖θ'‖ ^ 2 ≤ Kθ :=
      hθ'n.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hθC 2)
        (by positivity))
    let J₀ := Γ.twoHolePhysicalSmoothMask c R (8 * δ)
    have hJ₀Θ : J₀ (Θ m) = Θ m :=
      T.mask_eight hδ (Θ m) (hsupp.mono fun p h nz => (h nz).1)
    have innerMask (x : T.TestColumn (ν m)) : inner ℂ (Θ m) (J₀ x) = inner ℂ (Θ m) x := by
      have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R)
          (8 * δ / (l : ℝ))) (Θ m) x
      exact sym.symm.trans (congrArg (fun w => inner ℂ w x) hJ₀Θ)
    -- the multiplier test of the second tag and the pair increment
    let am : Phys → ColumnIndex' (M.q * l ^ 3 - 2) → ℝ := fun y p =>
      twoHoleOneTagIncrement M l hl gT (cellPoint S R) y p.2.2.2 +
        twoHoleSelectedPairIncrement gT (cellPoint S c) (cellPoint S R) 0 y
    have ham : ∀ y, Measurable (am y) := fun y =>
      ((Γ.measurable_oneTagIncrement hN' gT (cellPoint S c) (cellPoint S R) y).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))).add_const _
    have ham0 : ∀ p, am 0 p = 0 := fun p => by
      simp only [am, twoHoleOneTagIncrement_zero, GroundCell.selectedPairIncrement_zero_zero,
        add_zero]
    have hw2 : 2 * w ≤ min rM aP := by simp only [w]; linarith
    have hPlip : ∀ y y' : Phys, ‖y‖ < 2 * w → ‖y'‖ < 2 * w →
        |twoHoleSelectedPairIncrement gT (cellPoint S c) (cellPoint S R) 0 y -
          twoHoleSelectedPairIncrement gT (cellPoint S c) (cellPoint S R) 0 y'| ≤
          CP * ‖y - y'‖ := by
      intro y y' hy hy'
      have hball : ∀ v : Phys, ‖v‖ < 2 * w → v ∈ closedBall (0 : Phys) aP := fun v hv =>
        mem_closedBall_zero_iff.2 (hv.le.trans (hw2.trans (min_le_right _ _)))
      have hd : ∀ v ∈ closedBall (0 : Phys) aP, DifferentiableAt ℝ
          (fun v => twoHoleSelectedPairIncrement gT (cellPoint S c)
            (cellPoint S R) 0 v) v := fun v hv =>
        (hP l hnP hl Γ.cell.green_eq gT 0 v (by simp [haP.le])
          (mem_closedBall_zero_iff.1 hv)).2.1
      have hbd : ∀ v ∈ closedBall (0 : Phys) aP, ‖fderiv ℝ
          (fun v => twoHoleSelectedPairIncrement gT (cellPoint S c)
            (cellPoint S R) 0 v) v‖ ≤ CP := fun v hv =>
        (hP l hnP hl Γ.cell.green_eq gT 0 v (by simp [haP.le])
          (mem_closedBall_zero_iff.1 hv)).2.2
      have := (convex_closedBall (0 : Phys) aP).norm_image_sub_le_of_norm_fderiv_le hd hbd
        (hball y' hy') (hball y hy)
      rwa [Real.norm_eq_abs] at this
    have hRlip : ∀ᵐ p ∂columnMeasure' S (M.q * l ^ 3 - 2), Θ m p ≠ 0 →
        ∀ y y' : Phys, ‖y‖ < 2 * w → ‖y'‖ < 2 * w →
          |twoHoleOneTagIncrement M l hl gT (cellPoint S R) y p.2.2.2 -
            twoHoleOneTagIncrement M l hl gT (cellPoint S R) y' p.2.2.2| ≤
            CM * ‖y - y'‖ := by
      filter_upwards [hsupp] with p hp hne y y' hy hy'
      obtain ⟨hs1, hs3, hs4⟩ := hp hne
      obtain ⟨-, hcdR, -, hbdR⟩ := hgood p ⟨hs1, hs3, hs4⟩
      have hbr : ∀ v : Phys, ‖v‖ < 2 * w → v ∈ ball (0 : Phys) rM := fun v hv =>
        mem_ball_zero_iff.2 (hv.trans_le (hw2.trans (min_le_left _ _)))
      exact abs_sub_le_of_iteratedFDeriv_one hcdR (by norm_num)
        (fun v hv => hbdR 1 (by norm_num) v hv) y (hbr y hy) y' (hbr y' hy')
    have hlip : ∀ᵐ p ∂columnMeasure' S (M.q * l ^ 3 - 2), Θ m p ≠ 0 →
        ∀ y y' : Phys, ‖y‖ < 2 * w → ‖y'‖ < 2 * w →
          |am y p - am y' p| ≤ (CM + CP) * ‖y - y'‖ := by
      filter_upwards [hRlip] with p hp hne y y' hy hy'
      have h1 := hp hne y y' hy hy'
      have h2 := hPlip y y' hy hy'
      calc |am y p - am y' p| = |(twoHoleOneTagIncrement M l hl gT (cellPoint S R) y p.2.2.2 -
            twoHoleOneTagIncrement M l hl gT (cellPoint S R) y' p.2.2.2) +
            (twoHoleSelectedPairIncrement gT (cellPoint S c) (cellPoint S R) 0 y -
          twoHoleSelectedPairIncrement gT (cellPoint S c) (cellPoint S R) 0 y')| := by
            simp only [am]; ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    obtain ⟨t, htb, htl, -, hteq⟩ := exists_lipTest_vector hw (by linarith) am ham ham0 (Θ m)
      (normΘ) hlip
    have hB : ∀ y : Phys, ‖y‖ ≤ w → ∀ᵐ p ∂columnMeasure' S (M.q * l ^ 3 - 2),
        QT.evaluation θ' p ≠ 0 →
          |twoHoleOneTagIncrement M l hl gT (cellPoint S R) y p.2.2.2| ≤ CM * w := by
      intro y hy
      rw [hΘe]
      filter_upwards [hRlip] with p hp hne
      have h1 := hp hne y 0 (by linarith) (by simp [hw])
      rw [twoHoleOneTagIncrement_zero, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hy hCM)
    have ht : ∀ y : Phys, ‖y‖ ≤ w → t y =ᵐ[columnMeasure' S (M.q * l ^ 3 - 2)] fun p =>
        ((twoHoleOneTagIncrement M l hl gT (cellPoint S R) y p.2.2.2 +
          twoHoleSelectedPairIncrement gT (cellPoint S c) (cellPoint S R) 0 y : ℝ)
          : ℂ) * QT.evaluation θ' p := by
      intro y hy
      rw [hΘe]
      exact hteq y hy
    have hCMP : 0 ≤ (CM + CP) * CΘ := mul_nonneg (by linarith) hCΘ
    have htH : HalfHolderOn L A t := by
      refine (HalfHolderOn.of_lipschitz hT₀ hL.le (fun y _ => (htb y).trans ?_)
        (fun x _ y _ => (htl x y).trans ?_)).mono hA5
      · exact mul_le_mul_of_nonneg_left (by linarith) hCMP
      · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCMP (by linarith)) (norm_nonneg _)
    have hGH : HalfHolderOn L A G := (halfHolderOn_gauge (-ζ) hL.le).mono hA6
    -- the scalar maps
    let Lc : ColumnSpace' S (M.q * l ^ 3 - 2) →L[ℝ] ℂ := (innerSL ℂ (Θ m)).restrictScalars ℝ
    have hLc : ‖Lc‖ ≤ CΘ := by
      simp only [Lc]
      rw [ContinuousLinearMap.norm_restrictScalars, innerSL_apply_norm]
      exact normΘ
    let Tθ : QT.Carrier →L[ℝ] ℂ := (innerSL ℂ θ').restrictScalars ℝ
    have hTθ : ‖Tθ‖ ^ 2 ≤ Kθ := by
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hθ'K
      simp only [Tθ]
      rw [ContinuousLinearMap.norm_restrictScalars]
      exact (innerSL_apply_norm ℂ θ').le
    have perA : ∀ a : Fin (2*(T.q+1)+1), ∃ (TKa : List (Fin 3) → Phys → ℂ) (qa : Phys → ℂ),
        IsHilbertSobolevJet 3 TKa ∧ hilbertJetNormSq TKa 3 ≤ B3 ∧
        (∀ y : Phys, ‖y‖ < L → inner ℂ (Θ m)
            (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y) =
          G y * hilbertRep (TKa []) y) ∧
        HalfHolderOn L (A + (2 * A * (A + ‖Cs‖ * A + 2 * A * A) + ‖c2‖ * (2 * A * A))) qa ∧
        (∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 L →
          (∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) •
              (G x * hilbertRep (TKa []) x)) = ∫ x, φ x • qa x) := by
      intro a
      obtain ⟨⟨J_K0, J_Q0, hK2, hK2n, hK3, hK3n, hQj, hQn, hQK, hK0⟩,
        ⟨kd, Jkd, hJkd, hJkdn, hJkdeq, hweak⟩⟩ := hTd (T.q+1) le_rfl a
      obtain ⟨J_I, hIj, -, hIK, hItr⟩ := hIl l hnI hl Γ (T.two (ν m)) (T.q+1) le_rfl a
      -- the jets
      let MK : List (Fin (2*(T.q+1)+3)) → List (Fin 3) → PartialWaveSpace (T.q+1) × Phys → ℂ :=
        fun wX wy z => Lc (J_K0 wX wy z)
      have hMK3 : IsMixedSobolevJet ((T.q+1)+3) 3 MK := hK3.map_clm Lc
      have hMK2 : IsMixedSobolevJet ((T.q+1)+4) 2 MK := hK2.map_clm Lc
      have hLc2 : ‖Lc‖ ^ 2 ≤ CΘ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLc 2
      have hMK3n : mixedJetNormSq MK ((T.q+1)+3) 3 ≤ CΘ ^ 2 * CT ^ 2 :=
        (mixedJetNormSq_map_clm_le hK3 Lc).trans
          (mul_le_mul hLc2 hK3n (mixedJetNormSq_nonneg _ _ _) (sq_nonneg _))
      have hMK2n : mixedJetNormSq MK ((T.q+1)+4) 2 ≤ CΘ ^ 2 * CT ^ 2 :=
        (mixedJetNormSq_map_clm_le hK2 Lc).trans
          (mul_le_mul hLc2 hK2n (mixedJetNormSq_nonneg _ _ _) (sq_nonneg _))
      let TKa : List (Fin 3) → Phys → ℂ := fun v => ⇑(mixedTrace MK v 0)
      obtain ⟨hTK3, hTK3n⟩ := (hMT3 ℂ MK hMK3).2 0
      obtain ⟨hTK2, hTK2n⟩ := (hMT2 ℂ MK hMK2).2 0
      obtain ⟨hPK2, hPK2n⟩ := (hMT2 _ J_K0 hK2).2 0
      let MQ : List (Fin (2*(T.q+1)+3)) → List (Fin 3) → PartialWaveSpace (T.q+1) × Phys → ℂ :=
        fun wX wy z => Tθ (J_Q0 wX wy z)
      have hMQ : IsMixedSobolevJet ((T.q+1)+3) 2 MQ := hQj.map_clm Tθ
      have hMQn : mixedJetNormSq MQ ((T.q+1)+3) 2 ≤ Kθ * CT ^ 2 :=
        (mixedJetNormSq_map_clm_le hQj Tθ).trans
          (mul_le_mul hTθ hQn (mixedJetNormSq_nonneg _ _ _) hKθ)
      obtain ⟨hTQ2, hTQ2n⟩ := (hMTQ ℂ MQ hMQ).2 0
      let Mk : List (Fin 3) → Phys → ℂ := fun v y => Lc (Jkd v y)
      have hMk : IsHilbertSobolevJet 2 Mk := hJkd.map_clm Lc
      have hMkn : hilbertJetNormSq Mk 2 ≤ CΘ ^ 2 * CT ^ 2 :=
        (hilbertJetNormSq_map_clm_le hJkd Lc).trans
          (mul_le_mul hLc2 hJkdn (hilbertJetNormSq_nonneg _ _) (sq_nonneg _))
      -- the representatives
      let rK : Phys → ℂ := hilbertRep (TKa [])
      let rQ : Phys → ℂ := hilbertRep ((fun v => ⇑(mixedTrace MQ v 0)) [])
      let PK := hilbertRep ((fun v => ⇑(mixedTrace J_K0 v 0)) [])
      let rk : Phys → ℂ := hilbertRep (Mk [])
      have hrK : ∀ y, rK y = inner ℂ (Θ m) (mixedPointValue J_K0 0 y) := fun y =>
        mixedPointValue_clm (by omega) (by norm_num) hK2 Lc 0 y
      have hrQ : ∀ y, rQ y = inner ℂ θ' (mixedPointValue J_Q0 0 y) := fun y =>
        mixedPointValue_clm (by omega) (by norm_num) hQj Tθ 0 y
      have hKQ : ∀ y, mixedPointValue J_K0 0 y = QT.evaluation (mixedPointValue J_Q0 0 y) :=
        fun y => mixedPointValue_eq_clm hQj hK2 QT.evaluation (hQK [] [] (by simp) (by simp))
          ((0, y) : Chart (T.q+1))
      have hKI := mixedPointValue_eq_on (by omega) (by norm_num) (by omega) (by norm_num) hK2 hIj
        (r := min rT rI) (s := min sT sI)
        (le_min (hLT.trans (min_le_left _ _)) (hLI.trans (min_le_left _ _)))
        (le_min (hLT.trans (min_le_right _ _)) (hLI.trans (min_le_right _ _))) (by
          filter_upwards [hK0, hIK] with z h1 h2 hz1 hz2
          rw [h1 (ball_subset_ball (min_le_left _ _) hz1) (ball_subset_ball (min_le_left _ _) hz2),
            h2 (ball_subset_ball (min_le_right _ _) hz1) (ball_subset_ball (min_le_right _ _) hz2)])
      have hJV : ∀ y : Phys, ‖y‖ < L →
          J₀ (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y) =
            G y • mixedPointValue J_K0 0 y := by
        intro y hy
        have hz : ((0, y) : Chart (T.q+1)) ∈ ball (0 : Chart (T.q+1)) L := by
          rw [mem_ball_zero_iff, Prod.norm_def]
          simpa using hy
        have e1 : mixedPointValue J_K0 0 y = mixedPointValue J_I 0 y := hKI (0, y) hz
        rw [hItr y (hy.trans_le (hLI.trans (min_le_right _ _))), e1]
        exact (Complex.coe_smul _ _).symm
      have hV : ∀ y : Phys, ‖y‖ < L → inner ℂ (Θ m)
          (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y) = G y * rK y := by
        intro y hy
        have e3 : inner ℂ (Θ m) (J₀ (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y)) =
            inner ℂ (Θ m) (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y) :=
          innerMask _
        rw [← e3, hJV y hy, inner_smul_right, hrK y]
      -- the Hölder bounds
      have hrkH : HalfHolderOn L A rk := by
        refine ((hjH ℂ Mk hMk).2 L).mono ((mul_le_mul_of_nonneg_left ?_ hCj).trans hA1)
        refine sqrt_le_of_le_sq (by positivity) (hMkn.trans (le_of_eq (by ring)))
      have hrKH : HalfHolderOn L A rK := by
        refine ((hjH ℂ TKa hTK2).2 L).mono ((mul_le_mul_of_nonneg_left ?_ hCj).trans hA2)
        refine sqrt_le_of_le_sq (by positivity) (hTK2n.trans ?_)
        rw [mul_pow, mul_pow, Real.sq_sqrt hCt2]
        exact mul_le_mul_of_nonneg_left hMK2n hCt2
      have hrQH : HalfHolderOn L A rQ := by
        refine ((hjH ℂ _ hTQ2).2 L).mono ((mul_le_mul_of_nonneg_left ?_ hCj).trans hA3)
        refine sqrt_le_of_le_sq (by positivity) (hTQ2n.trans ?_)
        rw [mul_pow, mul_pow, Real.sq_sqrt hCtQ, Real.sq_sqrt hKθ]
        exact (mul_le_mul_of_nonneg_left hMQn hCtQ).trans (le_of_eq (by ring))
      have hPKH : HalfHolderOn L A PK := by
        refine ((hjH _ _ hPK2).2 L).mono ((mul_le_mul_of_nonneg_left ?_ hCj).trans hA4)
        refine sqrt_le_of_le_sq (by positivity) (hPK2n.trans ?_)
        rw [mul_pow, Real.sq_sqrt hCt2]
        exact mul_le_mul_of_nonneg_left hK2n hCt2
      let qa : Phys → ℂ := fun y =>
        rk y - (G y * (rQ y - Cs * rK y + inner ℂ (t y) (PK y)) - c2 * (G y * rK y))
      have hqH : HalfHolderOn L (A + (2 * A * (A + ‖Cs‖ * A + 2 * A * A) + ‖c2‖ * (2 * A * A)))
          qa :=
        hrkH.sub ((hGH.mul ((hrQH.sub (hrKH.const_mul Cs)).add (htH.inner hPKH hA hA)) hA
          (by positivity)).sub ((hGH.mul hrKH hA hA).const_mul c2))
      refine ⟨TKa, qa, hTK3, hTK3n.trans (mul_le_mul_of_nonneg_left hMK3n hCt3), hV, hqH,
        fun φ hφ hc hs => ?_⟩
      -- the weak equation
      have hfix : J₀ (QT.evaluation θ') = QT.evaluation θ' := by rw [hΘe]; exact hJ₀Θ
      have hsT : tsupport φ ⊆ ball 0 sT := hs.trans (ball_subset_ball (hLT.trans (min_le_right _ _)))
      have hw' : (∫ y : Phys, (-(1 / 2 : ℝ) * (∑ i : Fin 3, iteratedFDeriv ℝ 2 φ y
            (fun _ => EuclideanSpace.single i (1 : ℝ))) - (ζ / ‖y‖) * φ y) •
            inner ℂ (QT.evaluation θ') (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y)) =
          ∫ y : Phys, φ y • (inner ℂ (QT.evaluation θ') (kd y) -
            (Γ.twoHoleRegularFormPair hN' gT (cellPoint S c) (cellPoint S R) Z ζ 0 y
              (QT.evaluation θ') (J₀ (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y)) -
              c2 * inner ℂ (QT.evaluation θ')
                (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y))) :=
        hweak θ' hfix φ hφ hc hsT
      have hL1 : (fun x => (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) •
          (G x * hilbertRep (TKa []) x)) = fun y => (-(1 / 2 : ℝ) * (∑ i : Fin 3,
            iteratedFDeriv ℝ 2 φ y (fun _ => EuclideanSpace.single i (1 : ℝ))) -
            (ζ / ‖y‖) * φ y) •
            inner ℂ (QT.evaluation θ') (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y) := by
        funext y
        rw [sum_iteratedFDeriv_eq_laplacian, hΘe]
        by_cases hy : y ∈ ball (0 : Phys) L
        · rw [hV y (mem_ball_zero_iff.1 hy)]
        · have hy' : y ∉ tsupport φ := fun h => hy (hs h)
          rw [theoremJ_laplacian_eq_zero_of_notMem_tsupport hy',
            image_eq_zero_of_notMem_tsupport hy']
          simp
      obtain ⟨CE2, -, hE2⟩ := jet_embedding.{0} 3 2 (by norm_num)
      have hR1 : (fun y => φ y • (inner ℂ (QT.evaluation θ') (kd y) -
            (Γ.twoHoleRegularFormPair hN' gT (cellPoint S c) (cellPoint S R) Z ζ 0 y
              (QT.evaluation θ') (J₀ (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y)) -
              c2 * inner ℂ (QT.evaluation θ')
                (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y)))) =ᵐ[volume]
          fun y => φ y • qa y := by
        filter_upwards [(hE2 ℂ Mk hMk).2.1, hJkdeq] with y h1 h2
        by_cases hy : y ∈ ball (0 : Phys) L
        · have hy' : ‖y‖ < L := mem_ball_zero_iff.1 hy
          have hys : y ∈ ball (0 : Phys) sT :=
            ball_subset_ball (hLT.trans (min_le_right _ _)) hy
          congr 1
          have ek : inner ℂ (QT.evaluation θ') (kd y) = rk y := by
            rw [hΘe]
            have e3 : inner ℂ (Θ m) (J₀ (kd y)) = inner ℂ (Θ m) (kd y) :=
              innerMask _
            rw [← e3, ← h2 hys]
            exact h1.symm
          have hyw : ‖y‖ ≤ w := hy'.le.trans hLw
          have hpair := Γ.testedPair_eq (hN := hN') (g := gT) hcR
            (by positivity : (0 : ℝ) < (δ / 2) / (l : ℝ)) QT θ' (mixedPointValue J_Q0 0 y)
            (Real.exp (-ζ * ‖y‖)) y (hB y hyw) (t y) (ht y hyw)
          rw [twoHoleSiteCharge_cellPoint_nucleus, twoHoleSiteCharge_cellPoint] at hpair
          have eJ : J₀ (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y) =
              ((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ) • QT.evaluation (mixedPointValue J_Q0 0 y) := by
            rw [hJV y hy', hKQ y]
          have eV : inner ℂ (QT.evaluation θ')
              (Γ.twoHoleSecondTrace (T.two (ν m)) c R Z ζ δ (T.q+1) a y) = G y * rK y := by
            rw [hΘe]; exact hV y hy'
          rw [ek, eJ, hpair, eV, hΘe, ← hKQ y, ← hrK y, ← hrQ y]
          rfl
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), zero_smul, zero_smul]
      rw [hL1, hw']
      exact integral_congr_ae hR1
    choose TKf qf h1 h2 h3 h4 h5 using perA
    exact ⟨TKf, qf, h1, h2, h3, h4, h5⟩
  refine receiver_cusp (M.charge_pos T.p.1).le hL cf V key hπc ?_
  intro y hy
  simpa only [inner_sum, inner_smul_right, cf, V, R, Z, ζ] using hπ y (hy.trans_le (min_le_left _ _))

end CFinalGDRetained
end ThermalCrystals.Ground
