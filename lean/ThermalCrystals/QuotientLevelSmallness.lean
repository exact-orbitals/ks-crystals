import ThermalCrystals.QuotientLevelSmallnessStep
import ThermalCrystals.QuotientBallCutoff

/-! Scale-invariant first De Giorgi lemma on a three-dimensional physical ball. -/
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Interior
open RealAnalysis.C2WeakGradient RealAnalysis.H1 CoulombSystems

private theorem scaled_step {R h t ν B a a' : ℝ}
    (hR : 0 < R) (hh : 0 < h) (ht : 0 < t) (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (htiny : 4096*B^3*ν^2 ≤ 1)
    (ha : a ≤ ν*R^3*t^6)
    (hs : (h*t/2)^6*a' ≤ (B*h^2/(R*t)^2*a)^3) :
    a' ≤ ν*R^3*(t/2)^6 := by
  have hp : 0 ≤ B*h^2/(R*t)^2 := by positivity
  have hright := (Odd.pow_le_pow (by decide : Odd 3)).mpr (mul_le_mul_of_nonneg_left ha hp)
  apply le_of_mul_le_mul_left (a := (h*t/2)^6) _ (by positivity)
  refine hs.trans (hright.trans ?_)
  field_simp [hR.ne',ht.ne']
  nlinarith only [mul_le_mul_of_nonneg_right htiny hν]

/-- On half the original physical radius, small superlevel volume implies an improved
essential upper bound. The sole threshold ν depends only on the ellipticity constants
and the universal three-dimensional cutoff and Sobolev constants. -/
theorem small_superlevel_upper {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ (c : Phys) {R k h K : ℝ} (U : Phys → ℝ) (D : Fin 3 → Phys → ℝ),
      0 < R → 0 < h → 0 ≤ K → K*R^2 ≤ ell*h →
      (∀ i, HasWeakPartialOn U (D i) (ball c R) i) → BallLevelEnergy c R U D ell Λ K →
      (∀ᵐ x ∂volume.restrict (ball c R), U x ≤ k+2*h) →
      volume.real (superlevel c R U k) ≤ ν*R^3 →
      ∀ᵐ x ∂volume.restrict (ball c (R/2)), U x ≤ k+h := by
  obtain ⟨S,hS,hSob⟩ := compact_h1_sobolev
  let Q := 8*Λ/ell+8
  let C := cutoffGradientConst
  let B := S*(64*Q*C^2+8)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC : 0 < C := cutoffGradientConst_pos
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let ν := 1/(4096*(1+B^3))
  have hden : 1 ≤ 4096*(1+B^3) := by nlinarith only [pow_nonneg hB 3]
  have hpν : 0 < ν := by dsimp [ν]; positivity
  have hν1 : ν ≤ 1 := (div_le_one (by positivity : 0 < 4096*(1+B^3))).mpr hden
  have hνt : 4096*B^3*ν^2 ≤ 1 := by
    have hP : 4096*B^3*ν ≤ 1 := by
      dsimp [ν]; rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith
    calc
      _ = (4096*B^3*ν)*ν := by ring
      _ ≤ 1*1 := mul_le_mul hP hν1 hpν.le (by norm_num)
      _ = _ := by norm_num
  refine ⟨ν,hpν,?_⟩
  intro c R k h K U D hR hh hK hKR hpart hEnergy hcap hsmall
  let t (n : ℕ) := (1/2:ℝ)^n
  let r (n : ℕ) := R*(1+t n)/2
  let l (n : ℕ) := k+h*(1-t n)
  let a (n : ℕ) := volume.real (superlevel c (r n) U (l n))
  have ht (n : ℕ) : 0 < t n := pow_pos (by norm_num) _
  have ht1 (n : ℕ) : t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htn (n : ℕ) : t (n+1) = t n/2 := by simp [t,pow_succ,div_eq_mul_inv,mul_comm]
  have hrR (n : ℕ) : r n ≤ R := by dsimp [r]; nlinarith only [mul_le_mul_of_nonneg_left (ht1 n) hR.le]
  have hdiff (n : ℕ) : r n-r (n+1) = R*t n/4 := by simp only [r,htn]; ring
  have hlevel (n : ℕ) : l (n+1)-l n = h*t n/2 := by simp only [l,htn]; ring
  have bound (n : ℕ) : a n ≤ ν*R^3*(t n)^6 := by
    induction n with
    | zero => simpa [a,r,l,t,show (1+1:ℝ)=2 by norm_num] using hsmall
    | succ n ih =>
      have hδ : 0 < r n-r (n+1) := by rw [hdiff]; positivity [ht n]
      have hδl : 0 < l (n+1)-l n := by rw [hlevel]; positivity [ht n]
      have hinner : 0 < r (n+1) := by dsimp [r]; positivity [ht (n+1)]
      obtain ⟨hq,hq01,hq1,_,hqG⟩ := radialCutoff_spec c hinner (sub_pos.mp hδ)
      have hcsub : ∀ᵐ x ∂volume.restrict (ball c (r n)), U x ≤ l n+2*h := by
        apply (ae_restrict_iff' measurableSet_ball).mpr
        filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hcap] with x hx
        intro hxr
        have hu := hx (ball_subset_ball (hrR n) hxr)
        dsimp [l]
        nlinarith only [hu,mul_nonneg hh.le (sub_nonneg.mpr (ht1 n))]
      have hs := level_step hpart hEnergy hell hΛ hK (sub_pos.mp hδ).le (hrR n)
        (by positivity : 0 ≤ 2*h) (sub_pos.mp hδl) hcsub hq hq01
        (fun x hx => hq1 x (ball_subset_closedBall hx)) (div_nonneg hC.le hδ.le) hqG hS.le hSob
      rw [hlevel,hdiff] at hs
      rw [htn]
      apply scaled_step hR hh (ht n) hpν.le hB hνt ih
      refine hs.trans ((Odd.pow_le_pow (by decide : Odd 3)).mpr ?_)
      change S*(Q*(2*h)^2*(C/(R*t n/4))^2 + 4*K/ell*(2*h)) * a n ≤ B*h^2/(R*t n)^2*a n
      apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
      have hsK : K*(R*t n)^2 ≤ ell*h := by
        have hrt : R*t n ≤ R := (mul_le_mul_of_nonneg_left (ht1 n) hR.le).trans_eq (mul_one R)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hR.le (ht n).le) hrt _) hK).trans hKR
      have hbnd : 4*K/ell*(2*h) ≤ 8*h^2/(R*t n)^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos (mul_pos hR (ht n)))).mpr
        field_simp [hell.ne']
        nlinarith only [hsK]
      calc
        _ ≤ S*(Q*(2*h)^2*(C/(R*t n/4))^2 + 8*h^2/(R*t n)^2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hbnd) hS.le
        _ = _ := by dsimp [B]; ring
  let A := superlevel c (R/2) U (k+h)
  have hA (n : ℕ) : volume.real A ≤ a n := by
    apply measureReal_mono _ (superlevel_finite ..).ne
    intro x hx
    refine ⟨ball_subset_ball (by dsimp [r]; nlinarith only [mul_nonneg hR.le (ht n).le]) hx.1,?_⟩
    have hln : l n ≤ k+h := by dsimp [l]; nlinarith only [mul_nonneg hh.le (ht n).le]
    exact hln.trans_lt hx.2
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)).pow 6
  have hz : volume.real A ≤ 0 := by
    have htend : Tendsto (fun n => ν*R^3*(t n)^6) atTop (𝓝 0) := by
      simpa only [t,zero_pow (by decide : 6≠0),mul_zero] using hlim.const_mul (ν*R^3)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n => (hA n).trans (bound n)
  have hnull := (measureReal_eq_zero_iff (superlevel_finite ..).ne).mp (le_antisymm hz measureReal_nonneg)
  apply (ae_restrict_iff' measurableSet_ball).mpr
  have hae := compl_mem_ae_iff.mpr hnull
  filter_upwards [hae] with x hx hxr
  exact le_of_not_gt fun hs => hx (show x ∈ A from ⟨hxr,hs⟩)

end ThermalCrystals.Interior
