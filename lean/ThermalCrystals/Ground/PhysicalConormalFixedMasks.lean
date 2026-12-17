import ThermalCrystals.Ground.PhysicalConormalDepthScales

/-! # An exterior electron core preserved at every conormal depth -/

noncomputable section
open scoped ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic

private def thresholdLo (j : ℕ) : ℝ := 1/2-conormalDepthRadius (1/4) j

private theorem thresholdLo_strict : StrictMono thresholdLo := by
  apply strictMono_nat_of_lt_succ
  intro i
  have pos := conormalDepthRadius_pos (r:=1/4) (by norm_num) i
  change 1/2-conormalDepthRadius (1/4) i < 1/2-conormalDepthRadius (1/4) i/4
  linarith

private theorem thresholdLo_nonneg (j : ℕ) : 0≤thresholdLo j := by
  exact (show 0≤thresholdLo 0 by norm_num [thresholdLo,conormalDepthRadius]).trans (thresholdLo_strict.monotone (Nat.zero_le j))

private def thresholdMask (j : ℕ) (s : ℝ) : ℝ := Real.smoothTransition ((s-thresholdLo j)/(thresholdLo (j+1)-thresholdLo j))

private theorem threshold_smooth (j : ℕ) : ContDiff ℝ ∞ (thresholdMask j) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem threshold_off (j : ℕ) {s : ℝ} (low : s≤thresholdLo j) : thresholdMask j s=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr low)
    (sub_nonneg.mpr (thresholdLo_strict (Nat.lt_succ_self _)).le))

private theorem threshold_on (j : ℕ) {s : ℝ} (high : thresholdLo (j+1) ≤ s) : thresholdMask j s=1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr (thresholdLo_strict (Nat.lt_succ_self _)))).mpr (by linarith))

private def scalarMask {n : ℕ} (g : Rep n) (j : ℕ) : Rep n :=
  ⟨fun q => thresholdMask j (g q),(threshold_smooth j).continuous.comp g.continuous⟩

private def scalarMaskFirst {S : Lattice} {n : ℕ} {g : Rep n} (G : FirstDerivatives S g) (j : ℕ) :
    FirstDerivatives S (scalarMask g j) where
  d i k := ⟨fun q => deriv (thresholdMask j) (g q)*G.d i k q,
    (((threshold_smooth j).continuous_deriv (by simp)).comp g.continuous).mul (G.d i k).continuous⟩
  first i k q t := ((threshold_smooth j).differentiable (by simp) _).hasDerivAt.comp t (G.first i k q t)

/-- The first crop is the actual doubled exterior mask. All remaining cutoffs
act on the same fourfold mask, with strictly nested smooth scalar transitions. -/
def conormalFixedMask (n : ℕ) (X Y : Cell) (δ : ℝ) : ℕ → Rep n
  | 0 => twoHoleSmoothRep n X Y (2*δ)
  | j+1 => scalarMask (twoHoleSmoothRep n X Y (2*(2*δ))) j

def conormalFixedMaskFirst (S : Lattice) (n : ℕ) (X Y : Cell) (δ : ℝ) :
    ∀ j, FirstDerivatives S (conormalFixedMask n X Y δ j)
  | 0 => twoHoleSmoothFirstDerivatives S n X Y (2*δ)
  | j+1 => scalarMaskFirst (twoHoleSmoothFirstDerivatives S n X Y (2*(2*δ))) j

theorem conormalFixedMask_perm (n : ℕ) (X Y : Cell) (δ : ℝ) (j : ℕ) (π : Equiv.Perm (Fin n)) (q : SectorConfig n) :
    conormalFixedMask n X Y δ j (q ∘ π)=conormalFixedMask n X Y δ j q := by
  cases j with
  | zero => exact twoHoleSmoothRep_perm n X Y _ π q
  | succ j => exact congrArg (thresholdMask j) (twoHoleSmoothRep_perm n X Y _ π q)

private theorem keep_scalar {a v : ℝ} (keep : a*v=v) (j : ℕ) : a*thresholdMask j v=thresholdMask j v := by
  by_cases h : v=0
  · rw [h,threshold_off j (thresholdLo_nonneg j),mul_zero]
  · have one : a=1 := (mul_right_cancel₀ h) (keep.trans (one_mul v).symm)
    rw [one,one_mul]

/-- Nested spectator multiplier identity, uniformly for every pair of depths. -/
theorem conormalFixedMask_nested (n : ℕ) (X Y : Cell) {δ : ℝ} (hδ : 0<δ) {i j : ℕ} (less : i<j) (q : SectorConfig n) :
    conormalFixedMask n X Y δ i q*conormalFixedMask n X Y δ j q=conormalFixedMask n X Y δ j q := by
  cases j with
  | zero => omega
  | succ k =>
    cases i with
    | zero => exact keep_scalar (smoothMask_inner_plateau n X Y (show 0<2*δ by positivity) q) k
    | succ i =>
      let v := twoHoleSmoothRep n X Y (2*(2*δ)) q
      change thresholdMask i v*thresholdMask k v=thresholdMask k v
      by_cases h : v≤thresholdLo k
      · rw [threshold_off k h,mul_zero]
      · have lt : i+1≤k := by omega
        rw [threshold_on i ((thresholdLo_strict.monotone lt).trans (le_of_not_ge h)),one_mul]

/-- The original exterior cutoff fixes every one of the fixed-core tests. -/
theorem conormalFixedMask_original (n : ℕ) (X Y : Cell) {δ : ℝ} (hδ : 0<δ) (j : ℕ) (q : SectorConfig n) :
    twoHoleSmoothRep n X Y δ q*conormalFixedMask n X Y δ j q=conormalFixedMask n X Y δ j q := by
  cases j with
  | zero => exact smoothMask_inner_plateau n X Y hδ q
  | succ j => exact keep_scalar (conormalDepthWidth_plateau n X Y hδ (show 0<2 by decide) q) j

/-- All cutoffs equal one on the support of the same eightfold exterior gate.
The common probe stays fixed as the conormal depth grows. -/
theorem conormalFixedMask_core (n : ℕ) (X Y : Cell) {δ : ℝ} (hδ : 0<δ) (j : ℕ) (q : SectorConfig n) :
    conormalFixedMask n X Y δ j q*twoHoleSmoothRep n X Y (2*(2*(2*δ))) q=twoHoleSmoothRep n X Y (2*(2*(2*δ))) q := by
  cases j with
  | zero => exact conormalDepthWidth_plateau n X Y hδ (show 1<3 by decide) q
  | succ j =>
    let g := twoHoleSmoothRep n X Y (2*(2*δ)) q
    let h := twoHoleSmoothRep n X Y (2*(2*(2*δ))) q
    change thresholdMask j g*h=h
    by_cases off : h=0
    · rw [off,mul_zero]
    · have fix : g*h=h := smoothMask_inner_plateau n X Y (show 0<2*(2*δ) by positivity) q
      have eq : g=1 := (mul_right_cancel₀ off) (fix.trans (one_mul h).symm)
      have pos := conormalDepthRadius_pos (r:=1/4) (by norm_num) (j+1)
      have lo : thresholdLo (j+1)≤1 := by unfold thresholdLo; linarith
      rw [eq,threshold_on j lo,one_mul]

end ThermalCrystals.Ground.GroundCell
