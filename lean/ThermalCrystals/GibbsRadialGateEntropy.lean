import ThermalCrystals.GibbsRadialGateSector
import ThermalCrystals.GibbsTrialPartition

/-! # Countable entropy comparison for individual spectral tests of the gated Gibbs state -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

private theorem entropy_subprob (a w : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (ht : ∑' n, a n ≤ 1) (hw : ∀ n, w n ∈ Icc (0:ℝ) 1) :
    Summable (fun n => a n*w n) ∧ Summable (fun n => a n*Real.negMulLog (w n)) ∧
      (∑' n, a n*Real.negMulLog (w n)) ≤ Real.negMulLog (∑' n, a n*w n) := by
  have mass : Summable (fun n => a n*w n) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (ha n) (hw n).1) (fun n => mul_le_of_le_one_right (ha n) (hw n).2) hs
  have ent : Summable (fun n => a n*Real.negMulLog (w n)) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (ha n) (Real.negMulLog_nonneg (hw n).1 (hw n).2))
    (fun n => mul_le_of_le_one_right (ha n) ((Real.negMulLog_le_one_sub_self (hw n).1).trans
      (sub_le_self _ (hw n).1))) hs
  refine ⟨mass,ent,le_of_tendsto_of_tendsto' ent.hasSum (Real.continuous_negMulLog.continuousAt.tendsto.comp mass.hasSum) ?_⟩
  intro J
  have cap := (hs.sum_le_tsum J fun n _ => ha n).trans ht
  have hj := Real.concaveOn_negMulLog.map_add_sum_le (t:=J) (w:=a) (v:=1-∑ n ∈ J, a n)
    (p:=w) (q:=0) (fun n _ => ha n) (by ring) (fun n _ => (hw n).1) (sub_nonneg.2 cap) (Set.self_mem_Ici (a:=(0:ℝ)))
  simpa only [Function.comp_apply,smul_eq_mul,Real.negMulLog_zero,mul_zero,zero_add] using! hj

/-- Against every unit vector, even outside the initial sector, Jensen's inequality
compares the actual gated diagonal entropy with the original Gibbs eigenvalue entropies.
The normalization at a successful gate gives the exact log-success term. -/
theorem GibbsCell.radialGate_entropy_test (B : GibbsCell M β l hl)
    (g : SectorConfig (M.q*l^3) → ℝ) (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1)
    (hp : (B.radialGateLaw g) univ ≠ 0)
    (f : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) (hf : ‖f‖ = 1) :
    let w := canonicalGibbs B.levels
    let p := ((B.radialGateLaw g) univ).toReal
    let a := fun n => ‖inner ℂ (B.radialGatedKet g hm hg n) f‖^2
    let s := ∑' n, a n*w n
    Summable (fun n => a n*w n) ∧ Summable (fun n => a n*Real.negMulLog (w n)) ∧
      (∑' n, a n*Real.negMulLog (w n))/p + (s/p)*Real.log p ≤ Real.negMulLog (s/p) := by
  intro w p a s
  let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  have integr : MemLp (fun x => (g x:ℂ)*f x) 2 μ := by
    apply (Lp.memLp f).mono ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _))
    filter_upwards with x
    change ‖(g x:ℂ)*f x‖ ≤ ‖f x‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg x)
  let v := integr.toLp _
  have hv : ‖v‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [integr.coeFn_toLp] with x hx
    change ‖v x‖ ≤ _
    rw [show v x = (g x:ℂ)*f x from hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg x)
  have dual (n) : inner ℂ (B.radialGatedKet g hm hg n) f = inner ℂ (B.ψ n) v := by
    simp only [L2.inner_def]
    apply integral_congr_ae
    have coeff : ⇑(B.radialGatedKet g hm hg n) =ᵐ[μ] fun x => (g x:ℂ)*B.ψ n x := MemLp.coeFn_toLp _
    filter_upwards [coeff,integr.coeFn_toLp] with x hx hy
    simp only [hx,show v x=(g x:ℂ)*f x from hy,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    ring
  have eqn : a = fun n => ‖inner ℂ (B.ψ n) v‖^2 := funext fun n => by dsimp [a]; rw [dual]
  have hs : Summable a := eqn ▸ B.ortho.inner_products_summable v
  have cap : ∑' n, a n ≤ 1 := by
    rw [eqn]
    exact (B.ortho.tsum_inner_products_le v).trans (by simpa [hf] using pow_le_pow_left₀ (norm_nonneg _) hv 2)
  have hw (n) : w n ∈ Icc (0:ℝ) 1 := by
    refine ⟨(canonicalGibbs_pos B.levels n).le,?_⟩
    rw [← canonicalGibbs_sum_one B.levels]
    exact (canonicalGibbs_summable B.levels).le_tsum n fun i _ => (canonicalGibbs_pos B.levels i).le
  obtain ⟨mass,ent,jensen⟩ := entropy_subprob a w (fun _ => sq_nonneg _) hs cap hw
  have pp : 0 < p := ENNReal.toReal_pos hp ((B.radialGateLaw_le hg univ).trans_lt (measure_lt_top _ _)).ne
  refine ⟨mass,ent,?_⟩
  have scale : Real.negMulLog (s/p) = Real.negMulLog s / p + (s/p)*Real.log p := by
    rw [div_eq_mul_inv,Real.negMulLog_mul]
    simp only [Real.negMulLog_def,Real.log_inv,div_eq_mul_inv]
    ring
  rw [scale]
  exact add_le_add (div_le_div_of_nonneg_right jensen pp.le) le_rfl

/-- In every complete measurement basis the entropy of the normalized selected state
is bounded below by its weighted input entropy plus log success. Extended sums allow
arbitrary countable spectra without an a priori entropy or mean-energy hypothesis. -/
theorem GibbsCell.radialGate_entropy_basis {ι : Type*} (B : GibbsCell M β l hl)
    (g : SectorConfig (M.q*l^3) → ℝ) (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1)
    (hp : (B.radialGateLaw g) univ ≠ 0)
    (e : HilbertBasis ι ℂ (SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))) :
    let v := B.radialGatedKet g hm hg
    let w := canonicalGibbs B.levels
    let p := ((B.radialGateLaw g) univ).toReal
    let q := fun j => (∑' n, ‖inner ℂ (v n) (e j)‖^2*w n)/p
    (∑' j, ENNReal.ofReal (q j)) = 1 ∧
      (∑' n, ENNReal.ofReal (Real.negMulLog (w n)/p*‖v n‖^2)) ≤
        (∑' j, ENNReal.ofReal (Real.negMulLog (q j))) + ENNReal.ofReal (-Real.log p) := by
  intro v w p q
  let a := fun n j => ‖inner ℂ (v n) (e j)‖^2
  have row (n) : HasSum (a n) (‖v n‖^2) := by
    have h := Complex.reCLM.hasSum (e.hasSum_inner_mul_inner (v n) (v n))
    convert h using 1
    · funext j
      simp only [Complex.reCLM_apply,a]
      rw [← inner_conj_symm (𝕜:=ℂ) (e j) (v n),Complex.mul_conj]
      simp [Complex.normSq_eq_norm_sq,← Complex.ofReal_pow]
    · simp [Complex.reCLM_apply,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
  have pp : 0 < p := ENNReal.toReal_pos hp ((B.radialGateLaw_le hg univ).trans_lt (measure_lt_top _ _)).ne
  have pmax : p ≤ 1 := by
    simpa only [p,measure_univ,ENNReal.toReal_one] using
      ENNReal.toReal_mono (measure_ne_top _ _) (B.radialGateLaw_le hg univ)
  have ww n := (canonicalGibbs_pos B.levels n).le
  have wmax (n) : w n ≤ 1 := by
    rw [← canonicalGibbs_sum_one B.levels]
    exact (canonicalGibbs_summable B.levels).le_tsum n fun i _ => ww i
  have hh n := Real.negMulLog_nonneg (ww n) (wmax n)
  have tests (j) := B.radialGate_entropy_test g hm hg hp (e j) (e.orthonormal.norm_eq_one j)
  have swap (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
      (hc : ∀ j, Summable fun n => a n j*t n) :
      (∑' j, ENNReal.ofReal ((∑' n, a n j*t n)/p)) =
        ∑' n, ENNReal.ofReal (t n/p*‖v n‖^2) := by
    calc
      _ = ∑' j, ∑' n, ENNReal.ofReal (a n j*t n/p) := by
        apply tsum_congr
        intro j
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (mul_nonneg (sq_nonneg _) (ht n)) pp.le)
          ((hc j).div_const p),tsum_div_const]
      _ = ∑' n, ∑' j, ENNReal.ofReal (a n j*t n/p) := tsum_comm
      _ = _ := by
        apply tsum_congr
        intro n
        have series := ((row n).mul_right (t n)).div_const p
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => div_nonneg (mul_nonneg (sq_nonneg _) (ht n)) pp.le)
          series.summable,series.tsum_eq]
        congr 1
        ring
  have tr := B.radialKetTrace g hm hg hp
  have norm : (∑' j, ENNReal.ofReal (q j)) = 1 := by
    rw [show (∑' j, ENNReal.ofReal (q j)) = _ from swap w ww (fun j => (tests j).1)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (div_nonneg (ww n) pp.le) (sq_nonneg _))
      tr.summable,tr.tsum_eq,ENNReal.ofReal_one]
  refine ⟨norm,?_⟩
  have qpos (j) : 0 ≤ q j := div_nonneg (tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (ww n)) pp.le
  have qle (j) : q j ≤ 1 := by
    have hj := le_tsum (fun k => ENNReal.ofReal (q k)) j
    rw [norm,← ENNReal.ofReal_one] at hj
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hj
  let L := -Real.log p
  have hL : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos pp.le pmax)
  rw [← swap (fun n => Real.negMulLog (w n)) hh (fun j => (tests j).2.1)]
  calc
    _ ≤ ∑' j, (ENNReal.ofReal (Real.negMulLog (q j)) + ENNReal.ofReal (q j) * ENNReal.ofReal L) := by
      apply tsum_le_tsum
      intro j
      change ENNReal.ofReal ((∑' n, a n j*Real.negMulLog (w n))/p) ≤
        ENNReal.ofReal (Real.negMulLog (q j)) + ENNReal.ofReal (q j)*ENNReal.ofReal L
      rw [← ENNReal.ofReal_mul (qpos j),← ENNReal.ofReal_add (Real.negMulLog_nonneg (qpos j) (qle j))
        (mul_nonneg (qpos j) hL)]
      apply ENNReal.ofReal_le_ofReal
      have test := (tests j).2.2
      change (∑' n, a n j*Real.negMulLog (w n))/p + q j*Real.log p ≤ Real.negMulLog (q j) at test
      dsimp only [L]
      linarith
    _ = _ := by rw [tsum_add,ENNReal.tsum_mul_right,norm,one_mul]

end ThermalCrystals.PhysicalBoundary
