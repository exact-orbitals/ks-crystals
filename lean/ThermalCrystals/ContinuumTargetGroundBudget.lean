import ThermalCrystals.ContinuumTargetGammaEnergy

/-! The occupied mean energy also bounds the true Γ bottom from above,
using the physical mass of the represented target. -/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open Uniqueness

theorem exact_target_ground_energy (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∃ A ≥ (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v d l : Cell → ℝ}, MemLp v 2 μcell →
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ B : BlochFDRep L β 0 v d, ∃ (i : ℕ) (g : Cell → ℝ),
      |(B.E 0).ε i| ≤ A ∧ (∀ x, g x = ‖(B.E 0).φ i x‖) ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, (g x)^2 ∂μcell) = 1 ∧ IsWeakEigen L v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i) ∧
      (∀ k ∈ BZ, ∀ n, (B.E 0).ε i ≤ (B.E k).ε n) := by
  obtain ⟨A,hA,ground⟩ := exact_target_gamma_lower L (M:=M) (K:=K) hb hm
  obtain ⟨C,hC,budget⟩ := exact_target_energy_budget L (M:=M) (K:=K) hb hm
  let N := L.vol*m
  have hN : 0 < N := mul_pos (vol_pos L) hm
  refine ⟨max A (2*C/N),hA.trans (le_max_left _ _),fun {β} hbβ {v d l} hv hl hbox hK B => ?_⟩
  obtain ⟨i,g,lo,hg,hpos,hn,he,hd,_⟩ := ground hbβ hv hl hbox hK B
  let e := (B.E 0).ε i
  refine ⟨i,g,abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans lo,?_⟩,hg,hpos,hn,he,hd⟩
  apply le_max_of_le_right
  by_cases h : 0 ≤ e
  · obtain ⟨iT,kb,pb,_⟩ := budget hbβ hv hl hbox hK B
    have htop : MemLp d ∞ μcell := memLp_top_of_bound hl.1.aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hm.trans_le (hbox x).1).le]; exact (hbox x).2)
    obtain ⟨iS,idS⟩ := integrated_signed_moment (hb.trans_le hbβ) hv htop B iT
    have iTr := integrable_zone_trace B
    let s k := ∑' n, fd β 0 ((B.E k).ε n) * (B.E k).ε n
    let tr k := ∑' n, fd β 0 ((B.E k).ε n)
    have major : ∀ᵐ k ∂volume.restrict BZ, e*tr k ≤ s k := by
      filter_upwards [ae_restrict_mem measurableSet_BZ] with k hk
      have sums := (GibbsFormBounds.of_memLp_two hv).occupation hk (B.E k) (hb.trans_le hbβ) 0
      have si : Summable fun n => fd β 0 ((B.E k).ε n) * (B.E k).ε n := by
        simpa only [mul_comm] using sums.2.1
      rw [show tr k = _ from rfl, ← sums.1.tsum_mul_left e]
      exact (sums.1.mul_left e).tsum_le_tsum (fun n =>
        (mul_comm ..).le.trans (mul_le_mul_of_nonneg_left (hd k hk n) (fd_pos ..).le)) si
    have hw := integral_mono_ae (iTr.const_mul e) iS major
    change (∫ k in BZ, e*tr k) ≤ ∫ k in BZ, s k at hw
    rw [integral_const_mul,show (∫ k in BZ, tr k) = _ from (mass_eq_zone_trace B).symm,idS] at hw
    have mass : N ≤ ∫ x, d x ∂cellMeasure L := by
      rw [cellMeasure,integral_smul_measure,ENNReal.toReal_ofReal (vol_pos L).le,smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (vol_pos L).le
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono (integrable_const m) hl.1 (fun x => (hbox x).1)
    exact (le_div_iff₀ hN).mpr (by linarith only [mul_le_mul_of_nonneg_left mass h,hw,kb,(abs_le.mp pb).2])
  · exact (lt_of_not_ge h).le.trans (div_nonneg (by positivity) hN.le)

end ThermalCrystals.ContinuumTarget
