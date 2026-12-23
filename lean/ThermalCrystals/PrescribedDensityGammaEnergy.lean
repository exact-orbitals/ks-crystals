module

public import ThermalCrystals.PrescribedDensityRepresentedEnergy
public import ThermalCrystals.PrescribedDensityPositiveTrace
public import ThermalCrystals.PrescribedDensityGround
public import ThermalCrystals.PrescribedDensityTrace
public import ThermalCrystals.FermiDirac

/-! The eigenvalues at every momentum are bounded below, uniformly for `β ≥ b > 0`, when the
represented density stays in a bounded set of positive `H²` functions. -/

open MeasureTheory Filter Set
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity
open Uniqueness

private theorem bottom_cost {a : ℕ → ℝ} {β u : ℝ} (hβ : 0 < β) (hu : u ≤ 0)
    {p : ℕ} (hp : a p ≤ u)
    (hs : Summable fun i => fd β 0 (a i)*a i)
    (ht : Summable fun i => fd β 0 (a i)*max (a i) 0) :
    -u + (∑' i, fd β 0 (a i)*a i) ≤ ∑' i, fd β 0 (a i)*max (a i) 0 := by
  let n := fun i => fd β 0 (a i)*max (a i) 0 - fd β 0 (a i)*a i
  have non (i) : 0 ≤ n i := sub_nonneg.mpr <|
    mul_le_mul_of_nonneg_left (le_max_left _ _) (fd_pos _ _ _).le
  have s : Summable n := ht.sub hs
  have lp : -u ≤ n p := by
    have hf := fd_ge_one_of_nonpos hβ (hp.trans hu)
    dsimp [n]
    rw [max_eq_right (hp.trans hu),mul_zero,zero_sub]
    nlinarith only [hp, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hf) (hp.trans hu)]
  have h := lp.trans (s.le_tsum p (fun i _ => non i))
  change -u ≤ ∑' i, (fd β 0 (a i)*max (a i) 0 - fd β 0 (a i)*a i) at h
  rw [ht.tsum_sub hs] at h
  linarith only [h]

/-- For every representation of a density between `m` and `M` with `‖Δd‖₂ ≤ K`, all eigenvalues
in the zone are at least `-A`, with one `A` for all `β ≥ b > 0`. -/
theorem represented_eigenvalue_lower (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∃ A ≥ (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v d l : Cell → ℝ}, MemLp v 2 μcell →
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ B : BlochFDRep L β 0 v d, ∀ k ∈ BZ, ∀ n, -A ≤ (B.E k).ε n := by
  obtain ⟨C,hC,energyBound⟩ := represented_energy_bound L (M:=M) (K:=K) hb hm
  obtain ⟨D,hD,pos⟩ := positive_trace_le_mass_kinetic L 1
  let U := 16 * Real.pi^2 * (∑ j : Fin 3, ∑ i : Fin 3, |L.A⁻¹ i j|^2)
  let H := D/b
  have hH : 0 ≤ H := div_nonneg hD hb.le
  let N := |M| * L.vol
  have hN : 0 ≤ N := mul_nonneg (abs_nonneg _) (vol_pos L).le
  have hU : 0 ≤ U := by dsimp [U]; positivity
  refine ⟨U + C + H*(1+N+C),by positivity,fun {β} hbβ {v d l} hv hl hbox hK B => ?_⟩
  have hβ := hb.trans_le hbβ
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ,Set.mem_pi]
  have V := GibbsFormBounds.of_memLp_two (L:=L) hv
  obtain ⟨c,_,lower⟩ := V.lower
  obtain ⟨i,hmin⟩ := GammaGround.eigenbasis_has_bottom (B.E 0) hβ (V.occupation h0 (B.E 0) hβ 0).1
  have comparison {k} (hk : k ∈ BZ) := GammaGround.zero_momentum_comparison (B.E 0) (B.E k) hk hβ
    (V.occupation hk (B.E k) hβ 0).1 hv.aestronglyMeasurable lower hmin
  let e := (B.E 0).ε i
  refine fun k hk n => le_trans ?_ ((comparison hk).1 n)
  change -(U + C + H*(1+N+C)) ≤ e
  by_cases low : e+U ≤ 0
  · let ν := volume.restrict BZ
    let : IsProbabilityMeasure ν := ⟨by simp [ν,volume_BZ]⟩
    let tr := fun k => ∑' n, fd β 0 ((B.E k).ε n)
    let T := fun k => kineticTrace β 0 (B.E k)
    let s := fun k => ∑' n, fd β 0 ((B.E k).ε n)*(B.E k).ε n
    obtain ⟨iT,kb,sb⟩ := energyBound hbβ hv hl hbox hK B
    have itr : Integrable tr ν := integrable_zone_trace B
    have htop : MemLp d ∞ μcell := memLp_top_of_bound hl.1.aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hm.trans_le (hbox x).1).le]; exact (hbox x).2)
    have iS : Integrable s ν := (integrated_signed_moment hβ hv htop B iT).1
    have major : ∀ᵐ k ∂ν, -(e+U) + s k ≤ H*(1+tr k+T k) := by
      filter_upwards [ae_restrict_mem measurableSet_BZ] with k hk
      let E := B.E k
      obtain ⟨ht,pt⟩ := pos hβ hv hk E
      simp only [pow_one] at ht pt
      have hc : L.kin k 0 ≤ U := by simpa [U] using kin_le_weight_of_mem_BZ L hk 0
      obtain ⟨j,hj⟩ := (comparison hk).2
      have hs : Summable fun n => fd β 0 (E.ε n)*E.ε n := by
        simpa only [mul_comm] using (V.occupation hk E hβ 0).2.1
      have ht' : 0 ≤ T k := ENNReal.toReal_nonneg
      have hn' : 0 ≤ tr k := tsum_nonneg fun n => (fd_pos _ _ _).le
      exact (bottom_cost hβ low (hj.trans (add_le_add_right hc e)) hs ht).trans (pt.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hD hb hbβ) (by positivity)))
    have ai : Integrable (fun k => 1+tr k+T k) ν := ((integrable_const (1:ℝ)).add itr).add iT
    have Hs := integral_mono_ae ((integrable_const (-(e+U))).add iS) (ai.const_mul H) major
    change (∫ k, -(e+U) + s k ∂ν) ≤ ∫ k, H*(1+tr k+T k) ∂ν at Hs
    have iT' : Integrable T ν := iT
    have it' : Integrable (fun k => 1+tr k) ν := (integrable_const (1:ℝ)).add itr
    rw [integral_add (integrable_const _) iS, integral_const_mul,
      integral_add it' iT',integral_add (integrable_const (1:ℝ)) itr] at Hs
    simp only [integral_const,probReal_univ,one_smul] at Hs
    have mtr : (∫ k, tr k ∂ν) ≤ N := by
      rw [show (∫ k, tr k ∂ν) = _ from (mass_eq_zone_trace B).symm,cellMeasure,integral_smul_measure,
        ENNReal.toReal_ofReal (vol_pos L).le,smul_eq_mul]
      have h := integral_mono (htop.integrable (by norm_num)) (integrable_const |M|)
        (fun x => (hbox x).2.trans (le_abs_self M))
      simpa [N,mul_comm] using mul_le_mul_of_nonneg_left h (vol_pos L).le
    change -C ≤ ∫ k, s k ∂ν at sb
    change (∫ k, T k ∂ν) ≤ C at kb
    linarith only [Hs,sb,mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right mtr 1) kb) hH]
  · have hnonneg : 0 ≤ H*(1+N+C) := by positivity
    linarith only [low,hC,hnonneg]

end ThermalCrystals.PrescribedDensity
