import ThermalCrystals.ContinuumTargetGammaEnergy

/-! An integrable majorant uniform over all represented H² targets and
all inverse temperatures above b. The estimate needs no measurable choice
of eigenvectors or even measurability of the unordered second trace. -/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget

theorem exact_target_square_trace (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∃ C ≥ (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v d l : Cell → ℝ}, MemLp v 2 μcell →
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ B : BlochFDRep L β 0 v d, ∃ G : (Fin 3 → ℝ) → ℝ,
      IntegrableOn G BZ ∧ (∫ k in BZ, G k) ≤ C ∧ ∀ k ∈ BZ,
      Summable (fun n => fd β 0 ((B.E k).ε n)*((B.E k).ε n)^2) ∧
      (∑' n, fd β 0 ((B.E k).ε n)*((B.E k).ε n)^2) ≤ G k := by
  obtain ⟨A,hA,ground⟩ := exact_target_gamma_lower L (M:=M) (K:=K) hb hm
  obtain ⟨P,hP,budget⟩ := exact_target_energy_budget L (M:=M) (K:=K) hb hm
  obtain ⟨D,hD,pos⟩ := positive_trace_le_mass_kinetic L 2
  let N := L.vol * |M|
  have hN : 0 ≤ N := mul_nonneg (vol_pos L).le (abs_nonneg _)
  let H := D/b^2
  have hH : 0 ≤ H := div_nonneg hD (sq_nonneg _)
  refine ⟨H*(1+N+P)+A^2*N,by positivity,fun {β} hbβ {v d l} hv hl hbox hK B => ?_⟩
  obtain ⟨i,_,lo,_,_,_,_,diam,_⟩ := ground hbβ hv hl hbox hK B
  obtain ⟨iT,kb,_,_⟩ := budget hbβ hv hl hbox hK B
  let ν := volume.restrict BZ
  let : IsProbabilityMeasure ν := ⟨by simp [ν,volume_BZ]⟩
  let tr k := ∑' n, fd β 0 ((B.E k).ε n)
  let T k := kineticTrace β 0 (B.E k)
  let G k := H*(1+tr k+T k)+A^2*tr k
  have itr : Integrable tr ν := integrable_zone_trace B
  have iT' : Integrable T ν := iT
  have it' : Integrable (fun k => 1+tr k) ν := (integrable_const (1:ℝ)).add itr
  have hT : Integrable (fun k => H*(1+tr k+T k)) ν := (it'.add iT').const_mul H
  have iA : Integrable (fun k => A^2*tr k) ν := itr.const_mul _
  refine ⟨G,hT.add iA,?_,fun k hk => ?_⟩
  · have mtr : (∫ k, tr k ∂ν) ≤ N := by
      rw [show (∫ k, tr k ∂ν) = _ from (mass_eq_zone_trace B).symm,cellMeasure,integral_smul_measure,
        ENNReal.toReal_ofReal (vol_pos L).le,smul_eq_mul]
      have h := integral_mono hl.1 (integrable_const |M|) (fun x => (hbox x).2.trans (le_abs_self M))
      simpa only [integral_const,probReal_univ,one_smul,N] using mul_le_mul_of_nonneg_left h (vol_pos L).le
    change (∫ k, H*(1+tr k+T k)+A^2*tr k ∂ν) ≤ _
    rw [integral_add hT iA,integral_const_mul,integral_const_mul,integral_add it' iT',
      integral_add (integrable_const (1:ℝ)) itr,integral_const,probReal_univ,one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right mtr 1) kb) hH)
      (mul_le_mul_of_nonneg_left mtr (sq_nonneg _))
  · let E := B.E k
    let w n := fd β 0 (E.ε n)
    have hw n : 0 ≤ w n := (fd_pos ..).le
    obtain ⟨sm,pm⟩ := pos (hb.trans_le hbβ) hv hk E
    have st : Summable w := (Uniqueness.GibbsFormBounds.of_memLp_two hv).occupation hk E (hb.trans_le hbβ) 0 |>.1
    have dom n : w n*(E.ε n)^2 ≤ w n*(max (E.ε n) 0)^2 + A^2*w n := by
      have hn := lo.trans (diam k hk n)
      by_cases hp : 0 ≤ E.ε n
      · rw [max_eq_left hp]; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hw n))
      · have ha : |E.ε n| ≤ A := abs_le.mpr ⟨hn,(le_of_not_ge hp).trans hA⟩
        have hs : (E.ε n)^2 ≤ A^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
        rw [max_eq_right (le_of_not_ge hp),zero_pow (by decide : 2≠0),mul_zero,zero_add,mul_comm (A^2)]
        exact mul_le_mul_of_nonneg_left hs (hw n)
    have sj := sm.add (st.mul_left (A^2))
    have sf := Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (sq_nonneg _)) dom sj
    refine ⟨sf,(sf.tsum_le_tsum dom sj).trans ?_⟩
    rw [sm.tsum_add (st.mul_left _),st.tsum_mul_left]
    have htr : 0 ≤ tr k := tsum_nonneg hw
    have ht : 0 ≤ T k := ENNReal.toReal_nonneg
    exact add_le_add_left (pm.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hD (sq_pos_of_pos hb) (pow_le_pow_left₀ hb.le hbβ 2))
      (show 0 ≤ 1+tr k+T k by positivity))) _

end ThermalCrystals.ContinuumTarget
