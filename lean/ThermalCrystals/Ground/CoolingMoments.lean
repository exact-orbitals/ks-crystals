module

public import ThermalCrystals.PrescribedDensityGammaEnergy

/-!
# Moments of the thermal occupations, uniformly in the temperature

`cooling_moment_majorant`: let `n` be a density with `0 < m ≤ n ≤ M` and a bound on `Δn` in `L²`,
represented at inverse temperature `β ≥ b` and chemical potential zero. For every power `p` the
sums `Σ_n fd(ε_n) (1 + |ε_n|)^p` over the bands have an integrable majorant on the zone, whose
integral is bounded uniformly in `β` and `n`. The decay of the Fermi function controls the
positive energies, and the lower bound of the spectrum controls the negative ones.
-/

open MeasureTheory Filter Set
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open PrescribedDensity

/-- A bound of `(1 + |ε|)^p` by a constant and the positive part of `ε`, for `ε ≥ -A`. -/
theorem one_add_abs_pow_le {A ε : ℝ} (hA : 0 ≤ A) (hε : -A ≤ ε) (p : ℕ) :
    (1 + |ε|)^p ≤ ((1 + A)^p + 2^p) + 2^p * (max ε 0)^p := by
  by_cases h0 : 0 ≤ ε
  · rw [abs_of_nonneg h0, max_eq_left h0]
    have h1 : 0 ≤ (1 + A)^p := pow_nonneg (by linarith) p
    by_cases h : ε ≤ 1
    · have : (1 + ε)^p ≤ 2^p := pow_le_pow_left₀ (by linarith) (by linarith) p
      nlinarith [pow_nonneg h0 p, pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) p]
    · have : (1 + ε)^p ≤ (2 * ε)^p := pow_le_pow_left₀ (by linarith) (by linarith) p
      rw [mul_pow] at this
      nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) p]
  · have hn : ε < 0 := lt_of_not_ge h0
    rw [abs_of_neg hn, max_eq_right hn.le]
    have : (1 + -ε)^p ≤ (1 + A)^p := pow_le_pow_left₀ (by linarith) (by linarith) p
    nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) p, pow_nonneg (le_refl (0:ℝ)) p]

/-- For all densities with `m ≤ d ≤ M` and `Δd` bounded in `L²`, and all `β ≥ b`, the sums
`Σ_n fd(ε_n) (1 + |ε_n|)^p` over the bands of a representing potential have a majorant on the zone
whose integral is at most one constant `C`. -/
theorem cooling_moment_majorant (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) (p : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v d l : Cell → ℝ}, MemLp v 2 μcell →
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ B : BlochFDRep L β 0 v d, ∃ G : (Fin 3 → ℝ) → ℝ,
      IntegrableOn G BZ ∧ (∫ k in BZ, G k) ≤ C ∧ (∀ k, 0 ≤ G k) ∧ ∀ k ∈ BZ,
      Summable (fun n => fd β 0 ((B.E k).ε n) * (1 + |(B.E k).ε n|)^p) ∧
      (∑' n, fd β 0 ((B.E k).ε n) * (1 + |(B.E k).ε n|)^p) ≤ G k := by
  obtain ⟨A,hA,low⟩ := represented_eigenvalue_lower L (M:=M) (K:=K) hb hm
  obtain ⟨P,hP,budget⟩ := represented_energy_bound L (M:=M) (K:=K) hb hm
  obtain ⟨D,hD,pos⟩ := positive_trace_le_mass_kinetic L p
  let N := L.vol * |M|
  have hN : 0 ≤ N := mul_nonneg (vol_pos L).le (abs_nonneg _)
  let c := (1 + A)^p + 2^p
  have hc : 0 ≤ c := by positivity
  let H := 2^p * (D/b^p)
  have hH : 0 ≤ H := by positivity
  refine ⟨c*N + H*(1+N+P),by positivity,fun {β} hbβ {v d l} hv hl hbox hK B => ?_⟩
  obtain ⟨iT,kb,_⟩ := budget hbβ hv hl hbox hK B
  let ν := volume.restrict BZ
  let : IsProbabilityMeasure ν := ⟨by simp [ν,volume_BZ]⟩
  let tr k := ∑' n, fd β 0 ((B.E k).ε n)
  let T k := kineticTrace β 0 (B.E k)
  let G k := c*tr k + H*(1+tr k+T k)
  have htr0 k : 0 ≤ tr k := tsum_nonneg fun _ => (fd_pos ..).le
  have hT0 k : 0 ≤ T k := ENNReal.toReal_nonneg
  have itr : Integrable tr ν := integrable_zone_trace B
  have iT' : Integrable T ν := iT
  have it' : Integrable (fun k => 1+tr k) ν := (integrable_const (1:ℝ)).add itr
  have hT : Integrable (fun k => H*(1+tr k+T k)) ν := (it'.add iT').const_mul H
  have iA : Integrable (fun k => c*tr k) ν := itr.const_mul _
  refine ⟨G,iA.add hT,?_,fun k => by positivity [htr0 k, hT0 k],fun k hk => ?_⟩
  · have mtr : (∫ k, tr k ∂ν) ≤ N := by
      rw [show (∫ k, tr k ∂ν) = _ from (mass_eq_zone_trace B).symm,cellMeasure,integral_smul_measure,
        ENNReal.toReal_ofReal (vol_pos L).le,smul_eq_mul]
      have h := integral_mono hl.1 (integrable_const |M|) (fun x => (hbox x).2.trans (le_abs_self M))
      simpa only [integral_const,probReal_univ,one_smul,N] using mul_le_mul_of_nonneg_left h (vol_pos L).le
    change (∫ k, c*tr k + H*(1+tr k+T k) ∂ν) ≤ _
    rw [integral_add iA hT,integral_const_mul,integral_const_mul,integral_add it' iT',
      integral_add (integrable_const (1:ℝ)) itr,integral_const,probReal_univ,one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left mtr hc)
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right mtr 1) kb) hH)
  · let E := B.E k
    let w n := fd β 0 (E.ε n)
    have hw n : 0 ≤ w n := (fd_pos ..).le
    obtain ⟨sm,pm⟩ := pos (hb.trans_le hbβ) hv hk E
    have st : Summable w :=
      (Uniqueness.GibbsFormBounds.of_memLp_two hv).occupation hk E (hb.trans_le hbβ) 0 |>.1
    have dom n : w n*(1 + |E.ε n|)^p ≤ c * w n + 2^p * (w n*(max (E.ε n) 0)^p) := by
      have h := one_add_abs_pow_le hA (low hbβ hv hl hbox hK B k hk n) p
      have := mul_le_mul_of_nonneg_left h (hw n)
      dsimp only [c]; linarith
    have sj := (st.mul_left c).add (sm.mul_left (2^p))
    have sf := Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (by positivity)) dom sj
    refine ⟨sf,(sf.tsum_le_tsum dom sj).trans ?_⟩
    rw [(st.mul_left c).tsum_add (sm.mul_left _),st.tsum_mul_left,sm.tsum_mul_left]
    have hpb : D/β^p ≤ D/b^p :=
      div_le_div_of_nonneg_left hD (pow_pos hb p) (pow_le_pow_left₀ hb.le hbβ p)
    have h2 := mul_le_mul_of_nonneg_left (pm.trans (mul_le_mul_of_nonneg_right hpb
      (show 0 ≤ 1+tr k+T k by positivity [htr0 k, hT0 k]))) (show (0:ℝ) ≤ 2^p by positivity)
    change c * tr k + 2^p * _ ≤ c*tr k + H*(1+tr k+T k)
    dsimp only [H]
    linarith

end ThermalCrystals.Ground
