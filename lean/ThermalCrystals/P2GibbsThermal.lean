import ThermalCrystals.GridFourierOccupations
import ThermalCrystals.GridPotentialComparison
import ThermalCrystals.Uniqueness.Tails
import ThermalCrystals.SubcriticalFormDomain

/-! Thermal admissibility at the actual quasi-momentum, using semiboundedness at
twice the applied potential and the spectral energy moment from the heat trace. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ThermalCrystals.P2Gibbs
open GridMinimizer Uniqueness FDSpectralTail

/-- On every reduced fibre a fixed L² scalar potential and positive temperature
give both summable spin occupations and finite physical kinetic energy. -/
theorem fd_admissible {L : Lattice} {β : ℝ} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hβ : 0 < β) (μ : ℝ) (hv : MemLp v 2 μcell) (hκ : κ ∈ BZ) (E : Eigenbasis L v κ) :
    ∃ hs : Summable (fun i => fd β μ (E.ε i)), (Passage.fdMatrix β μ E hs).FiniteKinetic L κ := by
  let w (x : Cell) := 2*v x
  have hw : MemLp w 2 μcell := hv.const_mul _
  obtain ⟨C,hC⟩ := fixed_l2_semibounded L hw
  have hb (i) : (1/2:ℝ)*(kinForm L κ (E.φ i) (E.φ i)).re ≤ E.ε i + |C| := by
    have hd := (formDom_iff_memH1_of_memLp_two hw).2 (E.eigen i).1.1
    have hh := hC κ hκ _ hd
    have h := (E.eigen i).2 _ (E.eigen i).1
    rw [E.orthonormal,ite_eq_left rfl,mul_one] at h
    have he := congrArg Complex.re h
    rw [(form_self_re L v κ hv.aestronglyMeasurable (E.eigen i).1).2, Complex.ofReal_re] at he
    rw [E.orthonormal,ite_eq_left rfl,Complex.one_re,mul_one,
      (form_self_re L w κ hw.aestronglyMeasurable hd).2] at hh
    simp only [w,mul_assoc,integral_const_mul] at hh
    linarith [le_abs_self C, abs_nonneg C]
  have heat (t : ℝ) (ht : 0 < t) : Summable fun i => Real.exp (-(t*E.ε i)) := by
    obtain ⟨_,h⟩ := heat_trace_uniform L ht (show 0 < (1/2:ℝ) by norm_num) |C|
    simpa only [neg_mul] using (h hκ E hb).1
  have lo (i) : -|C| ≤ E.ε i := by
    linarith [hb i,(kinForm_self_nonneg L κ (E.eigen i).1.1).2]
  obtain ⟨hs,he,_,_⟩ := fd_spectral_summability E.ε hβ μ |C| (abs_nonneg _) lo heat
  refine ⟨hs,(BottomLower.fdMatrix_kinetic_of_form E hs ?_).choose⟩
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (fd_pos _ _ _).le
    (kinForm_self_nonneg L κ (E.eigen i).1.1).2) _ ((he.add (hs.mul_left |C|)).mul_left 2)
  intro i
  nlinarith only [mul_le_mul_of_nonneg_right (hb i) (fd_pos β μ (E.ε i)).le]

end ThermalCrystals.P2Gibbs
