module

public import ThermalCrystals.Uniqueness.ZoneDensity

/-! The eigenfunctions of one potential lie in the form domain of another if the second is
integrable against the density of the first. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- If `|V|` is integrable against the density of a fibre, then every eigenfunction is in the form
domain of `V`, because all Fermi–Dirac occupations are positive. -/
theorem fibre_density_formDom {L : Lattice} {v V : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (hV : AEStronglyMeasurable V μcell)
    (hs : ∀ x, Summable fun i => fd β μ (E.ε i) * ‖E.φ i x‖ ^ 2)
    (hi : Integrable (fun x => |V x| * fibreDensity β μ E x) μcell) (i : ℕ) :
    FormDom V (E.φ i) := by
  refine ⟨(E.eigen i).1.1, ?_⟩
  have hm : AEStronglyMeasurable (fun x => fd β μ (E.ε i) * (|V x| * ‖E.φ i x‖ ^ 2)) μcell :=
    (hV.norm.mul ((E.memL2 i).aestronglyMeasurable.norm.pow 2)).const_mul _
  have ht : Integrable (fun x => fd β μ (E.ε i) * (|V x| * ‖E.φ i x‖ ^ 2)) μcell := by
    apply hi.mono' hm
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (fd_pos _ _ _).le (mul_nonneg (abs_nonneg _) (sq_nonneg _)))]
    have hh := (hs x).le_tsum i (fun j _ => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _))
    have ht := mul_le_mul_of_nonneg_left hh (abs_nonneg (V x))
    change _ ≤ |V x| * (∑' j, fd β μ (E.ε j) * ‖E.φ j x‖ ^ 2)
    nlinarith
  have hd := ht.div_const (fd β μ (E.ε i))
  convert hd using 1
  funext x
  exact (mul_div_cancel_left₀ _ (fd_pos β μ (E.ε i)).ne').symm

theorem form_conj (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    {f g : Cell → ℂ} :
    form L v κ g f = conj (form L v κ f g) := by
  unfold form
  rw [map_add, kinForm_conj L κ, ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

end ThermalCrystals.Uniqueness
