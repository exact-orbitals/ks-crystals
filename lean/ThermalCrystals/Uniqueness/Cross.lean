import ThermalCrystals.Uniqueness.ZoneDensity
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- An integrable weighted fibre density controls each occupied orbital because
all FD occupations are strictly positive. -/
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
    {f g : Cell → ℂ} (hf : MemH1 f) (hg : MemH1 g) :
    form L v κ g f = conj (form L v κ f g) := by
  unfold form
  rw [map_add, kinForm_conj L κ hf hg, ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

/-- Subtracting the two weak equations on common form-domain orbitals cancels
kinetic energy before any infinite summation is attempted. -/
theorem cross_eigen_equation {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    (hv : AEStronglyMeasurable v μcell) (hw : AEStronglyMeasurable w μcell)
    (i j : ℕ) (hFv : FormDom v (F.φ j)) (hEw : FormDom w (E.φ i)) :
    ((E.ε i - F.ε j : ℝ) : ℂ) * inner2 (E.φ i) (F.φ j) =
      ∫ x, ((v x - w x : ℝ) : ℂ) * (conj (E.φ i x) * F.φ j x) ∂μcell := by
  have hE := (E.eigen i).2 _ hFv
  have hF := congrArg (starRingEnd ℂ) ((F.eigen j).2 _ hEw)
  rw [← form_conj L w κ (F.eigen j).1.1 (E.eigen i).1.1] at hF
  have hinner : conj (inner2 (F.φ j) (E.φ i)) = inner2 (E.φ i) (F.φ j) := by
    unfold inner2
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [map_mul, starRingEnd_self_apply]
    ring
  simp only [map_mul, Complex.conj_ofReal, hinner] at hF
  have hvi := potential_pair_integrable hv (E.eigen i).1 hFv
  have hwi := potential_pair_integrable hw hEw (F.eigen j).1
  have hi : (∫ x, ((v x - w x : ℝ) : ℂ) * (conj (E.φ i x) * F.φ j x) ∂μcell) =
      (∫ x, (v x : ℂ) * (conj (E.φ i x) * F.φ j x) ∂μcell) -
      (∫ x, (w x : ℂ) * (conj (E.φ i x) * F.φ j x) ∂μcell) := by
    rw [← integral_sub hvi hwi]
    congr 1
    funext x
    push_cast
    ring
  rw [hi]
  unfold form at hE hF
  push_cast
  linear_combination hF - hE
end ThermalCrystals.Uniqueness
