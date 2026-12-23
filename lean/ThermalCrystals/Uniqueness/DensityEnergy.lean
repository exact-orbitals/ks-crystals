module

public import ThermalCrystals.Uniqueness.GibbsFormBounds
public import ThermalCrystals.Uniqueness.Cross

/-! The energy of the Fermi–Dirac state of one potential in the form of another. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- The integral of a potential against the density of a fibre is a sum over the eigenfunctions. -/
theorem fibre_density_potential_hasSum {L : Lattice} {v V : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (hV : AEStronglyMeasurable V μcell)
    (hs : ∀ x, Summable fun i => fd β μ (E.ε i)*‖E.φ i x‖^2)
    (hi : Integrable (fun x => |V x| *fibreDensity β μ E x) μcell) :
    HasSum (fun i => fd β μ (E.ε i) * (∫ x, V x*‖E.φ i x‖^2 ∂μcell))
      (∫ x, V x*fibreDensity β μ E x ∂μcell) := by
  let F : ℕ → Cell → ℝ := fun i x => V x*(fd β μ (E.ε i)*‖E.φ i x‖^2)
  let b : ℕ → Cell → ℝ := fun i x => |V x| *(fd β μ (E.ε i)*‖E.φ i x‖^2)
  have hm (i : ℕ) : AEStronglyMeasurable (F i) μcell :=
    hV.mul (((E.memL2 i).aestronglyMeasurable.norm.pow 2).const_mul _)
  have hb (i : ℕ) : ∀ᵐ x ∂μcell, ‖F i x‖ ≤ b i x := by
    filter_upwards with x
    dsimp [F,b]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (fd_pos _ _ _).le (sq_nonneg _))]
  have hsb : ∀ᵐ x ∂μcell, Summable fun i => b i x :=
    Eventually.of_forall fun x => (hs x).mul_left |V x|
  have hib : Integrable (fun x => ∑' i, b i x) μcell := by
    convert hi using 1
    funext x
    exact tsum_mul_left
  have hl : ∀ᵐ x ∂μcell, HasSum (fun i => F i x) (V x*fibreDensity β μ E x) :=
    Eventually.of_forall fun x => (hs x).hasSum.mul_left (V x)
  have hh := hasSum_integral_of_dominated_convergence b hm hb hsb hib hl
  convert hh using 1
  funext i
  dsimp [F]
  rw [show (fun x => V x*(fd β μ (E.ε i)*‖E.φ i x‖^2)) =
    (fun x => fd β μ (E.ε i)*(V x*‖E.φ i x‖^2)) by funext x; ring,
    integral_const_mul]

/-- The energy of the Fermi–Dirac state of `w` in the form of `v` is its energy for `w` plus the
integral of `v - w` against its density. -/
theorem fibre_cross_form_hasSum {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (F : Eigenbasis L w κ) (β μ : ℝ)
    (hv : AEStronglyMeasurable v μcell) (hw : AEStronglyMeasurable w μcell)
    (hs : ∀ x, Summable fun i => fd β μ (F.ε i)*‖F.φ i x‖^2)
    (hIv : Integrable (fun x => |v x| *fibreDensity β μ F x) μcell)
    (hIw : Integrable (fun x => |w x| *fibreDensity β μ F x) μcell)
    (hE : Summable fun i => F.ε i*fd β μ (F.ε i)) :
    HasSum (fun i => fd β μ (F.ε i)*(form L v κ (F.φ i) (F.φ i)).re)
      ((∑' i, F.ε i*fd β μ (F.ε i)) +
        (∫ x, v x*fibreDensity β μ F x ∂μcell) -
        (∫ x, w x*fibreDensity β μ F x ∂μcell)) := by
  have hvs := fibre_density_potential_hasSum F β μ hv hs hIv
  have hws := fibre_density_potential_hasSum F β μ hw hs hIw
  convert (hE.hasSum.add hvs).sub hws using 1
  funext i
  have hfv := fibre_density_formDom F β μ hv hs hIv i
  have hvf := (form_self_re L v κ hv hfv).2
  have hwf := (form_self_re L w κ hw (F.eigen i).1).2
  have he := congrArg Complex.re ((F.eigen i).2 _ (F.eigen i).1)
  rw [F.orthonormal i i, ite_eq_left rfl, mul_one, Complex.ofReal_re] at he
  rw [hvf]
  rw [hwf] at he
  linear_combination (fd β μ (F.ε i))*he

end ThermalCrystals.Uniqueness
