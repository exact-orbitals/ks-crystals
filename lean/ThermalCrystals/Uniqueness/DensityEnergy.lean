import ThermalCrystals.Uniqueness.Series
import ThermalCrystals.Uniqueness.GibbsFormBounds
import ThermalCrystals.Uniqueness.Cross
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Integrating a potential against an actual fibre density commutes with its
orbital series. Absolute density integrability is used before scalar summation. -/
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

/-- Exact cross-form energy reconstruction in a common form domain. -/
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

/-- Actual Kato fibre Gibbs comparison, with cross energy reconstructed from
the integrable density. All spectral scalar summability is proved internally. -/
theorem fibre_gibbs_gap_of_bounds {L : Lattice}
    {v w : Cell → ℝ} (hv : GibbsFormBounds L v) (hw : GibbsFormBounds L w)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    {β : ℝ} (hβ : 0 < β) (μ μ' : ℝ)
    (hs : ∀ x, Summable fun i => fd β μ' (F.ε i)*‖F.φ i x‖^2)
    (hIv : Integrable (fun x => |v x| * fibreDensity β μ' F x) μcell)
    (hIw : Integrable (fun x => |w x| * fibreDensity β μ' F x) μcell) :
    (∑' i, ((E.ε i-μ)*fd β μ (E.ε i)-fdEntropy (fd β μ (E.ε i))/β)) ≤
      (∑' i, ((F.ε i-μ')*fd β μ' (F.ε i)-fdEntropy (fd β μ' (F.ε i))/β)) +
        (∫ x, v x*fibreDensity β μ' F x ∂μcell) -
        (∫ x, w x*fibreDensity β μ' F x ∂μcell) +
        (μ'-μ)*(∑' i, fd β μ' (F.ε i)) := by
  obtain ⟨htE,hEE,hSE,hGE⟩ := hv.occupation hκ E hβ μ
  obtain ⟨htF,hEF,hSF,hGF⟩ := hw.occupation hκ F hβ μ'
  obtain ⟨C,hC,hb⟩ := hv.lower
  have hQ := fibre_cross_form_hasSum F β μ' hv.kato.1 hw.kato.1 hs hIv hIw hEF
  have hh := canonical_gibbs_form_le hv.kato.1 E F hβ C μ (hb κ hκ)
    (fun i => fibre_density_formDom F β μ' hv.kato.1 hs hIv i)
    (fun i => fd β μ' (F.ε i)) (fun i => ⟨(fd_pos _ _ _).le,(fd_lt_two _ _ _).le⟩)
    htF hQ.summable hSF hGE
  rw [hQ.tsum_eq] at hh
  rw [grand_potential_expansion β μ' F.ε _ hEF htF hSF]
  linarith

/-- The same comparison is strict for distinct whole occupation operators. -/
theorem fibre_gibbs_gap_strict_of_bounds {L : Lattice}
    {v w : Cell → ℝ} (hv : GibbsFormBounds L v) (hw : GibbsFormBounds L w)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    {β : ℝ} (hβ : 0 < β) (μ μ' : ℝ)
    (hs : ∀ x, Summable fun i => fd β μ' (F.ε i)*‖F.φ i x‖^2)
    (hIv : Integrable (fun x => |v x| * fibreDensity β μ' F x) μcell)
    (hIw : Integrable (fun x => |w x| * fibreDensity β μ' F x) μcell)
    (htE : Summable fun i => fd β μ (E.ε i)) (htF : Summable fun i => fd β μ' (F.ε i))
    (hne : occupationOperator (hilbertBasis E) (fun i => fd β μ (E.ε i)) htE ≠
      occupationOperator (hilbertBasis F) (fun i => fd β μ' (F.ε i)) htF) :
    (∑' i, ((E.ε i-μ)*fd β μ (E.ε i)-fdEntropy (fd β μ (E.ε i))/β)) <
      (∑' i, ((F.ε i-μ')*fd β μ' (F.ε i)-fdEntropy (fd β μ' (F.ε i))/β)) +
        (∫ x, v x*fibreDensity β μ' F x ∂μcell) -
        (∫ x, w x*fibreDensity β μ' F x ∂μcell) +
        (μ'-μ)*(∑' i, fd β μ' (F.ε i)) := by
  obtain ⟨_,hEE,hSE,hGE⟩ := hv.occupation hκ E hβ μ
  obtain ⟨_,hEF,hSF,hGF⟩ := hw.occupation hκ F hβ μ'
  obtain ⟨C,hC,hb⟩ := hv.lower
  have hQ := fibre_cross_form_hasSum F β μ' hv.kato.1 hw.kato.1 hs hIv hIw hEF
  have hh := canonical_gibbs_form_lt hv.kato.1 E F hβ C μ (hb κ hκ)
    (fun i => fibre_density_formDom F β μ' hv.kato.1 hs hIv i)
    (fun i => fd β μ' (F.ε i)) (fun i => ⟨(fd_pos _ _ _).le,(fd_lt_two _ _ _).le⟩)
    htF htE hQ.summable hSF hGE hne
  rw [hQ.tsum_eq] at hh
  rw [grand_potential_expansion β μ' F.ε _ hEF htF hSF]
  linarith

end ThermalCrystals.Uniqueness
