import ThermalCrystals.Residual
import ThermalCrystals.QuotientGradientResidualEndpoint

/-! Uniform L² control of the represented potential, including its negative part,
from the cubic residual and density Laplacian on the normalized reduced cell. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.Interior

/-- Both estimates use the same potential. Normalization of Haar removes all
volume factors when lowering the two exponents to 2. -/
theorem potential_two_of_residual {v ρ lap : Cell → ℝ} {m : ℝ} {p q K C : ℝ≥0∞}
    (hm : 0 < m) (hρ : AEStronglyMeasurable ρ μcell) (hf : ∀ᵐ x ∂μcell, m ≤ ρ x)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hK : K < ⊤) (hC : C < ⊤)
    (hl : eLpNorm lap p μcell ≤ K) (hr : eLpNorm (fun x => v x-lap x/(4*ρ x)) q μcell ≤ C) :
    let V := C + ENNReal.ofReal (1/(4*m))*K
    MemLp v 2 μcell ∧ eLpNorm v 2 μcell ≤ V ∧
      MemLp (fun x => max (-v x) 0) 2 μcell ∧ eLpNorm (fun x => max (-v x) 0) 2 μcell ≤ V := by
  let s := fun x => lap x/(4*ρ x)
  let r := fun x => v x - s x
  have h₁ : eLpNorm lap 2 μcell ≤ K := (eLpNorm_le_eLpNorm_of_exponent_le hp).trans hl
  have h₂ : eLpNorm r 2 μcell ≤ C := (eLpNorm_le_eLpNorm_of_exponent_le hq).trans hr
  have h4 : 0 < 4*m := by positivity
  have H : AEStronglyMeasurable (fun x => 4*ρ x) μcell := aestronglyMeasurable_const.mul hρ
  have hs := memLp_div_pos_density h4 H (hf.mono fun _ hx => by linarith)
    (show MemLp lap 2 μcell from h₁.trans_lt hK)
  have hid : r+s = v := by ext x; dsimp [r,s]; ring
  have hv : MemLp v 2 μcell := hid ▸ (show MemLp r 2 μcell from h₂.trans_lt hC).add hs.1
  have hV : eLpNorm v 2 μcell ≤ C+ENNReal.ofReal (1/(4*m))*K := by
    rw [←hid]
    exact (eLpNorm_add_le (by norm_num : 1 ≤ (2:ℝ≥0∞))).trans
      (add_le_add h₂ (hs.2.trans (mul_le_mul' le_rfl h₁)))
  have hn := hv.neg.pos_part
  have hneg : eLpNorm (fun x => max (-v x) 0) 2 μcell ≤ eLpNorm v 2 μcell := by
    apply eLpNorm_mono_ae hn.aestronglyMeasurable
    exact .of_forall fun x => by
      change |max (-v x) 0| ≤ |v x|
      rw [abs_of_nonneg (le_max_right (-v x) 0)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
  exact ⟨hv,hV,hn,hneg.trans hV⟩

/-- A common cubic residual bound for represented potentials gives a common
real L² bound for the full potential and its negative part, on every mesh. -/
theorem uniform_potential_two_of_represented_residual (L : Lattice) {β m M K : ℝ} (hm : 0 < m)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hres : ∀ {v ρ lap : Cell → ℝ} {G : ℕ} (_R : GridFDRep L β 0 v ρ G),
      0 < G → MemLp v 2 μcell → IsSmoothCell ρ → IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap 2 μcell ≤ ENNReal.ofReal K →
      MemLp (fun x => v x-lap x/(4*ρ x)) 3 μcell ∧ eLpNorm (fun x => v x-lap x/(4*ρ x)) 3 μcell ≤ C) :
    ∃ V ≥ (0:ℝ), ∀ {v ρ lap : Cell → ℝ} {G : ℕ} (_R : GridFDRep L β 0 v ρ G),
      0 < G → MemLp v 2 μcell → IsSmoothCell ρ → IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap 2 μcell ≤ ENNReal.ofReal K →
      eLpNorm v 2 μcell ≤ ENNReal.ofReal V ∧ eLpNorm (fun x => max (-v x) 0) 2 μcell ≤ ENNReal.ofReal V := by
  let V := C+ENNReal.ofReal (1/(4*m))*ENNReal.ofReal K
  have hV : V ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC.ne,ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  refine ⟨V.toReal,ENNReal.toReal_nonneg,?_⟩
  intro v ρ lap G R hG hv hsm hl hρ hK
  rw [ENNReal.ofReal_toReal hV]
  have hr := hres R hG hv hsm hl hρ hK
  have H := potential_two_of_residual hm hl.1.aestronglyMeasurable (.of_forall fun x => (hρ x).1)
    (le_refl (2:ℝ≥0∞)) (by norm_num : (2:ℝ≥0∞) ≤ 3) ENNReal.ofReal_lt_top hC hK hr.2
  exact ⟨H.2.1,H.2.2.2⟩

/-- Every L² representing potential and its negative part have a common L²
bound fixed before the mesh and the potential. The same bound works for every
Laplacian exponent at least two. -/
theorem uniform_represented_potential_two (L : Lattice)
    {β m M K : ℝ} (hβ : 0 < β) (hm : 0 < m) (hM : 0 < M) :
    ∃ V ≥ (0:ℝ), ∀ {v ρ lap : Cell → ℝ} {G : ℕ} (_R : GridFDRep L β 0 v ρ G),
      0 < G → MemLp v 2 μcell → IsSmoothCell ρ → IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → ∀ {p : ℝ≥0∞}, 2 ≤ p → eLpNorm lap p μcell ≤ ENNReal.ofReal K →
      eLpNorm v 2 μcell ≤ ENNReal.ofReal V ∧
        eLpNorm (fun x => max (-v x) 0) 2 μcell ≤ ENNReal.ofReal V := by
  obtain ⟨C,hC,hr⟩ := uniform_quotient_residual_two L (K := K) hβ hm hM
  obtain ⟨V,hV,H⟩ := uniform_potential_two_of_represented_residual L hm hC hr
  refine ⟨V,hV,?_⟩
  intro v ρ lap G R hG hv hs hΔ hρ p hp hlap
  exact H R hG hv hs hΔ hρ ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans hlap)

end ThermalCrystals.Interior
