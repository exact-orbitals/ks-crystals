module

public import ThermalCrystals.GibbsWeightProbability

/-! The eigenvectors `ψₙ` multiplied by a bounded function `g`, and the trace of the localized
Gibbs state. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
abbrev PieceConfig := SectorConfig (M.q*l^3)
abbrev PieceL2 := SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)

theorem ket_mem (B : GibbsCell M β l hl) (g : PieceConfig (M:=M) (l:=l) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (n : ℕ) :
    MemLp (fun x => (g x : ℂ) * B.ψ n x) 2 (fermionConfigMeasure (Λ.supercell l hl) _) := by
  apply (Lp.memLp (B.ψ n)).mono ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable _))
  filter_upwards with x
  change ‖(g x:ℂ)*B.ψ n x‖ ≤ ‖B.ψ n x‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg x)

/-- The product `g ψₙ` in `L²`. -/
def GibbsCell.radialTruncatedEigenfunction (B : GibbsCell M β l hl) (g : PieceConfig (M:=M) (l:=l) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (n : ℕ) : PieceL2 (M:=M) (hl:=hl) :=
  (ket_mem B g hm hg n).toLp _

private theorem ket_norm_sq (B : GibbsCell M β l hl) (g : PieceConfig (M:=M) (l:=l) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (n : ℕ) :
    ‖B.radialTruncatedEigenfunction g hm hg n‖^2 =
      ∫ x, ‖B.ψ n x‖^2 * g x^2 ∂fermionConfigMeasure (Λ.supercell l hl) _ := by
  let v := B.radialTruncatedEigenfunction g hm hg n
  have h := L2.inner_def (𝕜:=ℂ) v v
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change ((‖v‖:ℂ)^2) = ∫ x, (‖v x‖:ℂ)^2 ∂fermionConfigMeasure (Λ.supercell l hl) _ at h
  simp_rw [← Complex.ofReal_pow,integral_complex_ofReal] at h
  refine (Complex.ofReal_injective h).trans (integral_congr_ae ?_)
  filter_upwards [(ket_mem B g hm hg n).coeFn_toLp] with x hx
  rw [show v x = (g x:ℂ)*B.ψ n x from hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

/-- The weights `p⁻¹ wₙ ‖g ψₙ‖²` sum to one. -/
theorem GibbsCell.radialKetTrace (B : GibbsCell M β l hl) (g : PieceConfig (M:=M) (l:=l) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (hp : (B.truncatedLaw g) univ ≠ 0) :
    let p := ((B.truncatedLaw g) univ).toReal
    let term := fun n => (canonicalGibbs B.levels n / p) * ‖B.radialTruncatedEigenfunction g hm hg n‖^2
    HasSum term 1 := by
  intro p term
  have hn : p ≠ 0 := (ENNReal.toReal_pos hp ((B.truncatedLaw_le hg univ).trans_lt (measure_lt_top _ _)).ne).ne'
  have hs := B.weight_probability g hm hg
  have h := (hs.1.hasSum_iff.mpr hs.2).mul_left p⁻¹
  rw [show p⁻¹*((B.truncatedLaw g) univ).toReal = 1 from inv_mul_cancel₀ hn] at h
  apply h.congr_fun
  intro n
  dsimp only [term]
  rw [ket_norm_sq]
  ring

end ThermalCrystals.Interacting
