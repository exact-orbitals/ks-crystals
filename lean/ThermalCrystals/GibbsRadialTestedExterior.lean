import ThermalCrystals.GibbsGatedRadialLaw

/-! # Normalized bounded-observable tests of the gated tagged replacement -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
private abbrev Cfg := SectorConfig (M.q*l^3)
private abbrev H := SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)

private theorem ket_mem (B : GibbsCell M β l hl) (g : Cfg (M:=M) (l:=l) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (n : ℕ) :
    MemLp (fun x => (g x : ℂ) * B.ψ n x) 2 (fermionConfigMeasure (Λ.supercell l hl) _) := by
  apply (Lp.memLp (B.ψ n)).mono ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable _))
  filter_upwards with x
  change ‖(g x:ℂ)*B.ψ n x‖ ≤ ‖B.ψ n x‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg x)

def GibbsCell.radialGatedKet (B : GibbsCell M β l hl) (g : Cfg (M:=M) (l:=l) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (n : ℕ) : H (M:=M) (hl:=hl) :=
  (ket_mem B g hm hg n).toLp _

/-- The pullback adds the shift to the observed position, as the
configuration pushforward subtracts the shift from the original position. -/
def radialPull {n : ℕ} (i : Fin n) (shift : Cell) (x : SectorConfig n) : SectorConfig n :=
  fun j => ((if j=i then shift else 0)+(x j).1,(x j).2)

theorem radialPull_preserving (S : Lattice) {n : ℕ} (i : Fin n) (shift : Cell) :
    MeasurePreserving (radialPull i shift) (fermionConfigMeasure S n) (fermionConfigMeasure S n) := by
  have h (t : Cell) : MeasurePreserving (t+·) μcell μcell := by unfold μcell; exact measurePreserving_add_left _ t
  exact measurePreserving_pi (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    (fun j => ((h (if j=i then shift else 0)).smul_measure _).prod (MeasurePreserving.id (Measure.count : Measure (Fin 2))))

def radialPullIsometry (S : Lattice) {n : ℕ} (i : Fin n) (shift : Cell) :
    SpaceSpinL2 S n →ₗᵢ[ℂ] SpaceSpinL2 S n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (radialPull_preserving S i shift)

private theorem ket_norm_sq (B : GibbsCell M β l hl) (g : Cfg (M:=M) (l:=l) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (n : ℕ) :
    ‖B.radialGatedKet g hm hg n‖^2 =
      ∫ x, ‖B.ψ n x‖^2 * g x^2 ∂fermionConfigMeasure (Λ.supercell l hl) _ := by
  let v := B.radialGatedKet g hm hg n
  have h := L2.inner_def (𝕜:=ℂ) v v
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change ((‖v‖:ℂ)^2) = ∫ x, (‖v x‖:ℂ)^2 ∂fermionConfigMeasure (Λ.supercell l hl) _ at h
  simp_rw [← Complex.ofReal_pow,integral_complex_ofReal] at h
  refine (Complex.ofReal_injective h).trans (integral_congr_ae ?_)
  filter_upwards [(ket_mem B g hm hg n).coeFn_toLp] with x hx
  change ‖v x‖^2 = _
  rw [show v x = (g x:ℂ)*B.ψ n x from hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

/-- The conditional squared norms sum to one. They are the trace weights of
the actual normalized gated vectors, including arbitrary bounded spatial gates. -/
theorem GibbsCell.radialKetTrace (B : GibbsCell M β l hl) (g : Cfg (M:=M) (l:=l) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (hp : (B.radialGateLaw g) univ ≠ 0) :
    let p := ((B.radialGateLaw g) univ).toReal
    let term := fun n => (canonicalGibbs B.levels n / p) * ‖B.radialGatedKet g hm hg n‖^2
    HasSum term 1 := by
  intro p term
  have hn : p ≠ 0 := (ENNReal.toReal_pos hp ((B.radialGateLaw_le hg univ).trans_lt (measure_lt_top _ _)).ne).ne'
  have hs := B.radialGateSuccess g hm hg
  have h := (hs.1.hasSum_iff.mpr hs.2).mul_left p⁻¹
  rw [show p⁻¹*((B.radialGateLaw g) univ).toReal = 1 from inv_mul_cancel₀ hn] at h
  apply h.congr_fun
  intro n
  dsimp only [term]
  rw [ket_norm_sq]
  ring

end ThermalCrystals.PhysicalBoundary
