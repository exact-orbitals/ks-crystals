import ThermalCrystals.PhysicalBoundary
import ThermalCrystals.Laplacian
import ThermalCrystals.Uniqueness.Symmetric

/-! # Reading the nuclear singularity in the same Bloch inverse

The all-motif obstruction uses the existing scalar gauge-uniqueness theorem at fixed
temperature. It requires one copy of the classical Euclidean Kato form input.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary

/-- The positive mean-zero nuclear potential on the primitive torus. -/
def nuclear (Λ : Lattice) (M : NeutralMotif Λ) (G : Cell → ℝ) (x : Cell) : ℝ := by
  letI := M.fintypeSite
  exact ∑ a : M.Site, M.charge a * G (x - toCell (toCoord Λ (M.site a)))

/-- Either inverse route must deliver the cubic residual for its actual witness. -/
def H2ResidualInverse (Λ : Lattice) (β : ℝ) : Prop :=
  ∀ (d g : Cell → ℝ), R1Target Λ 2 d → IsLaplacian Λ d g →
    MemLp g 2 μcell → ∃ v, Kato Λ v ∧ Nonempty (BlochFDRep Λ β 0 v d) ∧
      MemLp (fun x => v x - g x / (4 * d x)) 3 μcell

/-- Subtract the physical Ward equation from the inverse orbital identity. -/
theorem WardLimit.nuclearRemainder {Λ : Lattice} {ν : Measure Cell} {q : ℕ}
    {V v : Cell → ℝ} (W : WardLimit Λ ν q V)
    (hb : MemLp (fun x => v x - W.g x / (4 * W.d x)) 3 μcell) :
    MemLp (fun x => v x + V x) 3 μcell := by
  let h := fun x => (4 * W.d x)⁻¹
  obtain ⟨m, hm, hmin⟩ := W.floor
  have hpos (x) : 0 < W.d x := hm.trans_le (hmin x)
  have hinf : MemLp h ∞ μcell := by
    apply memLp_top_of_bound (C := (4*m)⁻¹)
    · exact ((measurable_const.mul W.d.continuous.measurable).inv.aestronglyMeasurable)
    · exact ae_of_all _ fun x => by
        change ‖(4 * W.d x)⁻¹‖ ≤ _
        have hx : 0 < 4 * W.d x := mul_pos (by norm_num) (hpos x)
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
        exact (inv_le_inv₀ hx (mul_pos (by norm_num) hm)).2 (by linarith [hmin x])
  apply (hb.add (W.signedWard.fun_mul (r := 3) hinf)).ae_eq
  apply ae_of_all
  intro x
  change (v x - W.g x / (4 * W.d x)) + (W.g x + 4 * V x * W.d x) * (4 * W.d x)⁻¹ =
    v x + V x
  field_simp [(hpos x).ne']; ring

/-- Positive floor converts the signed Ward subtraction into an obstruction to any
strong-cubic Laplacian of the same density. This step does not use an inverse. -/
theorem WardLimit.not_cubic_laplacian {Λ : Lattice} {ν : Measure Cell} {q : ℕ}
    {V : Cell → ℝ} (W : WardLimit Λ ν q V) (hV : ¬ MemLp V 3 μcell)
    {g' : Cell → ℝ} (hΔ : IsLaplacian Λ W.d g') : ¬ MemLp g' 3 μcell := by
  intro hg'
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have he := isLaplacian_unique W.laplacian hΔ W.laplacianL2
    (hg'.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3))
  have hg : MemLp W.g 3 μcell := hg'.ae_eq he.symm
  have hb : MemLp (fun x => (0 : ℝ) - W.g x / (4 * W.d x)) 3 μcell := by
    have hcont : Continuous (fun x => (4 * W.d x)⁻¹) := by
      obtain ⟨m, hm, hf⟩ := W.floor
      exact (continuous_const.mul W.d.continuous).inv₀ fun x => mul_ne_zero
        (by norm_num : (4 : ℝ) ≠ 0) (hm.trans_le (hf x)).ne'
    have hinf := hcont.memLp_of_hasCompactSupport (p := ∞) (μ := μcell)
      (HasCompactSupport.of_compactSpace _)
    simpa only [zero_sub, div_eq_mul_inv, Pi.neg_def] using (hg.fun_mul (r := 3) hinf).neg
  exact hV (by simpa using W.nuclearRemainder hb)

/-- If every forward strong-cubic Bloch potential supplies its orbital Laplacian in
strong L³, the physical negative result follows for all chemical levels. -/
theorem WardLimit.excludesStrong_of_forward {Λ : Lattice} {β : ℝ} {ν : Measure Cell}
    {q : ℕ} {V : Cell → ℝ} (W : WardLimit Λ ν q V) (hV : ¬ MemLp V 3 μcell)
    (forward : ∀ w μ, MemLp w 3 μcell → BlochFDRep Λ β μ w W.d →
      ∃ g', IsLaplacian Λ W.d g' ∧ MemLp g' 3 μcell) :
    ∀ w μ, MemLp w 3 μcell → ¬ Nonempty (BlochFDRep Λ β μ w W.d) := by
  rintro w μ hw ⟨B⟩
  obtain ⟨g', hΔ, hg'⟩ := forward w μ hw B
  exact W.not_cubic_laplacian hV hΔ hg'

/-- The distribution-function estimate in physical volume for a cubic remainder. -/
theorem weakCellL3_of_memLp (Λ : Lattice) {f : Cell → ℝ} (hf : MemLp f 3 μcell) :
    WeakCellL3 Λ f := by
  let dx := cellMeasure Λ
  have hf' : MemLp f 3 dx := hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hf'.aestronglyMeasurable, (eLpNorm f 3 dx).toReal ^ 3, ?_⟩
  intro t ht
  have H := mul_meas_ge_le_pow_eLpNorm' dx (p := 3) (f := f)
    (by norm_num) (by norm_num) (ENNReal.ofReal t)
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at H
  have H' := ENNReal.toReal_mono (ENNReal.pow_ne_top hf'.eLpNorm_lt_top.ne) H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.le] at H'
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (μ := dx) ?_) (by positivity)) H'
  intro x hx
  change ENNReal.ofReal t ≤ ‖f x‖ₑ
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_of_lt hx)

/-- Addition and subtraction preserve the weak cubic class, including across poles. -/
theorem WeakCellL3.sub {Λ : Lattice} {f g : Cell → ℝ}
    (hf : WeakCellL3 Λ f) (hg : WeakCellL3 Λ g) :
    WeakCellL3 Λ (fun x => f x - g x) := by
  obtain ⟨hmf, A, hA⟩ := hf
  obtain ⟨hmg, B, hB⟩ := hg
  refine ⟨hmf.sub hmg, 8*(A+B), ?_⟩
  intro t ht
  let dx := cellMeasure Λ
  let S := {x | t/2 < |f x|}
  let T := {x | t/2 < |g x|}
  have sub : {x | t < |f x - g x|} ⊆ S ∪ T := by
    intro x hx
    change t < |f x - g x| at hx
    change t/2 < |f x| ∨ t/2 < |g x|
    by_contra! h
    linarith [h.1, h.2, abs_sub (f x) (g x)]
  have hvol := (measureReal_mono (μ := dx) sub).trans (measureReal_union_le S T)
  have h1 := hA (t/2) (by positivity)
  have h2 := hB (t/2) (by positivity)
  change (t/2)^3 * dx.real S ≤ A at h1
  change (t/2)^3 * dx.real T ≤ B at h2
  exact (mul_le_mul_of_nonneg_left hvol (by positivity : 0 ≤ t^3)).trans (by linarith)

/-- Physical finite-volume estimates must reach the prescribed subsequence
and the nuclear potential formed from the actual primitive Green function. -/
def GibbsWardPassage (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ ν : Measure Cell, ∀ [IsFiniteMeasure ν], IsGibbsLimit M β ν →
    ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
      Nonempty (WardLimit Λ ν M.q (nuclear Λ M G))

/-- The endpoint estimates for the full primitive motif potential in the
periodic Green convention, including its nonsingular Ewald part. -/
def PrimitiveNuclearBounds (Λ : Lattice) (M : NeutralMotif Λ) : Prop :=
  ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
    WeakCellL3 Λ (nuclear Λ M G) ∧ ¬ MemLp (nuclear Λ M G) 3 μcell

end ThermalCrystals.PhysicalBoundary
