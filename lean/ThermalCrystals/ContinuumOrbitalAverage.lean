import ThermalCrystals.SharedCellFourierTest
import ThermalCrystals.Rellich
import ThermalCrystals.GridCoefficientSeries
import ThermalCrystals.ProbeFree
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A uniform cubic bound for the orbital Laplacians passes through the actual
Brillouin-zone integral. Only the represented density needs a jointly measurable
representative. Its Fourier modes determine the entire cubic Laplacian field. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals
namespace ContinuumOrbitals
open Hydrodynamic

local instance : Fact ((3 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
local notation "X" => Lp ℝ 3 μcell
local notation "Mode" => Fin 3 → ℤ
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private abbrev cubicMode (n : Mode) : X →L[ℝ] ℂ := realLpMode 3 n

private theorem cubicMode_apply (n : Mode) (x : X) : cubicMode n x = mode x n := rfl

private theorem mode_embedding : MeasurableEmbedding (fun x : X => fun n => cubicMode n x) := by
  letI : PolishSpace X :=
    { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
  apply (continuous_pi fun n => (cubicMode n).continuous).measurableEmbedding
  intro x y h
  apply Lp.ext
  apply eq_ae_of_mode ((Lp.memLp x).integrable (by norm_num)) ((Lp.memLp y).integrable (by norm_num))
  intro n
  exact (cubicMode_apply n x).symm.trans ((congrFun h n).trans (cubicMode_apply n y))

/-- Sum the distributional orbital equations in the strong cubic Banach space. -/
theorem sum_orbital_laplacians (L : Lattice) (f : ℕ → Cell → ℝ) (z : ℕ → X)
    (hz : Summable fun j => ‖z j‖)
    (h : ∀ j, IsLaplacian L (f j) (z j))
    (mass : Summable fun j => ∫ x, ‖f j x‖ ∂μcell) :
    IsLaplacian L (fun x => ∑' j, f j x) (∑' j, z j : X) := by
  have den := mode_series f (fun j => (h j).1) mass
  refine ⟨den.2.1, (Lp.memLp _).integrable (by norm_num), fun n => ?_⟩
  change mode _ n = _
  rw [← cubicMode_apply]
  have hs := (cubicMode n).hasSum (Summable.of_norm hz).hasSum
  exact hs.unique (((den.2.2 n).mul_left (L.lapSymbol n : ℂ)).congr_fun
    (fun j => (cubicMode_apply n _).trans ((h j).2.2 n)))

private theorem integrated_mode {L : Lattice} {β μ : ℝ} {v d : Cell → ℝ}
    (B : BlochFDRep L β μ v d) (n : Mode) :
    Integrable (fun k => mode (fibreDensity β μ (B.E k)) n) (volume.restrict BZ) ∧
    (∫ k in BZ, mode (fibreDensity β μ (B.E k)) n) = (L.vol : ℂ) * mode d n := by
  let wave := UnitAddTorus.mFourier (-n)
  let f (p : (Fin 3 → ℝ) × Cell) := wave p.2 * (fibreDensity β μ (B.E p.1) p.2 : ℂ)
  have hi : Integrable f ((volume.restrict BZ).prod μcell) :=
    B.integrable.ofReal.bdd_mul (wave.continuous.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun p => (norm_mFourier_apply (-n) p.2).le)
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ k in BZ, ∫ x, f (k,x) ∂μcell) = _
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  change _ = (L.vol : ℂ) * ∫ x, wave x * (d x : ℂ) ∂μcell
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [B.density] with x hx
  simp only [f,integral_const_mul,integral_complex_ofReal,← hx,Complex.ofReal_mul]
  ring

/-- Average the actual orbital Laplacians. The physical density is divided by
the primitive volume because the fibre eigenvectors use normalized cell Haar. -/
theorem bloch_laplacian_of_uniform_fibres {L : Lattice} {β μ : ℝ} {v d : Cell → ℝ}
    (B : BlochFDRep L β μ v d) (hd : Integrable d μcell) {K : ℝ}
    (fibres : ∀ k ∈ BZ, ∃ z : X, ‖z‖ ≤ K ∧ IsLaplacian L (fibreDensity β μ (B.E k)) z) :
    ∃ g, IsLaplacian L d g ∧ MemLp g 3 μcell := by
  classical
  let : IsFiniteMeasure (volume.restrict BZ) :=
    ⟨by rw [Measure.restrict_apply_univ,volume_BZ]; exact ENNReal.one_lt_top⟩
  let z k : X := if hk : k ∈ BZ then (fibres k hk).choose else 0
  have hz k (hk : k ∈ BZ) : ‖z k‖ ≤ K ∧ IsLaplacian L (fibreDensity β μ (B.E k)) (z k) := by
    simpa only [z,dite_eq_left hk] using (fibres k hk).choose_spec
  have inside : ∀ᵐ k ∂volume.restrict BZ, k ∈ BZ :=
    ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have modes n : (fun k => cubicMode n (z k)) =ᵐ[volume.restrict BZ]
      fun k => (L.lapSymbol n : ℂ) * mode (fibreDensity β μ (B.E k)) n := by
    filter_upwards [inside] with k hk
    exact (cubicMode_apply n _).trans ((hz k hk).2.2.2 n)
  have measurable_z : AEMeasurable z (volume.restrict BZ) := by
    apply mode_embedding.aemeasurable_comp_iff.mp
    apply aemeasurable_pi_iff.mpr
    intro n
    exact (((integrated_mode B n).1.const_mul (L.lapSymbol n : ℂ)).aemeasurable.congr (modes n).symm)
  have hi : Integrable z (volume.restrict BZ) :=
    Integrable.of_bound measurable_z.aestronglyMeasurable K (inside.mono fun k hk => (hz k hk).1)
  let g : X := L.vol⁻¹ • ∫ k in BZ, z k
  refine ⟨g, ⟨hd, (Lp.memLp g).integrable (by norm_num), fun n => ?_⟩, Lp.memLp g⟩
  change mode g n = _
  rw [← cubicMode_apply]
  unfold g
  rw [map_smul, ← (cubicMode n).integral_comp_comm hi,integral_congr_ae (modes n),
    integral_const_mul,(integrated_mode B n).2]
  simp only [Complex.real_smul, Complex.ofReal_inv]
  field_simp [(vol_pos L).ne']

end ContinuumOrbitals
end ThermalCrystals
