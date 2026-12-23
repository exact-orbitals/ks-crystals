module

public import ThermalCrystals.PrescribedDensityFibreContinuity
public import ThermalCrystals.ResolventCalculus

/-! The operator `ε f(ε)` of a fibre, with `f` the Fermi–Dirac occupation, as a continuous
function of the resolvent. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit SpectralLimit.ResolventCalculus Uniqueness

private theorem energy_fd_tendsto {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    Tendsto (fun t => t * fd β μ t) atTop (𝓝 0) := by
  have tail := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 β hβ
  have h0 : Tendsto (fun t : ℝ => (2*Real.exp (β*μ))*(t*Real.exp (-(β*t)))) atTop (𝓝 0) := by
    simpa [neg_mul] using tail.const_mul (2*Real.exp (β*μ))
  refine squeeze_zero' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => mul_nonneg ht (fd_pos ..).le) ?_ h0
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have h := mul_le_mul_of_nonneg_left (fd_le_two_exp β μ t) ht
  linarith only [h]

/-- `ε f(ε)` as a function of the resolvent variable `x = 1/(ε + S)`, zero at `x = 0`. -/
def energyResolventScalar (β μ S x : ℝ) : ℝ := if x = 0 then 0 else (x⁻¹-S)*fd β μ (x⁻¹-S)

theorem continuousOn_energyResolventScalar {β : ℝ} (hβ : 0 < β) (μ S : ℝ) :
    ContinuousOn (energyResolventScalar β μ S) (Icc 0 1) := by
  intro x hx
  by_cases x0 : x = 0
  · subst x
    apply (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
    change Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (energyResolventScalar β μ S 0))
    rw [show energyResolventScalar β μ S 0 = 0 by simp [energyResolventScalar]]
    have lim : Tendsto (fun y : ℝ => y⁻¹-S) (𝓝[>] 0) atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-S) (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    apply ((energy_fd_tendsto hβ μ).comp lim).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [energyResolventScalar,(show 0 < x from hx).ne']
  · have t := (continuousAt_id.inv₀ x0).sub (continuousAt_const (y:=S))
    have h := t.mul ((hasDerivAt_fd β μ _).continuousAt.comp t)
    exact (h.congr_of_eventuallyEq ((eventually_ne_nhds x0).mono
      fun y hy => by simp [energyResolventScalar,hy])).continuousWithinAt

/-- The operator `ε f(ε)` of the fibre on `L²`. -/
def spectralEnergy {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} {β : ℝ} (hβ : 0 < β)
    (μ : ℝ) (E : Eigenbasis L v κ) (S : ℝ) (gap : ∀ i, 1 ≤ E.ε i + S) :=
  spectralFunction E S gap (energyResolventScalar β μ S) (continuousOn_energyResolventScalar hβ μ S)

theorem spectralEnergy_basis {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} {β : ℝ} (hβ : 0 < β)
    (μ : ℝ) (E : Eigenbasis L v κ) (S : ℝ) (gap : ∀ i, 1 ≤ E.ε i + S) (i : ℕ) :
    spectralEnergy hβ μ E S gap (hilbertBasis E i) = ((E.ε i * fd β μ (E.ε i) : ℝ):ℂ) • hilbertBasis E i := by
  rw [spectralEnergy,spectralFunction_basis]
  have pos := zero_lt_one.trans_le (gap i)
  simp [energyResolventScalar,pos.ne']

/-- If the potentials converge weakly in a ball of `L²` and the momenta converge, these operators
converge in norm. One shift `S` serves all of them. -/
theorem joint_spectral_energy (L : Lattice) {β W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W) (μ : ℝ) :
    ∃ S > (0:ℝ), ∀ {v : Cell → ℝ} {vs : ℕ → Cell → ℝ} (κs : ℕ → BZ) (κ : BZ)
      (E : ∀ n, Eigenbasis L (vs n) (κs n).val) (F : Eigenbasis L v κ.val),
      (∀ n, eLpNorm (vs n) 2 μcell ≤ ENNReal.ofReal W) → eLpNorm v 2 μcell ≤ ENNReal.ofReal W →
      (∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun n => ∫ x, vs n x*f x ∂μcell)
        atTop (𝓝 (∫ x, v x*f x ∂μcell))) → Tendsto κs atTop (𝓝 κ) →
      ∃ (gE : ∀ n i, 1 ≤ (E n).ε i+S) (gF : ∀ i, 1 ≤ F.ε i+S),
        Tendsto (fun n => spectralEnergy hβ μ (E n) S (gE n)) atTop (𝓝 (spectralEnergy hβ μ F S gF)) := by
  obtain ⟨S,hS,res⟩ := joint_fibre_resolvent L hW
  refine ⟨S,hS,?_⟩
  intro v vs κs κ E F hs hv weak wk
  obtain ⟨gE,gF,lim⟩ := res κs κ E F hs hv weak wk
  refine ⟨gE,gF,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨r,hr,modulus⟩ := spectralFunction_modulus _ (continuousOn_energyResolventScalar hβ μ S) S ε hε
  filter_upwards [Metric.tendsto_nhds.mp lim r hr] with n hn
  simpa only [dist_eq_norm,spectralEnergy] using modulus (E n) F (gE n) gF
    (by simpa only [dist_eq_norm] using hn)

end ThermalCrystals.PrescribedDensity
