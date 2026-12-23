module

public import ThermalCrystals.Uniqueness.Potential
public import ThermalCrystals.MeasurableEigen

/-! The density of a Bloch Fermi–Dirac state as an integral over the Brillouin zone and the cell. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- The integral of the density of a fibre is the sum of its occupations. -/
theorem fibre_density_hasSum_mass {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ)
    (hs : ∀ x, Summable fun i => fd β μ (E.ε i) * ‖E.φ i x‖ ^ 2)
    (hi : Integrable (fibreDensity β μ E) μcell) :
    HasSum (fun i => fd β μ (E.ε i)) (∫ x, fibreDensity β μ E x ∂μcell) := by
  let f : ℕ → Cell → ℝ := fun i x => fd β μ (E.ε i) * ‖E.φ i x‖ ^ 2
  have hnon : ∀ i x, 0 ≤ f i x := fun i x => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)
  have hmeas : ∀ i, AEStronglyMeasurable (f i) μcell := fun i =>
    ((E.memL2 i).integrable_norm_pow (by decide : 2 ≠ 0)).aestronglyMeasurable.const_mul _
  have hh := hasSum_integral_of_dominated_convergence f hmeas
    (fun i => Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hnon i x)])
    (Eventually.of_forall hs) hi (Eventually.of_forall fun x => (hs x).hasSum)
  convert hh using 1
  · funext i
    dsimp [f]
    rw [integral_const_mul, MeasurableEigen.integral_orbital_norm_sq, mul_one]
  · rfl

/-- An integrable potential is integrable against the densities of the fibres over the Brillouin
zone and the cell, if the represented density is bounded. -/
theorem bloch_density_mul_integrable {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ}
    (B : BlochFDRep L β μ v ρ) (hρ : MemLp ρ ∞ μcell)
    {V : Cell → ℝ} (hV : Integrable V μcell) :
    Integrable (fun p : (Fin 3 → ℝ) × Cell => V p.2 * fibreDensity β μ (B.E p.1) p.2)
      ((volume.restrict BZ).prod μcell) := by
  have hm := hV.aestronglyMeasurable.comp_snd.mul B.integrable.aestronglyMeasurable
  apply (integrable_prod_iff' hm).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [B.integrable.prod_left_ae] with x hx
    exact hx.const_mul (V x)
  · have ht : Integrable (fun x => |V x| * ρ x) μcell :=
      (memLp_one_iff_integrable.mpr hV.norm).integrable_mul hρ
    apply (ht.const_mul L.vol).congr
    filter_upwards [B.density] with x hx
    change L.vol * (|V x| * ρ x) = ∫ κ in BZ, ‖V x * fibreDensity β μ (B.E κ) x‖
    simp only [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (MeasurableEigen.fibreDensity_nonneg (B.E _) β μ x)]
    rw [integral_const_mul, ← hx]
    ring

/-- The integral of a potential against the densities of all fibres is the volume of the cell
times its integral against the represented density. -/
theorem bloch_density_mul_integral {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ}
    (B : BlochFDRep L β μ v ρ) (hρ : MemLp ρ ∞ μcell)
    {V : Cell → ℝ} (hV : Integrable V μcell) :
    (∫ p : (Fin 3 → ℝ) × Cell, V p.2 * fibreDensity β μ (B.E p.1) p.2
      ∂((volume.restrict BZ).prod μcell)) = L.vol * ∫ x, V x * ρ x ∂μcell := by
  rw [integral_prod_symm _ (bloch_density_mul_integrable B hρ hV), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [B.density] with x hx
  rw [integral_const_mul, ← hx]
  ring

end ThermalCrystals.Uniqueness
