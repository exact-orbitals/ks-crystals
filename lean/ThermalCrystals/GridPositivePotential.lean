import ThermalCrystals.GridPositiveEnergyDensity
import ThermalCrystals.QuotientGridKinetic

/-! The upper part of the selected potential is controlled on the original mesh
from its signed orbital identity, without any uniform spectral lower bound. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.QuotientThermal
variable {L : Lattice} {β μ : ℝ} {v ρ lap : Cell → ℝ} {G : ℕ}
local notation "J" => Fin 3 → Fin G

theorem kineticDensity_nonneg (R : GridFDRep L β μ v ρ G) (x : Cell) : 0 ≤ kineticDensity R x := by
  apply Finset.sum_nonneg; intro a _
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => tsum_nonneg fun i =>
    mul_nonneg (fd_pos _ _ _).le (sq_nonneg _))

/-- Pointwise domination retains the factors converting between Haar-normalized
orbitals and the physical particle density. -/
theorem positivePotential_domination (R : GridFDRep L β μ v ρ G) {m : ℝ} (hm : 0 < m)
    (hf : ∀ᵐ x ∂μcell, m ≤ ρ x)
    (hid : ∀ᵐ x ∂μcell, (L.vol*ρ x)*v x =
      energyDensity R x - kineticDensity R x + (L.vol/4)*lap x)
    (he : ∀ᵐ x ∂μcell, max (energyDensity R x) 0 ≤ positiveEnergyDensity R x) :
    ∀ᵐ x ∂μcell, max (v x) 0 ≤ (L.vol*m)⁻¹ * positiveEnergyDensity R x +
      (4*m)⁻¹ * |lap x| := by
  filter_upwards [hf,hid,he] with x hx hidx hex
  have hV := vol_pos L
  have hR := hm.trans_le hx
  have hp := (le_max_right (energyDensity R x) 0).trans hex
  have hk := kineticDensity_nonneg R x
  have hP := (le_max_left (energyDensity R x) 0).trans hex
  have heq : v x = (energyDensity R x-kineticDensity R x)/(L.vol*ρ x) + lap x/(4*ρ x) := by
    field_simp [hR.ne',hV.ne']; linarith only [hidx]
  apply max_le
  · rw [heq]
    have ha := div_le_div₀ hp (by linarith only [hP,hk] : energyDensity R x-kineticDensity R x ≤
      positiveEnergyDensity R x) (mul_pos hV hm) (mul_le_mul_of_nonneg_left hx hV.le)
    have hb := div_le_div₀ (abs_nonneg (lap x)) (le_abs_self (lap x)) (by positivity : 0 < 4*m)
      (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4))
    simpa only [div_eq_mul_inv,mul_comm] using add_le_add ha hb
  · positivity

/-- The common exponent is p₀=min(p,2); the bound depends only on fixed data
L,m,M,K,C₂, for every witness satisfying the same spectral identity. -/
theorem positivePotential_Lp_of_grid_identity (R : GridFDRep L β μ v ρ G)
    {p m M K C₂ : ℝ} (hp : 1 ≤ p) (hm : 0 < m) (hM : 0 < M)
    (hf : ∀ᵐ x ∂μcell, m ≤ ρ x) (hub : ∀ᵐ x ∂μcell, ρ x ≤ M)
    (hv : AEStronglyMeasurable v μcell)
    (hlap : eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K)
    (hs : ∀ j, Summable fun i => fd β μ (energy R j i) * (max (energy R j i) 0)^2)
    (hC : moment R (fun j i => (max (energy R j i) 0)^2) ≤ C₂)
    (hSigned : ∀ᵐ x ∂μcell, ∀ j : J, Summable fun i =>
      fd β μ (energy R j i) * energy R j i * ‖(R.E (gridPoint G j)).φ i x‖^2)
    (hid : ∀ᵐ x ∂μcell, (L.vol*ρ x)*v x =
      energyDensity R x - kineticDensity R x + (L.vol/4)*lap x) :
    MemLp (fun x => max (v x) 0) (ENNReal.ofReal (p0 p)) μcell ∧
    eLpNorm (fun x => max (v x) 0) (ENNReal.ofReal (p0 p)) μcell ≤
      ENNReal.ofReal ((L.vol*m)⁻¹ * √(L.vol*M*C₂) + (4*m)⁻¹ * |K|) := by
  let P := ENNReal.ofReal (p0 p)
  let A := (L.vol*m)⁻¹
  let B := (4*m)⁻¹
  let D := √(L.vol*M*C₂)
  have hA : 0 ≤ A := (inv_pos.mpr (mul_pos (vol_pos L) hm)).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hP : 1 ≤ P := ENNReal.one_le_ofReal.mpr (le_min hp (by norm_num))
  have hP2 : P ≤ 2 := by
    calc P ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (min_le_right _ _)
         _ = _ := by norm_num
  have hPp : P ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hE := positiveEnergyDensity_L2 R hM hub hs
  have h2 : eLpNorm (positiveEnergyDensity R) 2 μcell ≤ ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_toReal hE.1.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (hE.2.trans
      (mul_le_mul_of_nonneg_left hC (mul_pos (vol_pos L) hM).le)))
  have hEP := (eLpNorm_le_eLpNorm_of_exponent_le (f := positiveEnergyDensity R) hP2).trans h2
  have hgM : MemLp lap (ENNReal.ofReal p) μcell := hlap.trans_lt ENNReal.ofReal_lt_top
  have hLP : eLpNorm (fun x => |lap x|) P μcell ≤ ENNReal.ofReal |K| := by
    change eLpNorm (fun x => ‖lap x‖) P μcell ≤ _
    rw [eLpNorm_norm lap hgM.aestronglyMeasurable]
    exact ((eLpNorm_le_eLpNorm_of_exponent_le hPp).trans hlap).trans
      (ENNReal.ofReal_le_ofReal (le_abs_self K))
  have hdom := positivePotential_domination R hm hf hid (energyDensity_pos_le_positiveEnergyDensity R hs hSigned)
  let f := A • positiveEnergyDensity R
  let g := B • (fun x => |lap x|)
  have hvM : AEStronglyMeasurable (fun x => max (v x) 0) μcell := (hv.aemeasurable.max aemeasurable_const).aestronglyMeasurable
  have hb : eLpNorm (fun x => max (v x) 0) P μcell ≤ ENNReal.ofReal (A*D+B*|K|) := by
    calc
      _ ≤ eLpNorm (f+g) P μcell := eLpNorm_mono_ae_real hvM (hdom.mono fun x hx => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]; exact hx)
      _ ≤ _ := eLpNorm_add_le hP
      _ = ‖A‖ₑ*eLpNorm (positiveEnergyDensity R) P μcell +
          ‖B‖ₑ*eLpNorm (fun x => |lap x|) P μcell := by
        dsimp only [f,g]; rw [eLpNorm_const_smul,eLpNorm_const_smul]
      _ ≤ ‖A‖ₑ*ENNReal.ofReal D + ‖B‖ₑ*ENNReal.ofReal |K| := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hA hD) (mul_nonneg hB (abs_nonneg _)),
          ENNReal.ofReal_mul hA,ENNReal.ofReal_mul hB,← ofReal_norm,← ofReal_norm]
        simp only [Real.norm_eq_abs,abs_of_nonneg hA,abs_of_nonneg hB]
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top,hb⟩

end ThermalCrystals.QuotientThermal
