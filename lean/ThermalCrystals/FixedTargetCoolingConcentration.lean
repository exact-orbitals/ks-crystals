import ThermalCrystals.FixedTargetCoolingSpatial
import ThermalCrystals.NearbyStrongLp

/-! Concentration of ground-state mass from a continuum occupied window. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ThermalCrystals.FixedTargetCooling

private def gammaCube (r : ℝ) : Set (Fin 3 → ℝ) := pi univ fun _ => Ico 0 r

private theorem gammaCube_volume {r : ℝ} (hr : 0 ≤ r) :
    volume.real (gammaCube r) = r^3 := by
  rw [Measure.real, gammaCube, Real.volume_pi_Ico]
  simp [hr,ENNReal.toReal_pow]

private theorem gammaCube_floor_estimate (L : Lattice) :
    ∃ C ≥ (1:ℝ), ∀ {r : ℝ}, 0 ≤ r → ∀ κ ∈ gammaCube r, 2 * L.kin κ 0 ≤ C^2 * r^2 := by
  let A : (Fin 3 → ℝ) →L[ℝ] Phys := (((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap).comp
    ((2*Real.pi) • Matrix.toLin' (Matrix.transpose L.A⁻¹))).toContinuousLinearMap
  let C := max 1 ‖A‖
  refine ⟨C,le_max_left _ _,?_⟩
  intro r hr κ hk
  have hκ : ‖κ‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr fun i => by
    have hi : 0 ≤ κ i ∧ κ i < r := hk i (mem_univ _)
    simpa [Real.norm_eq_abs,abs_of_nonneg hi.1] using hi.2.le
  have h := (A.le_opNorm κ).trans (mul_le_mul (le_max_right 1 _) hκ (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))
  have hA : A κ = WithLp.toLp 2 (L.momentum κ 0) := by simp [A,Lattice.momentum]
  rw [hA] at h
  rw [← mul_pow]
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [EuclideanSpace.norm_sq_eq]
  simp [Lattice.kin,Real.norm_eq_abs]

/-- The positive-volume neighborhood of Γ converts a setwise spectral-window
estimate into concentration of order 5/2. The constants precede the field,
the spatial set and the temperature. -/
theorem averaged_window_concentration (L : Lattice) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ c > (0:ℝ), ∀ (w : (Fin 3 → ℝ) → ℝ) (h : ℝ), 0 ≤ h → h ≤ 1 →
      IntegrableOn w BZ → (∀ᵐ k ∂volume.restrict BZ, 0 ≤ w k) →
      (∀ᵐ k ∂volume.restrict BZ, h ≤ (2/η)*w k + 2*(L.kin k 0 / δ)) →
      c*h^(5/2:ℝ) ≤ ∫ k in BZ, w k := by
  obtain ⟨C,hC,kin⟩ := gammaCube_floor_estimate L
  let b := min (1:ℝ) (Real.sqrt (δ/2)/C)
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hb : 0 < b := lt_min zero_lt_one (div_pos (Real.sqrt_pos.mpr (half_pos hδ)) hC')
  have hb1 : b ≤ 1 := min_le_left _ _
  have cost : C^2*b^2 ≤ δ/2 := by
    have h := (le_div_iff₀ hC').mp (min_le_right 1 (Real.sqrt (δ/2)/C))
    have hh := pow_le_pow_left₀ (mul_nonneg hb.le hC'.le) h 2
    simpa only [mul_pow,Real.sq_sqrt (half_pos hδ).le,mul_comm] using hh
  refine ⟨η*b^3/4,by positivity,?_⟩
  intro w h hh hh1 wi wp win
  by_cases hz : h = 0
  · subst h
    simp only [Real.zero_rpow (by norm_num : (5/2:ℝ) ≠ 0), mul_zero]
    exact integral_nonneg_of_ae wp
  have hp : 0 < h := hh.lt_of_ne' hz
  let s := b*Real.sqrt h
  have hs : 0 ≤ s := mul_nonneg hb.le (Real.sqrt_nonneg _)
  have hs1 : s ≤ 1 := by
    have rt : Real.sqrt h ≤ 1 := by simpa using Real.sqrt_le_sqrt hh1
    exact (mul_le_mul hb1 rt (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  have sub : gammaCube s ⊆ BZ := fun k hk i hi => ⟨(hk i hi).1,lt_of_lt_of_le (hk i hi).2 hs1⟩
  have vol := gammaCube_volume hs
  have fin : volume (gammaCube s) < ∞ := (measure_mono sub).trans_lt (volume_BZ ▸ ENNReal.one_lt_top)
  let : IsFiniteMeasure (volume.restrict (gammaCube s)) := ⟨by simpa using fin⟩
  have good : ∀ᵐ k ∂volume.restrict (gammaCube s), η*h/4 ≤ w k := by
    have meas : MeasurableSet (gammaCube s) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    filter_upwards [ae_restrict_mem meas,ae_mono (Measure.restrict_mono sub le_rfl) win] with k hk hw
    have hkin := kin hs k hk
    have ss : s^2 = b^2*h := by simp only [s,mul_pow,Real.sq_sqrt hh]
    rw [ss] at hkin
    have small : 2*(L.kin k 0 / δ) ≤ h/2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hδ).mpr
      linarith only [hkin,mul_le_mul_of_nonneg_right cost hh]
    have reduced : h/2 ≤ (2/η)*w k := by linarith
    field_simp at reduced
    linarith only [reduced]
  have integ := (integral_mono_ae (integrable_const _) (wi.mono_set sub) good).trans
    (setIntegral_mono_set wi wp (.of_forall fun _ hk => sub hk))
  rw [setIntegral_const,smul_eq_mul,vol] at integ
  have power : h^(5/2:ℝ) = h*(Real.sqrt h)^3 := by
    rw [show (5/2:ℝ) = 1+(1/2:ℝ)*3 by norm_num,Real.rpow_add hp,Real.rpow_one,
      Real.rpow_mul hh,← Real.sqrt_eq_rpow]
    norm_cast
  rw [power]
  dsimp only [s] at integ
  linarith only [integ]

/-- Set mass at exponent 5/2 for the ground weight, plus its strong
L^(8/5) bound. The constant is uniform for all spin-two continuum fields
with the displayed window width, occupation and physical target ceiling. -/
theorem ground_weight_of_window (L : Lattice) {δ η M : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hM : 0 ≤ M) :
    ∃ D ≥ (0:ℝ), ∀ {v d g : Cell → ℝ} {β : ℝ} (B : BlochFDRep L β 0 v d),
      MemLp g 2 μcell → (∫ x, g x^2 ∂μcell) = 1 → Integrable d μcell →
      (∀ᵐ x ∂μcell, d x ≤ M) →
      (∀ A : Set Cell, ∀ᵐ k ∂volume.restrict BZ, (∫ x in A, g x^2 ∂μcell) ≤
        (2/η)*(∫ x in A, fibreDensity β 0 (B.E k) x ∂μcell) + 2*(L.kin k 0/δ)) →
      (∀ A : Set Cell, (∫ x in A, g x^2 ∂μcell)^(5/2:ℝ) ≤ D*μcell.real A) ∧
      MemLp (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ∧
      lpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ (1+24*D^(2/3:ℝ))^(5/8:ℝ) := by
  obtain ⟨c,hc,avg⟩ := averaged_window_concentration L hδ hη
  let D := L.vol*M/c
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (vol_pos L).le hM) hc.le
  refine ⟨D,hD,?_⟩
  intro v d g β B hg hn hd ceiling window
  have setBound (A : Set Cell) : (∫ x in A, g x^2 ∂μcell)^(5/2:ℝ) ≤ D*μcell.real A := by
    let m := ∫ x in A, g x^2 ∂μcell
    have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
    have hm1 : m ≤ 1 := (setIntegral_le_integral hg.integrable_sq (.of_forall fun _ => sq_nonneg _)).trans_eq hn
    have hi := (integrable_fibre_set B A).integral_prod_left
    have z := avg (fun k => ∫ x in A, fibreDensity β 0 (B.E k) x ∂μcell) m hm hm1 hi
      (.of_forall fun k => integral_nonneg fun x => tsum_nonneg fun _ => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)) (window A)
    rw [integrated_fibre_set] at z
    have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
    have hA := integral_mono_ae (μ := μcell.restrict A) hd.integrableOn (integrable_const M) (ae_restrict_of_ae ceiling)
    rw [setIntegral_const,smul_eq_mul] at hA
    have hh := z.trans (mul_le_mul_of_nonneg_left hA (vol_pos L).le)
    change m^(5/2:ℝ) ≤ D*μcell.real A
    rw [show D*μcell.real A = (L.vol*(μcell.real A*M))/c by dsimp only [D]; ring, le_div_iff₀ hc]
    simpa only [mul_comm] using hh
  exact ⟨setBound,GridMinimizer.ground_square_strongLp hg hD fun A _ => setBound A⟩

end ThermalCrystals.FixedTargetCooling
