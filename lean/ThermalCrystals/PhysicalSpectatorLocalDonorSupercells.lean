import ThermalCrystals.PhysicalSpectatorLocalDonorSelection
import ThermalCrystals.PhysicalSpectatorLocalDonorPacket
import ThermalCrystals.PhysicalSpectatorLocalDonorUnit
import ThermalCrystals.LocalBlobGatedWindow
import ThermalCrystals.SharedCountReferenceBlob

/-! The same normalized compact physical bump supplies a uniformly occupied
spin packet in every neutral supercell at the prescribed positive temperature. -/
noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator BlobBudget

theorem uniform_occupied_translated_packet {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (hN : NewtonEnclosedMassLaw) :
    ∃ (u : Phys → ℝ) (hu : UnitBlob u) (a : ℝ) (ha : 0<a) (p : ℝ), 0 < p ∧
      2*a < greenInjectivityRadius Λ ∧ ∀ l (hl : 1≤l) (B : GibbsCell M β l hl),
      let S := Λ.supercell l hl
      ∃ (s : Fin 2) (y : Cell), let z := donorSpinLift S s (donorTranslate (donorSpatialPacket hu S ha) y)
        ‖z‖ = 1 ∧ p ≤ B.donorOccupation z := by
  obtain ⟨u,_,hu,_,_⟩ := radial_unit_root
  obtain ⟨E,hE,retained⟩ := uniform_retained_fourier_mass M hβ hN
  let a := min (greenInjectivityRadius Λ/4) ((Real.sqrt (2*E))⁻¹)
  have hgreen := (greenInjectivityRadius_spec Λ).1
  have hsqrt : 0 < Real.sqrt (2*E) := Real.sqrt_pos.mpr (by positivity)
  have ha : 0<a := lt_min (by positivity) (inv_pos.mpr hsqrt)
  have small : E*a^2 ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha.le (inv_nonneg.mpr hsqrt.le)).mpr (min_le_right _ _)) hE.le
    rw [inv_pow,Real.sq_sqrt (by positivity)] at hh
    refine hh.trans_eq ?_
    field_simp
  let m := ∫ x, blobRoot u a 0 x
  have hm : 0 < m := donorSpatialPacket_mass_pos hu ha
  let D := (m/2)^2
  let p := D*(M.q:ℝ)/(8*Λ.vol)
  have hq : 0 < (M.q:ℝ) := by exact_mod_cast M.q_pos
  have hv := vol_pos Λ
  have hd : 0 < D := by dsimp [D]; positivity
  have hp : 0<p := by dsimp [p]; positivity
  refine ⟨u,hu,a,ha,p,hp,by have h : a≤greenInjectivityRadius Λ/4 := min_le_left _ _; linarith,fun l hl B => ?_⟩
  let S := Λ.supercell l hl
  let U := donorSpatialPacket hu S ha
  let c := D/S.vol
  have hlr : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hsr : 0<S.vol := vol_pos S
  have radius : a ≤ greenInjectivityRadius S := by
    rw [window_supercell_injectivity]
    exact (show a≤greenInjectivityRadius Λ by have h : a≤greenInjectivityRadius Λ/4 := min_le_left _ _; linarith).trans (le_mul_of_one_le_left hgreen.le hlr)
  have bound k (hk : S.kin 0 k ≤ E) := donorSpatialPacket_fourier hu S ha radius small k hk
  obtain ⟨ks,km⟩ := retained l hl B
  have low : 2*p < c*((M.q:ℝ)*(l:ℝ)^3*(3/4)) := by
    change 2*(D*(M.q:ℝ)/(8*Λ.vol)) < D/(Λ.supercell l hl).vol*((M.q:ℝ)*(l:ℝ)^3*(3/4))
    rw [supercell_volume]
    have hlp : 0 < (l:ℝ) := by linarith
    have density_pos : 0 < D*(M.q:ℝ)/Λ.vol := div_pos (mul_pos hd hq) hv
    calc
      _ = (D*(M.q:ℝ)/Λ.vol)/4 := by field_simp [hv.ne'] <;> ring
      _ < 3*(D*(M.q:ℝ)/Λ.vol)/4 := by linarith only [density_pos]
      _ = _ := by field_simp [hv.ne',hlp.ne'] <;> ring
  have hc : 0≤c := div_nonneg hd.le hsr.le
  obtain ⟨s,y,occ⟩ := B.exists_occupied_translate U hE.le hc hp bound ks (low.trans_le (mul_le_mul_of_nonneg_left km hc))
  exact ⟨s,y,donorTranslate_unit S U (donorSpatialPacket_unit hu S ha radius) s y,occ⟩

end ThermalCrystals.PhysicalBoundary
