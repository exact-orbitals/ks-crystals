import ThermalCrystals.GibbsPairsHardy

/-! # Smooth approximation of sector H¹ vectors with physical slices

A new statement assembled from the existing (private) truncation machinery of
`GibbsPairsHardy`; no existing definition is changed. Smooth Fourier
truncations converge in `L²` together with every directional derivative, and
each is smooth along every physical one-particle slice
`y ↦ i.insertNth (S.lift id y, s) r`. -/
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace ThermalCrystals

open private hardyPhysicalSlice hardyPhysicalSlice_shift hardyTruncateC hardyTruncateGradC
  hardyTruncate_hasGradient hardyTruncate_smoothSlice hardyTruncate_toLp
  hardyTruncateGrad_tendsto from ThermalCrystals.GibbsPairsHardy

/-- Each Cartesian component of the classical gradient along a physical slice
agrees with the corresponding many-body directional derivative. -/
theorem physicalSlice_gradient_component {N : ℕ} (S : Lattice)
    {u : C(SectorConfig (N + 1), ℂ)} {d : Fin (N + 1) → Fin 3 → C(SectorConfig (N + 1), ℂ)}
    (hd : HasSectorPhysicalGradient S u d) (i : Fin (N + 1)) (r : Fin N → Cell × Fin 2)
    (s : Fin 2) (y : Phys) (hf : ContDiff ℝ ∞ fun z => u (i.insertNth (S.lift id z, s) r))
    (L : ℂ →L[ℝ] ℝ) (j : Fin 3) :
    gradient (L ∘ fun z => u (i.insertNth (S.lift id z, s) r)) y j =
      L (d i j (i.insertNth (S.lift id y, s) r)) := by
  let f := fun z => u (hardyPhysicalSlice S i r s z)
  change gradient (L ∘ f) y j = L (d i j (hardyPhysicalSlice S i r s y))
  have hf0 : ContDiff ℝ ∞ f := hf
  have ha : HasDerivAt (fun t : ℝ => f (y + t • EuclideanSpace.single j 1))
      (d i j (hardyPhysicalSlice S i r s y)) 0 := by
    simp_rw [f, hardyPhysicalSlice_shift]
    have hz : sectorDisplace S (sectorAxis i j 0) (hardyPhysicalSlice S i r s y) =
        hardyPhysicalSlice S i r s y := by
      rw [← hardyPhysicalSlice_shift]
      simp
    simpa only [hz] using hd i j (hardyPhysicalSlice S i r s y) 0
  let v := EuclideanSpace.single j (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 :=
    by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hf' := ((L.contDiff.comp hf0).differentiable (by simp) y).hasFDerivAt
  have hf'' : HasFDerivAt (L ∘ f) (fderiv ℝ (L ∘ f) y) (y + (0 : ℝ) • v) := by
    simpa using hf'
  have hh := hf''.comp_hasDerivAt 0 hline
  have hdir := hh.unique (L.hasFDerivAt.comp_hasDerivAt 0 ha)
  have hinner := inner_gradient_left (f := L ∘ f) (x := y) (y := v)
  rw [← hinner, EuclideanSpace.inner_single_right] at hdir
  simpa [v] using hdir

/-- Smooth physical columns approximate each sector H¹ vector together with all
its first directional derivatives in the spin-position `L²` space. -/
theorem sector_smooth_approximation {N : ℕ} (S : Lattice) (f : SpaceSpinL2 S (N+1))
    (hf : sectorMemH1 S f) :
    ∃ (u : ℕ → C(SectorConfig (N+1),ℂ))
      (d : ℕ → Fin (N+1) → Fin 3 → C(SectorConfig (N+1),ℂ)),
      (∀ m, HasSectorPhysicalGradient S (u m) (d m)) ∧
      (∀ m (i : Fin (N+1)) (r : Fin N → Cell × Fin 2) (s : Fin 2),
        ContDiff ℝ ∞ (fun y => u m (i.insertNth (S.lift id y, s) r))) ∧
      Filter.Tendsto (fun m => continuousSectorLp S (u m)) Filter.atTop (nhds f) ∧
      ∀ i j, Filter.Tendsto (fun m => continuousSectorLp S (d m i j))
        Filter.atTop (nhds (hardySectorGradient S f i j)) := by
  refine ⟨fun m => hardyTruncateC S m f, fun m => hardyTruncateGradC S m f,
    fun m => hardyTruncate_hasGradient S m f, fun m i r s => hardyTruncate_smoothSlice S m f i r s, ?_,
    hardyTruncateGrad_tendsto S f hf⟩
  simpa only [hardyTruncate_toLp] using sectorTruncate_tendsto_L2 S f

end ThermalCrystals
