module

public import ThermalCrystals.CountCalibratedGradientRegion
public import ThermalCrystals.CountCalibratedExteriorChart

/-! # The product chart of every calibrated window

The inside bases with their levels, the exterior bases of the separable trial and a Hilbert basis of
the complement of the fermion space together form a `CalibratedProductChart` of every calibrated
window. Its partition constant for each inside electron is `max 1 (partition constant W β A r)`. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.Interacting
open RegionBlocks Crowding BlockTransport

variable {Λ : Lattice}

/-- The inside count of the region `spinRegion U` is the number of labels in `U`. -/
theorem insideCount_spinRegion (U : Set Cell) {N : ℕ} (x : SectorConfig N) :
    insideCount (spinRegion U) x = (radialCoreLabels U x).card := rfl

namespace CalibratedWindow
open ExteriorMarginal Compression InsideChart
variable {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

section Build
variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

/-- **Inside count of a block vector.** The partial inverse of the block of `n` inside
labels is supported (a.e.) on the configurations with exactly `n` electrons in the
ball. -/
theorem regionCoordinates_B_count (n : Fin (w.D.N + 1)) (F : BlockProd w.D.S w.core Jn n) :
    ∀ᵐ x ∂fermionConfigMeasure w.D.S w.D.N, (w.regionCoordinates Jn hJ).B n F x ≠ 0 →
      (radialCoreLabels (torusBall w.D.S w.D.z w.D.t) x).card = n := by
  have h := ((mem_countSector _ _ _).mp
    (blockB_mem_countSector w.D.S w.measurableSet_core Jn n F)).2
  filter_upwards [h] with x hx h0
  rw [← insideCount_spinRegion, ← hJ n]
  exact hx h0

/-- **The product chart of a calibrated window.** For every choice of representative
blocks, the antisymmetrized region basis built from the inside bases of
`region_inside_chart`, the exterior bases of `exterior_chart_fields` and any Hilbert basis
of the complement of the fermion space is a `CalibratedProductChart` with partition
constant `max 1 (calibratedZ W β A r)`. -/
theorem nonempty_productChart (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N))
    (hJ : ∀ n, (Jn n).card = n) :
    Nonempty (CalibratedProductChart w (max 1 (calibratedZ W β w.D.A w.D.r))) := by
  classical
  have : CompleteSpace (FermionSpace w.D.S w.D.N) :=
    (fermionSpace_isClosed w.D.S w.D.N).completeSpace_coe
  obtain ⟨κ, ψ, level, hκ, hlevel, hpart, hkin⟩ := w.region_inside_chart Jn hJ
  have := hκ
  obtain ⟨ρ, c, -⟩ := exists_hilbertBasis ℂ (FermionSpace w.D.S w.D.N)ᗮ
  obtain ⟨ε, η, lam, hb, hdom, htrial, hpost⟩ :=
    w.exterior_chart_fields (w.regionCoordinates Jn hJ) (w.regionSeparableTrial Jn hJ) ψ c
  have hAK : 0 < w.D.A * w.D.K := mul_pos w.D.hA (by linarith [w.D.hK])
  refine ⟨{
    κ := (Σ n, κ n × ε n) ⊕ ρ
    X := (Σ n, ε n) ⊕ ρ
    u := (w.regionCoordinates Jn hJ).chartBasis ψ η c
    ext := chartExt
    b := chartB lam w.D.p
    b_range := hb
    count := chartCount (fun n : Fin (w.D.N + 1) => (n : ℕ))
    level := chartLevel level
    level_nonneg := chartLevel_nonneg hlevel
    dom := hdom
    trialMarginal := htrial
    postMarginal := hpost
    partition := hpart ε ρ
    kinetic := hkin ε η ρ c
    cap := ?_ }⟩
  rintro (⟨n, k, e⟩ | j) hT
  · have hu : (w.regionCoordinates Jn hJ).chartBasis ψ η c (Sum.inl ⟨n, k, e⟩) =
        (w.regionCoordinates Jn hJ).B n ((w.regionCoordinates Jn hJ).tens n (ψ n k) (η n e)) := by
      rw [(w.regionCoordinates Jn hJ).coe_chartBasis ψ η c]
      rfl
    rw [hu] at hT
    exact w.cap_of_count _ (w.regionCoordinates_B_count Jn hJ n _) hT
  · change ((0 : ℕ) : ℝ) < 2 * (w.D.A * w.D.K)
    rw [Nat.cast_zero]
    linarith

end Build
end CalibratedWindow

/-- **`CalibratedEntropyChart` with `Z = calibratedZ`.** Every calibrated window carries a
product chart whose partition constant per inside particle is
`max 1 (calibratedZ W β A r)`, `calibratedZ W β A r = 2 (1 + 8 (2W+5)² r²/(β π²))³`. The
representative blocks are those of the first `n` labels. -/
theorem calibratedEntropyChart {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ) :
    CalibratedEntropyChart d M β (InsideChart.calibratedZ W β) :=
  fun w => w.nonempty_productChart (prefixBlock w.D.N) (card_prefixBlock w.D.N)

end ThermalCrystals.Interacting
