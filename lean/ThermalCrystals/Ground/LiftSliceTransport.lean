import ThermalCrystals.Ground.LiftColumnTransport
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraph

/-! # Transport of joint columns in the two orders of integration

The first variable is outermost in `topZeroSlices` and innermost in
`topZeroOuter`. The same joint representative is used in both orders.
All conclusions concern L² columns, so no pointwise trace is required.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff

universe u v
namespace ThermalCrystals.Ground.LiftRegularity

-- Isolate the product-measure implementation lemmas here.
open private swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

namespace SliceTransport

variable {m n : ℕ} {Q : Type u} {H : Type v}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A change of order preserves the square integrability of the joint row. -/
theorem memLp_swap {f : Space m × Space n → H} (mf : MemLp f 2 volume) :
    MemLp (fun z : Space n × Space m => f z.swap) 2 volume :=
  swap_lp mf

/-- Map each slice before or after forming the joint column. -/
theorem map_slices (I : Q →L[ℝ] H) {f : Space m × Space n → Q}
    (mf : MemLp f 2 volume) :
    (I.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume (topZeroSlices f) =
      topZeroSlices (fun z => I (f z)) := by
  let L := I.compLpL 2 (volume : Measure (Space n))
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (topZeroSlices f), topZeroSlices_ae mf,
    topZeroSlices_ae (I.comp_memLp' mf)] with x e a b
  change L.compLpL 2 volume (topZeroSlices f) x = _
  rw [e]
  apply Lp.ext
  exact ((I.coeFn_compLpL (topZeroSlices f x)).trans (a.mono fun y h => congrArg I h)).trans b.symm

/-- The same map in the transposed order. -/
theorem map_outer (I : Q →L[ℝ] H) {f : Space m × Space n → Q} (mf : MemLp f 2 volume) :
    (I.compLpL 2 (volume : Measure (Space m))).compLpL 2 volume (topZeroOuter f) =
      topZeroOuter (fun z => I (f z)) :=
  map_slices I (memLp_swap mf)

/-- A test in the first variable becomes a fibre map after the transpose. -/
theorem probe_slices {f : Space m × Space n → H} (mf : MemLp f 2 volume)
    {φ : Space m → ℝ} (h : Continuous φ) (c : HasCompactSupport φ) :
    let b : MemLp φ 2 volume := h.memLp_of_hasCompactSupport c
    probe b (topZeroSlices f) = (probe (H := H) b).compLpL 2 volume (topZeroOuter f) :=
  topZero_outer_probe (memLp_swap mf) h c

/-- A bounded action and the two integration orders give the same observation. -/
theorem probe_mapped_slices (A : H →L[ℝ] H) {f : Space m × Space n → H}
    (mf : MemLp f 2 volume) {φ : Space m → ℝ} (h : Continuous φ) (c : HasCompactSupport φ) :
    let b : MemLp φ 2 volume := h.memLp_of_hasCompactSupport c
    probe b ((A.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume (topZeroSlices f)) =
      (probe (H := H) b).compLpL 2 volume
        ((A.compLpL 2 (volume : Measure (Space m))).compLpL 2 volume (topZeroOuter f)) := by
  intro b
  let P : Column m H →L[ℝ] H := probe (H := H) b
  let M : Column m H →L[ℝ] Column m H := A.compLpL 2 (volume : Measure (Space m))
  let J : Column n H →L[ℝ] Column n H := A.compLpL 2 (volume : Measure (Space n))
  exact (ColumnTransport.probe_map (n := m) J b (topZeroSlices f)).trans
    ((congrArg J (probe_slices mf h c)).trans
      (ColumnTransport.intertwine (n := n) P M A (ColumnTransport.probe_comp A b) (topZeroOuter f)))

/-- Equality in the receiver-first order determines the original column. -/
theorem eq_of_outer_eq {f g : Space m × Space n → H} (mf : MemLp f 2 volume)
    (mg : MemLp g 2 volume) (eq : topZeroOuter f = topZeroOuter g) :
    topZeroSlices f = topZeroSlices g := by
  apply topZero_probe_ext
  intro φ hs hc b
  rw [probe_slices mf hs.continuous hc, probe_slices mg hs.continuous hc, eq]

end SliceTransport
end ThermalCrystals.Ground.LiftRegularity
