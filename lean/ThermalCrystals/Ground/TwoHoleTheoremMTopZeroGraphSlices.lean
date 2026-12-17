import ThermalCrystals.Ground.LiftJointColumns
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraph
import ThermalCrystals.Ground.TwoHoleTheoremMTensorTest
import ThermalCrystals.Ground.TwoHoleLogShellTrace

/-! # The same kinetic column in the two orders of integration -/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff

namespace ThermalCrystals.Ground.LiftRegularity
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private mixedWeakY_swap from ThermalCrystals.Ground.TwoHoleLogShellTrace

variable {n m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem swap_lp {f : Space n × Space m → H} (hf : MemLp f 2 volume) :
    MemLp (fun z : Space m × Space n => f z.swap) 2 volume := by
  have sw : MeasurePreserving Prod.swap
      ((volume : Measure (Space m)).prod (volume : Measure (Space n)))
      ((volume : Measure (Space n)).prod (volume : Measure (Space m))) :=
    Measure.measurePreserving_swap
  exact hf.comp_measurePreserving sw

/-- The actual joint representative, read receiver first. -/
def topZeroOuter (f : Space n × Space m → H) : Column m (Column n H) :=
  topZeroSlices (fun z : Space m × Space n => f z.swap)

theorem topZeroOuter_ae {f : Space n × Space m → H} (hf : MemLp f 2 volume) :
    ∀ᵐ y ∂(volume : Measure (Space m)), ⇑(topZeroOuter f y) =ᵐ[volume] fun x => f (x,y) :=
  topZeroSlices_ae (swap_lp hf)

private theorem outer_product {f : Space n × Space m → H} (hf : MemLp f 2 volume)
    {ψ : Space n → ℝ} {φ : Space m → ℝ} (hψ : Continuous ψ) (cψ : HasCompactSupport ψ)
    (hφ : Continuous φ) (cφ : HasCompactSupport φ) :
    let a : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport cψ
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    probe b (probe a (topZeroSlices f)) = ∫ z, (ψ z.1 * φ z.2) • f z := by
  intro a b
  have hi : Integrable (fun z => (ψ z.1 * φ z.2) • f z)
      ((volume : Measure (Space n)).prod (volume : Measure (Space m))) :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (show Continuous (twoHoleTheoremMTensor ψ φ) from
        (hψ.comp continuous_fst).mul (hφ.comp continuous_snd))
      (twoHoleTheoremMTensor_compact cψ cφ)
  let L := probe (H := H) b
  refine (probe_fiber L a (topZeroSlices f)).symm.trans ?_
  refine Eq.trans ?_ (integral_prod _ hi).symm
  rw [probe_apply]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL (topZeroSlices f), topZeroSlices_ae hf] with x hx rx
  change L.compLpL 2 volume (topZeroSlices f) x = probe b (topZeroSlices f x) at hx
  rw [hx, probe_apply, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [rx] with y hy
  change topZeroSlices f x y = f (x, y) at hy
  rw [hy, smul_smul]

/-- Changing the order of the columns commutes with a fixed receiver
test in the ambient space, without a pointwise X trace. -/
theorem topZero_outer_probe {f : Space n × Space m → H} (hf : MemLp f 2 volume)
    {φ : Space m → ℝ} (hφ : Continuous φ) (cφ : HasCompactSupport φ) :
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    probe b (topZeroOuter f) = (probe (H := H) b).compLpL 2 volume (topZeroSlices f) := by
  intro b
  apply topZero_probe_ext
  intro ψ hψ cψ a
  rw [probe_fiber]
  refine (outer_product (swap_lp hf) hφ cφ hψ.continuous cψ).trans
    (Eq.trans ?_ (outer_product hf hψ.continuous cψ hφ cφ).symm)
  refine Eq.trans ?_ (integral_prod_swap
    (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space m)))
    (fun z => (ψ z.1 * φ z.2) • f z))
  apply integral_congr_ae
  filter_upwards with z
  change (φ z.1 * ψ z.2) • f z.swap = (ψ z.2 * φ z.1) • f z.swap
  rw [mul_comm]

private theorem weak_slices {f : Space n × Space m → H} {g : Fin n → Space n × Space m → H}
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume) (weak : HasMixedWeakGradientX f g) :
    HasHilbertWeakGradientN (topZeroSlices f) (fun i => topZeroSlices (g i)) :=
  SliceTransport.gradient hf hg weak

theorem topZero_outer_weakX {f : Space n × Space m → H} {g : Fin n → Space n × Space m → H}
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume) (weak : HasMixedWeakGradientX f g)
    {φ : Space m → ℝ} (hφ : Continuous φ) (cφ : HasCompactSupport φ) :
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    HasHilbertWeakGradientN (n := n) (H := H)
      (⇑(probe (H := Column n H) b (topZeroOuter f)))
      (fun i => ⇑(probe (H := Column n H) b (topZeroOuter (g i)))) := by
  intro b
  have ev (u : Space n × Space m → H) (hu : MemLp u 2 volume) :
      probe b (topZeroOuter u) = (probe (H := H) b).compLpL 2 volume (topZeroSlices u) :=
    topZero_outer_probe hu hφ cφ
  have eq (i) := ev (g i) (hg i)
  simp_rw [ev f hf, eq]
  exact weakGradient_fiber (probe (H := H) b) (topZeroSlices f) (fun i => topZeroSlices (g i))
    (weak_slices hf hg weak)

theorem topZero_outer_weakY {f : Space n × Phys → H} {g : Fin 3 → Space n × Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume) (weak : HasMixedWeakGradientY f g) :
    HasHilbertWeakGradientN (topZeroOuter f) (fun i => topZeroOuter (g i)) :=
  weak_slices (swap_lp hf) (fun i => swap_lp (hg i)) (mixedWeakY_swap weak)

end ThermalCrystals.Ground.LiftRegularity
