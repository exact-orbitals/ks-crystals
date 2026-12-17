import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
import ThermalCrystals.Ground.LiftColumnCut

/-! # Localize the two kinetic coordinates before building the matched graph -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground.LiftRegularity
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {n m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Product cutoff in receiver-outer orientation. -/
def topZeroBox (χ : Cutoff n) (η : Cutoff m) (f : Space n × Space m → H) :
    Column m (Column n H) :=
  (tagCutMap χ).compLpL 2 volume (cutColumn η (topZeroOuter f))

theorem topZeroBox_ae (χ : Cutoff n) (η : Cutoff m) {f : Space n × Space m → H}
    (hf : MemLp f 2 volume) :
    ∀ᵐ y ∂(volume : Measure (Space m)), ∀ᵐ x ∂(volume : Measure (Space n)),
      topZeroBox χ η f y x = χ x • η y • f (x,y) := by
  let U := topZeroOuter f
  filter_upwards [(tagCutMap χ).coeFn_compLpL (cutColumn η U), cutColumn_ae η U,
    topZeroOuter_ae hf] with y h₁ h₂ hy
  change topZeroBox χ η f y = cutColumn χ (cutColumn η U y) at h₁
  change cutColumn η U y = η y • U y at h₂
  rw [h₂] at h₁
  filter_upwards [cutColumn_ae χ (η y • U y), Lp.coeFn_smul (η y) (U y), hy] with x hx hs he
  change (η y • U y : Column n H) x = η y • U y x at hs
  change U y x = f (x,y) at he
  rw [h₁, hx, hs, he]

/-- A local form equality suffices on the product of the two supports.
No continuation of that equality across the boundary is assumed. -/
theorem topZeroBox_match (I : F →L[ℝ] H) (χ : Cutoff n) (η : Cutoff m)
    {W : Space n × Space m → F} {f : Space n × Space m → H}
    (hW : MemLp W 2 volume) (hf : MemLp f 2 volume)
    {O : Set (Space n × Space m)} (hO : MeasurableSet O)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (top : (fun z => I (W z)) =ᵐ[volume.restrict O] f) :
    (I.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume (topZeroBox χ η W) =
      topZeroBox χ η f := by
  let μ := (volume : Measure (Space n))
  let ν := (volume : Measure (Space m))
  have sw : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  rw [EventuallyEq, ae_restrict_iff' hO] at top
  have read : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (x,y) ∈ O → I (W (x,y)) = f (x,y) :=
    Measure.ae_ae_of_ae_prod (sw.quasiMeasurePreserving.ae top)
  let T := topZeroBox χ η W
  apply Lp.ext
  filter_upwards [(I.compLpL 2 μ).coeFn_compLpL T, topZeroBox_ae χ η hW,
    topZeroBox_ae χ η hf, read] with y hy hw hu r
  change ((I.compLpL 2 μ).compLpL 2 ν T) y = I.compLpL 2 μ (T y) at hy
  rw [hy]
  apply Lp.ext
  filter_upwards [I.coeFn_compLpL (T y), hw, hu, r] with x hi ht he eq
  change T y x = χ x • η y • W (x,y) at ht
  rw [hi, ht, he, map_smul, map_smul]
  by_cases hx : x ∈ tsupport (⇑χ)
  · by_cases hy' : y ∈ tsupport (⇑η)
    · rw [eq (sub ⟨hx, hy'⟩)]
    · simp only [image_eq_zero_of_notMem_tsupport hy', zero_smul]
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul]

private theorem probe_box_cut (η : Cutoff m) (u : Column m H) {φ : Space m → ℝ}
    (b : MemLp φ 2 volume) (c : MemLp (φ * ⇑η) 2 volume) :
    probe (H := H) b (cutColumn η u) = probe (H := H) c u := by
  rw [probe_apply, probe_apply]
  apply integral_congr_ae
  filter_upwards [cutColumn_ae η u] with y ey
  rw [ey, smul_smul, Pi.mul_apply]

private theorem probe_box (χ : Cutoff n) (η : Cutoff m) (f : Space n × Space m → H)
    {φ : Space m → ℝ} (hφ : Continuous φ) (cφ : HasCompactSupport φ) :
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    let c : MemLp (φ * ⇑η) 2 volume :=
      (hφ.mul η.continuous).memLp_of_hasCompactSupport cφ.mul_right
    probe (H := Column n H) b (topZeroBox χ η f) =
      cutColumn χ (probe (H := Column n H) c (topZeroOuter f)) := by
  intro b c
  let U : Column m (Column n H) := topZeroOuter f
  let A : Column n H →L[ℝ] Column n H := tagCutMap χ
  refine (probe_fiber (n := m) A b (cutColumn η U)).trans ?_
  exact (congrArg A (probe_box_cut η U b c)).trans (tagCutMap_apply χ _)

open private topZeroGraphInner from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraph
attribute [local instance] topZeroGraphInner

set_option maxHeartbeats 650000 in
/-- Build the graph from a preimage of the localized value. The
preimage may be a difference of columns in the form space. -/
theorem topZero_graph_of_box_column (I : F →L[ℝ] H)
    (χ : Cutoff n) (η : Cutoff 3)
    {T : Column 3 (Column n F)} {f : Space n × Phys → H}
    {dx : Fin n → Space n × Phys → H} {dy : Fin 3 → Space n × Phys → H}
    (hf : MemLp f 2 volume)
    (mx : ∀ i, MemLp (dx i) 2 volume) (my : ∀ j, MemLp (dy j) 2 volume)
    (wx : HasMixedWeakGradientX f dx) (wy : HasMixedWeakGradientY f dy)
    (ev : (I.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume T = topZeroBox χ η f) :
    let J := energyValue (n := n) I
    ∃ w : energyGraph 3 J,
      (energyTransverse (n := n) I).compLpL 2 (volume : Measure (Space 3))
        (energyTransverse (n := 3) J w) = T ∧
      (∀ i : Fin n, (energyGradient (n := n) I i).compLpL 2 (volume : Measure (Space 3))
        (energyTransverse (n := 3) J w) =
        topZeroBox (cutDeriv i χ) η f + topZeroBox χ η (dx i)) ∧
      (∀ j : Fin 3, energyGradient (n := 3) J j w =
        topZeroBox χ (cutDeriv j η) f + topZeroBox χ η (dy j)) := by
  refine topZero_graph_of_tested_rows (n := n) (m := 3) I T
    (fun i => topZeroBox (cutDeriv i χ) η f + topZeroBox χ η (dx i))
    (fun j => topZeroBox χ (cutDeriv j η) f + topZeroBox χ η (dy j)) ?_ ?_
  · intro φ hφ cφ b
    let c : MemLp (φ * ⇑η) 2 volume :=
      (hφ.continuous.mul η.continuous).memLp_of_hasCompactSupport cφ.mul_right
    have h := topZero_outer_weakX hf mx wx (hφ.continuous.mul η.continuous) cφ.mul_right
    rw [← probe_fiber (I.compLpL 2 (volume : Measure (Space n))) b T, ev]
    simp only [map_add, probe_box (n := n) (m := 3) (H := H) _ η _ hφ.continuous cφ]
    exact cutColumn_gradient χ (probe (H := Column n H) c (topZeroOuter f))
      (fun i => probe (H := Column n H) c (topZeroOuter (dx i))) h
  · rw [ev]
    have h := cutColumn_gradient η (topZeroOuter f) (fun j => topZeroOuter (dy j))
      (topZero_outer_weakY hf my wy)
    have r := weakGradient_fiber (tagCutMap (H := H) χ) (cutColumn η (topZeroOuter f))
      (fun j => cutColumn (cutDeriv j η) (topZeroOuter f) + cutColumn η (topZeroOuter (dy j))) h
    simpa only [topZeroBox, map_add] using r

end ThermalCrystals.Ground.LiftRegularity
