import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.PhysicalSecondTagSourceTests
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

/-! # The first receiver derivative on a window

A first-letter law identifies the derivative against each compact test.
An independent weak gradient of the empty value then identifies the
same derivative as an L² column. The gradient may come from a graph
or a mixed jet. Neither construction is needed to prove the identity.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
universe u
namespace ThermalCrystals.Ground.LiftRegularity
variable {n : ℕ} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys

/-- The scalar derivative of a single ordered word. Almost every
outer point admits every smooth test supported in the receiver domain. -/
def M1ModeLetter (X : Set (Space n)) (Y : Set Phys)
    (U : List (Fin 3) → Space n × Phys → H) (w : List (Fin 3)) (i : Fin 3) : Prop :=
  ∀ᵐ x ∂(volume : Measure (Space n)).restrict X,
    ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Y →
    (∫ y, yTestDerivative i ψ y • U w (x,y)) = -∫ y, ψ y • U (i::w) (x,y)

/-- Test the first letter by differentiating the entire cut test. -/
theorem M1ModeLetter.test (ξ : Cutoff n) (η : Cutoff 3)
    {X : Set (Space n)} {Y : Set Phys} (hx : MeasurableSet X)
    (sx : tsupport (⇑ξ) ⊆ X) (sy : tsupport (⇑η) ⊆ Y)
    (B : List (Fin 3) → Z → H) (k : Fin 3) (first : M1ModeLetter X Y B [] k)
    {g : Z → H} (mg : MemLp g 2 volume)
    (base : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑ξ) → y ∈ tsupport (⇑η) → g (x,y) = B [] (x,y))
    (V : Column n (Column 3 H))
    (rep : ∀ᵐ x ∂volume, ⇑(V x) =ᵐ[volume] fun y => η y • ξ x • B [k] (x,y))
    {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (b : MemLp φ 2 volume) (d : MemLp (yTestDerivative k (φ * ⇑η)) 2 volume) :
    ∀ᵐ x ∂(volume : Measure (Space n)),
      probe b (V x) = -(ξ x • probe d (topZeroSlices g x)) := by
  unfold M1ModeLetter at first
  let ψ := φ * ⇑η
  let D := yTestDerivative k ψ
  have sub : tsupport ψ ⊆ tsupport (⇑η) := tsupport_mul_subset_right
  have small : tsupport D ⊆ tsupport (⇑η) := (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans sub
  filter_upwards [rep,base,topZeroSlices_ae mg,(ae_restrict_iff' hx).mp first] with x r h e t
  rw [ColumnTransport.probe_weighted b η (ξ x) (fun y => B [k] (x,y)) (V x) r]
  by_cases ix : x ∈ tsupport (⇑ξ)
  · have start : probe d (topZeroSlices g x) = ∫ y, D y • B [] (x,y) := by
      refine ColumnTransport.probe_local d _ (fun y => B [] (x,y)) ?_
      filter_upwards [h,e] with y hy ey iy
      change topZeroSlices g x y = g (x,y) at ey
      exact ey.trans (hy ix (small iy))
    have law : (∫ y, D y • B [] (x,y)) = -∫ y, ψ y • B [k] (x,y) :=
      t (sx ix) ψ (hs.mul η.contDiff) hc.mul_right (sub.trans sy)
    rw [start, law, smul_neg, neg_neg]
  · rw [image_eq_zero_of_notMem_tsupport ix, zero_smul, zero_smul, neg_zero]

set_option maxHeartbeats 800000 in
/-- A graph or jet need only supply the weak derivative of the empty
value. The two minus signs cancel before the result reaches either caller. -/
theorem M1ModeLetter.probe_gradient (ξ : Cutoff n) (η : Cutoff 3)
    {X : Set (Space n)} {Y : Set Phys} (hx : MeasurableSet X)
    (sx : tsupport (⇑ξ) ⊆ X) (sy : tsupport (⇑η) ⊆ Y)
    (B : List (Fin 3) → Z → H) (k : Fin 3) (first : M1ModeLetter X Y B [] k)
    {g : Z → H} (mg : MemLp g 2 volume)
    (base : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑ξ) → y ∈ tsupport (⇑η) → g (x,y) = B [] (x,y))
    (V : Column n (Column 3 H))
    (rep : ∀ᵐ x ∂volume, ⇑(V x) =ᵐ[volume] fun y => η y • ξ x • B [k] (x,y))
    (D : Fin 3 → Column 3 (Column n H))
    (weak : HasHilbertWeakGradientN (topZeroOuter g) (fun i => D i))
    {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (b : MemLp φ 2 volume) (c : MemLp (φ * ⇑η) 2 volume) :
    (probe (H := H) b).compLpL 2 volume V = cutColumn ξ (probe c (D k)) := by
  let ψ := φ * ⇑η
  have sp : ContDiff ℝ ∞ ψ := hs.mul η.contDiff
  have cp : HasCompactSupport ψ := hc.mul_right
  have sd := (yTestDerivative_smooth k sp).continuous
  have cd : HasCompactSupport (yTestDerivative k ψ) := cp.fderiv_apply ℝ (yAxis k)
  have d : MemLp (yTestDerivative k ψ) 2 volume := sd.memLp_of_hasCompactSupport cd
  have mode := M1ModeLetter.test ξ η hx sx sy B k first mg base V rep hs hc b d
  have hit : probe d (topZeroOuter g) = -probe c (D k) := by
    rw [probe_apply, probe_apply]
    exact yProbe_first weak ψ sp cp k
  rw [topZero_outer_probe mg sd cd] at hit
  let a := (probe (H := H) d).compLpL 2 volume (topZeroSlices g)
  have left : (probe b).compLpL 2 volume V = -cutColumn ξ a := by
    apply Lp.ext
    filter_upwards [(probe b).coeFn_compLpL V, Lp.coeFn_neg (cutColumn ξ a),
      cutColumn_ae ξ a, (probe d).coeFn_compLpL (topZeroSlices g), mode] with x e h f l q
    change a x = probe d (topZeroSlices g x) at l
    change (-cutColumn ξ a) x = -(cutColumn ξ a x) at h
    rw [e, h, f, l, q]
  have eq : a = -probe c (D k) := hit
  rw [left]
  change -(tagCutMap ξ a) = tagCutMap ξ (probe c (D k))
  rw [eq, map_neg, neg_neg]

end ThermalCrystals.Ground.LiftRegularity
