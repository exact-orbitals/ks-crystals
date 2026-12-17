import ThermalCrystals.Ground.LiftCutoffPlateau
import ThermalCrystals.Ground.ColdChartSource
import ThermalCrystals.Ground.ColdPairScalarRead
import ThermalCrystals.Ground.LiftChartCommutator

/-! # The two temporary cutoffs in the physical source

Test the Y-outer source in its original order. The X and Y commutators
vanish for the same reason. Keep the radial sum intact for the one
integration by parts that gives its sign.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In either coordinate, the test sees neither derivative of the temporary cutoff. -/
theorem probeChartError {n : ℕ} (I : Q →L[ℝ] H) (χ : Cutoff n) {φ : Space n → ℝ}
    (a : MemLp φ 2 volume) (flat : ∀ x ∈ tsupport φ, ⇑χ =ᶠ[𝓝 x] fun _ => (1 : ℝ))
    (u : energyGraph n I) : probe a (chartError I χ u) = 0 := by
  rw [chartError, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have vanish (η : Cutoff n)
      (zero : ∀ x ∈ tsupport φ, ⇑η =ᶠ[𝓝 x] fun _ => (0 : ℝ)) (v : Column n H) :
      probe a (cutColumn η v) = 0 := by
    refine (ColumnTransport.probe_local a (cutColumn η v) (fun _ => (0 : H)) ?_).trans (by simp)
    filter_upwards [cutColumn_ae η v] with x h hx
    rw [h, (zero x hx).eq_of_nhds, zero_smul]
  have first (x : Space n) (hx : x ∈ tsupport φ) := cutDeriv_eventuallyEq_zero χ i (flat x hx)
  have second (x : Space n) (hx : x ∈ tsupport φ) := cutDeriv_eventuallyEq_zero (cutDeriv i χ) i (first x hx)
  rw [map_add, map_smul, vanish _ first, vanish _ second, smul_zero, add_zero]

variable {m : ℕ} {φ : Space m → ℝ} {τ : Phys → ℝ}

/-- The same plateau removes the X cutoff from the source and the external box. -/
private theorem probeXCut (ξ : Cutoff m) (a : MemLp φ 2 volume) (d : MemLp τ 2 volume)
    (flat : ∀ x ∈ tsupport φ, ξ x = 1) (u : Column 3 (Column m H)) :
    probe a (probe d ((tagCutMap (H := H) ξ).compLpL 2 volume u)) = probe a (probe d u) :=
  (congrArg (probe (H := H) a) (ColumnTransport.probe_map (tagCutMap (H := H) ξ) d u)).trans
    (probeOnPlateau ξ a flat (probe d u))

private theorem probeRowChart (I : Q →L[ℝ] H) (J : H →L[ℝ] H)
    (Rₓ : energyGraph m I →L[ℝ] Column m H)
    (ξ : Cutoff m) (a : MemLp φ 2 volume) (d : MemLp τ 2 volume)
    (flat : ∀ x ∈ tsupport φ, ⇑ξ =ᶠ[𝓝 x] fun _ => (1 : ℝ))
    (w : energyGraph 3 (energyValue (n := m) I)) (Y : Space m × Phys → H)
    (G : Column 3 (Column m H)) :
    probe a (probe d (rowChartSourceWith I J Rₓ ξ w Y G)) =
      probe a (probe d (rowSourceWith I J Rₓ w Y G)) := by
  let A := probe (H := H) a
  let P := A.comp (probe (H := Column m H) d)
  let X := tagCutMap (H := H) ξ
  let E := (J.compLpL 2 (volume : Measure (Space m))).comp (topZeroChartErrorMap I ξ)
  let t := energyTransverse (energyValue (n := m) I) w
  let z := probe (H := energyGraph m I) d t
  let r := rowSourceWith I J Rₓ w Y G
  have error : A (topZeroChartErrorMap I ξ z) = 0 :=
    (congrArg A (topZeroChartErrorMap_apply I ξ z)).trans (probeChartError I ξ a flat z)
  have vanish : P (E.compLpL 2 volume t) = 0 :=
    (congrArg A (ColumnTransport.probe_map E d t)).trans
      ((ColumnTransport.probe_map J a (topZeroChartErrorMap I ξ z)).trans
        ((congrArg J error).trans (map_zero J)))
  have keep := probeXCut ξ a d (fun x h => (flat x h).eq_of_nhds) r
  exact (map_sub P (X.compLpL 2 volume r) (E.compLpL 2 volume t)).trans
    ((congrArg₂ (· - ·) keep vanish).trans (sub_zero _))

/-- Probe the two drift terms before instantiating the fibre with an X column. -/
private theorem probeMotion (V R : Q →L[ℝ] H) (ζ C : ℝ) (d : MemLp τ 2 volume)
    (w : energyGraph 3 V) :
    let z := probe d (energyTransverse V w)
    let D := ∑ t, secondTagDriftMap ζ t [] (energyGradient V t w)
    probe d (R.compLpL 2 volume (energyTransverse V w) + principalSecondTag V ζ C w) =
      R z + (C+ζ^2/2) • V z - probe d D := by
  intro z D
  let B := probe (H := H) d
  let c := C+ζ^2/2
  have split : principalSecondTag V ζ C w = c • energyValue V w - D := by
    simp only [principalSecondTag, c, D, _root_.sub_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply]
  have val : B (energyValue V w) = V z :=
    (congrArg B (energyValue_apply V w)).trans (ColumnTransport.probe_map V d (energyTransverse V w))
  have shift : B (c • energyValue V w) = c • V z :=
    (map_smul B c (energyValue V w)).trans (congrArg (c • ·) val)
  have force : B (principalSecondTag V ζ C w) = c • V z - B D :=
    (congrArg B split).trans ((map_sub B (c • energyValue V w) D).trans
      (congrArg (· - B D) shift))
  have drift := ColumnTransport.probe_map R d (energyTransverse V w)
  exact (map_add B (R.compLpL 2 volume (energyTransverse V w)) (principalSecondTag V ζ C w)).trans
    ((congrArg₂ (· + ·) drift force).trans (add_sub_assoc _ _ _).symm)

/-- Only the external source already carries the spectator mask.
The shift coming from the Y operator is added to the X operator once. -/
theorem probeChartSource (I : Q →L[ℝ] H) (J : H →L[ℝ] H)
    (Rₓ : energyGraph m I →L[ℝ] Column m H) (ζ C : ℝ)
    (ξ : Cutoff m) (padY : Cutoff 3) (a : MemLp φ 2 volume) (d : MemLp τ 2 volume)
    (flatX : ∀ x ∈ tsupport φ, ⇑ξ =ᶠ[𝓝 x] fun _ => (1 : ℝ))
    (flatY : ∀ y ∈ tsupport τ, ⇑padY =ᶠ[𝓝 y] fun _ => (1 : ℝ))
    (w v : energyGraph 3 (energyValue (n := m) I)) (Y : Space m × Phys → H) :
    let V := energyValue (n := m) I
    let z := probe d (energyTransverse V w)
    let D := ∑ t, secondTagDriftMap ζ t [] (energyGradient V t w)
    probe a (probe d (cutColumn padY (chartSourceWith I J Rₓ ζ C ξ w Y) - chartError V padY v)) =
      probe a (probe d (topZeroBox ξ padY Y)) +
      J (probe a (Rₓ z + (C+ζ^2/2) • energyValue I z)) -
      J (probe a (probe d D)) := by
  intro V z D
  have fx : ∀ x ∈ tsupport φ, ξ x = 1 := fun x h => (flatX x h).eq_of_nhds
  have fy : ∀ y ∈ tsupport τ, padY y = 1 := fun y h => (flatY y h).eq_of_nhds
  let A := probe (H := H) a
  let B := probe (H := Column m H) d
  let P := A.comp B
  let K := J.compLpL 2 (volume : Measure (Space m))
  let S := chartSourceWith I J Rₓ ζ C ξ w Y
  let G := principalSecondTag V ζ C w
  let M := Rₓ.compLpL 2 volume (energyTransverse V w) + G
  let U := Rₓ z + (C+ζ^2/2) • V z
  have drop : B (cutColumn padY S - chartError V padY v) = B S :=
    (map_sub B (cutColumn padY S) (chartError V padY v)).trans
      ((congrArg₂ (· - ·) (probeOnPlateau padY d fy S)
        (probeChartError V padY d flatY v)).trans (sub_zero _))
  have box : P (topZeroBox ξ padY Y) = P (topZeroOuter Y) :=
    (probeXCut ξ a d fx (cutColumn padY (topZeroOuter Y))).trans
      (congrArg A (probeOnPlateau padY d fy (topZeroOuter Y)))
  have motion : P (K.compLpL 2 volume M) = J (A U) - J (A (B D)) :=
    (congrArg A (ColumnTransport.probe_map K d M)).trans
      ((ColumnTransport.probe_map J a (B M)).trans
        ((congrArg (J.comp A) (probeMotion V Rₓ ζ C d w)).trans
          (map_sub (J.comp A) U (B D))))
  refine (congrArg A drop).trans ((probeRowChart I J Rₓ ξ a d flatX w Y G).trans ?_)
  exact (map_add P (topZeroOuter Y) (K.compLpL 2 volume M)).trans
    ((congrArg₂ (· + ·) box.symm motion).trans (add_sub_assoc _ _ _).symm)

end ThermalCrystals.Ground.ColdGain
