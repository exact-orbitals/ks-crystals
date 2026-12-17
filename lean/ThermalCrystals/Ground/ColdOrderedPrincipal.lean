import ThermalCrystals.Ground.ColdObservedJet
import ThermalCrystals.Ground.ColdOrderedPlateau
import ThermalCrystals.Ground.ColdPairXDrift
import ThermalCrystals.Ground.LiftModeTerms

/-! # The localized X principal operator at the root and first letters

Probe the Y column with the final Y cutoff. The temporary X cutoff
is kept on the graph until the X test lies inside its plateau.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B
local notation:max "V" I:max => energyValue (n := n) I
local notation "Joint" => Column 3 (Column n H)

/-- The same Y test acts on the source and the graph value. -/
private theorem principalRead (J B : H →L[ℝ] H) (η : Cutoff 3)
    {ψ : Phys → ℝ} (hs : Continuous ψ) (hc : HasCompactSupport ψ)
    (b : MemLp ψ 2 volume) (d : MemLp (ψ * ⇑η) 2 volume) (u : Joint) :
    (probe (H := H) b).compLpL 2 volume
      ((obs B).compLpL 2 volume (sourceOrder (cutColumn η ((obsX J).compLpL 2 volume u)))) =
      (obsX (B.comp J)) (probe d u) := by
  refine (observedYProbe B hs hc b (cutColumn η ((obsX J).compLpL 2 volume u))).trans ?_
  rw [ColumnTransport.probe_cut η b d, ColumnTransport.probe_map, fiber_comp]

/-- Project both the receiver value and its shifted source using the same Y test.
The X maps A and R act on the very same representative. -/
private theorem principalProjections (J B : H →L[ℝ] H) (χ ξ : Cutoff n) (η : Cutoff 3)
    (A R : E →L[ℝ] Column n H) (c : ℝ) (t : Column 3 E) (U : Joint)
    (value : U = (obs A) t) (p : Column n (Column 3 H))
    (hit : p = sourceOrder (maskedReceiver J ξ η U))
    {ψ : Phys → ℝ} (hs : Continuous ψ) (hc : HasCompactSupport ψ)
    (b : MemLp ψ 2 volume) (d : MemLp (ψ * ⇑η) 2 volume) :
    let D := probe (H := H) b
    let z := probe (H := E) d t
    let F := (obs R) t + c • U
    (obsX (B.comp J)) (cutColumn ξ (A z)) = (obsX D) ((obsX (obs B)) p) ∧
    (obsX D) (cutColumn χ ((obsX (obs B)) (sourceOrder
      (cutColumn η ((obs (obsX J)) F))))) =
      cutColumn χ ((obsX (B.comp J)) (R z + c • A z)) := by
  intro D z F
  let K := tagCutMap (H := H) ξ
  let P := probe (H := Column n H) d
  have vz : P U = A z := (congrArg P value).trans (ColumnTransport.probe_map A d t)
  constructor
  · have cut : P ((obs K) U) = cutColumn ξ (A z) :=
      (ColumnTransport.probe_map K d U).trans (congrArg K vz)
    exact ((congrArg (obsX D) (congrArg (obsX (obs B)) hit)).trans
      ((principalRead J B η hs hc b d ((obs K) U)).trans
        (congrArg (obsX (B.comp J)) cut))).symm
  · have force : P F = R z + c • A z :=
      (map_add P ((obs R) t) (c • U)).trans (congrArg₂ (· + ·)
        (ColumnTransport.probe_map R d t) ((map_smul P c U).trans (congrArg (c • ·) vz)))
    let W := sourceOrder (cutColumn η ((obs (obsX J)) F))
    exact (cutColumn_compLp D χ ((obsX (obs B)) W)).trans
      (congrArg (cutColumn (H := H) χ)
        ((principalRead J B η hs hc b d F).trans (congrArg (obsX (B.comp J)) force)))

/-- Compare two X graphs under an arbitrary observation D before specializing
its domain to Y columns. The wider cutoff disappears on the X test. -/
private theorem principalComparison {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (I : Q →L[ℝ] H) (K : H →L[ℝ] H) (D : Y →L[ℝ] H)
    (χ ξ : Cutoff n) (κ c : ℝ) (hn : 2 < n)
    (Rₓ : energyGraph n I →L[ℝ] Column n H)
    (law : ∀ v : energyGraph n I, ⇑(Rₓ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    {Ω : Set (Space n)} (ho : IsOpen Ω)
    (sub : tsupport (⇑χ) ⊆ Ω) (flat : ∀ x ∈ Ω, ξ x = 1)
    (z : energyGraph n I) (X : E →L[ℝ] Y) (P : Y →L[ℝ] Y) (w : energyGraph n X)
    (hit : (obsX K) (cutColumn ξ (energyValue I z)) = (obsX D) ((obsX P) (energyValue X w))) :
    cutColumn χ ((obsX K) (Rₓ z + c • energyValue I z)) =
      (obsX D) (cutColumn χ (m1ModeOrdinary X P w κ c)) := by
  obtain ⟨T, jet, val⟩ := observedEnergyJet X P w
  let y := cutEnergy I ξ z
  have value : (obsX K) (energyValue I y) = (obsX D) (jetColumn (T [])) :=
    (congrArg (obsX K) (cutEnergy_value I ξ z)).trans (hit.trans (congrArg (obsX D) val))
  have grad := measuredGradient K D (energyValue I y)
    (fun i => energyGradient I i y) (energyValue_gradient I y) jet value
  refine topZero_probe_ext (m := n) (H := H) ?_
  intro φ hφ cφ a
  have h : MemLp (φ * ⇑χ) 2 volume :=
    (hφ.continuous.mul χ.continuous).memLp_of_hasCompactSupport cφ.mul_right
  have inside : tsupport (φ * ⇑χ) ⊆ Ω := tsupport_mul_subset_right.trans sub
  have drift := pairXDriftProbe I K D ξ z κ c hn Rₓ law jet ⟨value, grad⟩ ho flat h inside
  rw [ColumnTransport.probe_map K h, probeOnPlateau ξ h (fun x hx => flat x (inside hx))] at drift
  rw [cutColumn_compLp D χ, ColumnTransport.probe_cut χ a h, ColumnTransport.probe_cut χ a h,
    ColumnTransport.probe_map K h, ColumnTransport.probe_map D h, drift]
  apply congrArg D
  rw [m1ModeOrdinary, m1_mode_x_drift hn κ X P w jet val, val, map_add, map_smul,
    probeJetColumn h (jet.memLp [] (by simp)), probe_apply]

/-- The scalar shift c is C + ζ²/2. The κ²/2 shift already belongs to the X drift. -/
theorem localizedXPrincipal (I : Q →L[ℝ] H) (J B : H →L[ℝ] H)
    (χ ξ : Cutoff n) (η : Cutoff 3) (κ c : ℝ) (hn : 2 < n)
    (Rₓ : energyGraph n I →L[ℝ] Column n H)
    (law : ∀ v : energyGraph n I, ⇑(Rₓ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    {Ω : Set (Space n)} (ho : IsOpen Ω)
    (sub : tsupport (⇑χ) ⊆ Ω) (flat : ∀ x ∈ Ω, ξ x = 1)
    (u : energyGraph 3 (V I)) (X : E →L[ℝ] Column 3 H) (w : energyGraph n X)
    (hit : energyValue X w = sourceOrder (maskedReceiver J ξ η (energyValue (V I) u))) :
    let t := energyTransverse (V I) u
    let F := Rₓ.compLpL 2 volume t + c • energyValue (V I) u
    cutColumn χ ((obs B).compLpL 2 volume
      (sourceOrder (cutColumn η ((obsX J).compLpL 2 volume F)))) =
      cutColumn χ (m1ModeOrdinary X (obs B) w κ c) := by
  intro t F
  refine ColumnTransport.ext_of_inner_probes (n := n) (m := 3) (H := H) ?_
  intro ψ hs hc b
  have d : MemLp (ψ * ⇑η) 2 volume :=
    (hs.continuous.mul η.continuous).memLp_of_hasCompactSupport hc.mul_right
  have reads := principalProjections J B χ ξ η (V I) Rₓ c t (energyValue (V I) u)
    (energyValue_apply (n := 3) (V I) u) (energyValue X w) hit hs.continuous hc b d
  exact reads.2.trans (principalComparison I (B.comp J) (probe (H := H) b) χ ξ κ c hn Rₓ law
    ho sub flat (probe (H := energyGraph n I) d t) X (obs B) w reads.1)

/-- Only the principal and radial contributions share the observation K. -/
private theorem observedSourceSplit {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (L : Column 3 H →ₗ[ℝ] Z) (W : Q →L[ℝ] H) (K : H →L[ℝ] H)
    (t : Column 3 Q) (f G R : Column 3 H) {a b : Z}
    (external : L f = a) (motion : L ((obs K) ((obs W) t + G)) = b) :
    L (observedSourceRow W K t f (G - R)) = a + b - L ((obs K) R) := by
  rw [observedSourceRow, ← add_sub_assoc, map_sub (obs K), ← add_sub_assoc,
    map_sub L, map_add L, external, motion]

/-- The external term needs only the two cutoffs, even before identifying its jet. -/
private theorem cutObservedSourceSplit (J B : H →L[ℝ] H) (χ : Cutoff n) (η : Cutoff 3)
    (W : Q →L[ℝ] Column n H) (t : Column 3 Q) (Y : Space n × Phys → H)
    (G R : Joint) {b : Column n (Column 3 H)}
    (motion : cutColumn χ ((obsX (obs B))
      (sourceOrder (cutColumn η ((obs (obsX J)) ((obs W) t + G))))) = b) :
    cutColumn χ ((obsX (obs B)) (sourceOrder (cutColumn η
      (observedSourceRow W (obsX J) t (topZeroOuter Y) (G - R))))) =
      (obsX (obs B)) (sourceOrder (topZeroBox χ η Y)) + b -
      cutColumn χ ((obsX (obs B)) (sourceOrder (cutColumn η ((obs (obsX J)) R)))) := by
  let L : Joint →ₗ[ℝ] Column n (Column 3 H) :=
    (tagCutMap (H := Column 3 H) χ).toLinearMap.comp
      ((obsX (obs B)).toLinearMap.comp
        ((sourceOrder (n := n) (H := H)).comp (tagCutMap (H := Column n H) η).toLinearMap))
  let y : Joint := cutColumn η (topZeroOuter Y)
  have external : L (topZeroOuter Y) = (obsX (obs B)) (sourceOrder (topZeroBox χ η Y)) :=
    (cutColumn_compLp (obs B) χ (sourceOrder y)).symm.trans
      (congrArg (obsX (obs B)) (sourceOrder_cutX χ y).symm)
  exact observedSourceSplit (Q := Q) (H := Column n H) (Z := Column n (Column 3 H))
    L W (obsX J) t (topZeroOuter Y) G R (b := b) external motion

/-- Use u = s.root or u = s.first k. The external column keeps its
own mask. R is the remaining Y contribution in the original order. -/
theorem orderedPrincipalSplit (I : Q →L[ℝ] H) (J B : H →L[ℝ] H)
    (χ ξ : Cutoff n) (η : Cutoff 3) (κ c : ℝ) (hn : 2 < n)
    (Rₓ : energyGraph n I →L[ℝ] Column n H)
    (law : ∀ v : energyGraph n I, ⇑(Rₓ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    {Ω : Set (Space n)} (ho : IsOpen Ω)
    (sub : tsupport (⇑χ) ⊆ Ω) (flat : ∀ x ∈ Ω, ξ x = 1)
    (u : energyGraph 3 (V I)) (X : E →L[ℝ] Column 3 H) (w : energyGraph n X)
    (hit : energyValue X w = sourceOrder (maskedReceiver J ξ η (energyValue (V I) u)))
    (Y : Space n × Phys → H) (R : Joint) :
    cutColumn χ ((obs B).compLpL 2 volume (sourceOrder
      (cutColumn η (rowChartSourceWith I J Rₓ ξ u Y (c • energyValue (V I) u - R))))) =
      (obs B).compLpL 2 volume (sourceOrder (topZeroBox χ η Y)) +
      cutColumn χ (m1ModeOrdinary X (obs B) w κ c) -
      cutColumn χ ((obs B).compLpL 2 volume
        (sourceOrder (cutColumn η ((obsX J).compLpL 2 volume R)))) := by
  let G : Joint := c • energyValue (V I) u
  have plateau := orderedPlateau I B J Rₓ χ ξ η ho sub flat u Y (G - R)
  have motion := localizedXPrincipal I J B χ ξ η κ c hn Rₓ law ho sub flat u X w hit
  exact plateau.trans (cutObservedSourceSplit (Q := energyGraph n I) J B χ η Rₓ
    (energyTransverse (V I) u) Y G R (b := cutColumn χ (m1ModeOrdinary X (obs B) w κ c)) motion)

end ThermalCrystals.Ground.ColdGain
