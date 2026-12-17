import ThermalCrystals.Ground.LiftCutoffPlateau
import ThermalCrystals.Ground.ColdPairChart
import ThermalCrystals.Ground.ColdPairRadial
import ThermalCrystals.Ground.ColdPairResponse

/-! # The ordinary part of the physical ordered-pair equation

One compact test reads all three terms. Two Y derivatives move to the
external and X data. Only the outer derivative moves to the radial
product, producing a positive flux against the remaining gradient.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space m)) B
local notation "IdH" => ContinuousLinearMap.id ℝ H
local notation "Word" => List (Fin 3)

private theorem graphPair (I : Q →L[ℝ] H) {τ : Phys → ℝ}
    (st : ContDiff ℝ ∞ τ) (ct : HasCompactSupport τ) (d : MemLp τ 2 volume)
    (θ : Q) (v : Column 3 H) :
    inner ℝ v (energyValue I (yGraphTest I τ st ct θ)) = inner ℝ (probe d v) (I θ) := by
  rw [graphTestPair, probe_apply]
  rfl

private theorem orderedProbe (P : H →L[ℝ] H) {φ : Space m → ℝ} (a : MemLp φ 2 volume)
    {η : Cutoff 3} {j k : Fin 3} (p : PairTest η j k) (u : Column 3 (Column m H)) :
    probe p.mem₂ (probe a ((obs P).compLpL 2 volume (SliceTransport.inXOrder u))) =
      P (probe a (probe p.mem₂ u)) := by
  exact (ColumnTransport.probe_map (probe (H := H) p.mem₂) a
    ((obsX (obs P)) (SliceTransport.inXOrder u))).symm.trans
    ((congrArg (probe (H := H) a) (observedYProbe P p.smooth₂.continuous p.compact₂ p.mem₂ u)).trans
      (ColumnTransport.probe_map P a (probe (H := Column m H) p.mem₂ u)))

/-- The radial drift on the original Y column is tested before transposition. -/
private theorem radialResponse (I : Q →L[ℝ] H) (B : Column m H →L[ℝ] H)
    (padY η : Cutoff 3) (flat : ∀ y ∈ tsupport (⇑η), padY y = 1)
    (ζ : ℝ) (j k : Fin 3) {φ : Space m → ℝ} (a : MemLp φ 2 volume)
    (v : Fin 3 → Column 3 (Column m H)) (f : Fin 3 → Column m (Column 3 H))
    (g : Fin 3 → Column m (energyGraph 3 IdH))
    (read : ∀ t, (obsX (energyValue (n := 3) IdH)) (g t) = f t)
    (same : ∀ t, cutColumn padY ((obs B) (v t)) = cutColumn padY (probe a (f t)))
    (p : PairTest η j k) (θ : Q) :
    let D := ∑ t, secondTagDriftMap ζ t [] (v t)
    let d := pairDriftColumn ζ k g
    (-inner ℝ (B (probe p.mem₂ D)) (I θ)) =
      inner ℝ (probe a d)
        (energyGradient I j (cutEnergy I η (yGraphTest I p.ψ p.smooth p.compact θ))) := by
  intro D d
  have shift : probe p.mem₂ (cutColumn padY (∑ t, secondTagDriftMap ζ t [] ((obs B) (v t)))) =
      B (probe p.mem₂ D) := by
    rw [← pairRadialObservation B padY ζ v, ColumnTransport.probe_map,
      probeOnPlateau padY p.mem₂ (fun y h => flat y (p.support h))]
  -- Test the column before bringing in the graph-valued radial flux.
  let y := cutColumn padY (∑ t, secondTagDriftMap ζ t [] ((obs B) (v t)))
  have tested := (graphPair I p.smooth₂ p.compact₂ p.mem₂ θ y).trans
    (congrArg (fun h : H => inner ℝ h (I θ)) shift)
  exact (congrArg Neg.neg tested.symm).trans
    (pairRadialProbe I padY η flat ζ j k a (fun t => (obs B) (v t))
      f g read same p.smooth p.compact θ)

omit [CompleteSpace H] in
/-- Subtract the kinetic test from the X term. The negative radial pairing
is already the positive flux in the tested equation. -/
private theorem ordinaryPairing (P : H →L[ℝ] H) (D : Column 3 H →L[ℝ] H) (θ : H)
    {u v : Column 3 H} {s e x y a b : H} {flux : ℝ}
    (observed : D u = P s) (chart : s = e + x - y)
    (external : P e = a) (motion : P x - (1/2 : ℝ) • D v = b)
    (radial : -inner ℝ (P y) θ = flux) :
    inner ℝ (D (u - (1/2 : ℝ) • v)) θ = inner ℝ a θ + inner ℝ b θ + flux := by
  rw [map_sub, map_smul, observed, chart, map_sub, map_add, external, sub_right_comm,
    add_sub_assoc, motion, inner_sub_left, inner_add_left, sub_eq_add_neg, radial]

/-- This is the source read needed after testing the padded root equation.
The same measured kinetic jet supplies the drift and its first X derivatives. -/
theorem pairOrdinaryProbe (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (J P : H →L[ℝ] H) (ξ : Cutoff m) (padY η : Cutoff 3) (κ ζ C : ℝ) (hm : 2 < m)
    (Rₓ : energyGraph m I →L[ℝ] Column m H)
    (law : ∀ v : energyGraph m I, ⇑(Rₓ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    (j k : Fin 3)
    {q : Column 3 (Column m H)} (s : YSeed I q)
    (v : energyGraph 3 (energyValue (n := m) I))
    (X : E →L[ℝ] Column 3 H) (r : energyGraph m X)
    (root : energyValue X r = seedColumn I J ξ padY s [])
    {T : List (Fin m) → Space m → Column 3 H} (jet : IsHilbertSobolevJet 1 T)
    (hit : (obs P).compLpL 2 volume (seedColumn I J ξ η s [j,k]) = jetColumn (T []))
    (Y : Space m × Phys → H) {n : ℕ} {U : List (Fin m) → Word → Space m × Phys → H}
    (source : IsMixedSobolevJet n 2 U)
    (box : (obsX P).compLpL 2 volume (topZeroBox ξ padY Y) = topZeroBox ξ padY (U [] []))
    (f : Fin 3 → Column m (Column 3 H)) (g : Fin 3 → Column m (energyGraph 3 IdH))
    (read : ∀ t, (obsX (energyValue (n := 3) IdH)) (g t) = f t)
    {Ω : Set (Space m)} {O : Set Phys} (ho : IsOpen Ω) (flatX : ∀ x ∈ Ω, ξ x = 1)
    (hO : IsOpen O) (flatY : ∀ y ∈ O, padY y = 1) (inside : tsupport (⇑η) ⊆ O)
    {φ : Space m → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (a : MemLp φ 2 volume) (sub : tsupport φ ⊆ Ω)
    (same : ∀ t, cutColumn padY ((obs ((P.comp J).comp (probe (H := H) a)))
      (energyGradient (energyValue (n := m) I) t s.root)) = cutColumn padY (probe a (f t)))
    (p : PairTest η j k) (θ : Q) :
    let V := energyValue (n := m) I
    let S := cutColumn padY (chartSourceWith I J Rₓ ζ C ξ s.root Y) - chartError V padY v
    let G := (obs P).compLpL 2 volume (SliceTransport.inXOrder S)
    let t := yGraphTest I p.ψ p.smooth p.compact θ
    let d := pairDriftColumn ζ k g
    inner ℝ (probe a G - (1/2 : ℝ) • (obs P) (xProbeKinetic X φ hx cx r))
        (energyValue I (yGraphTest I p.τ p.smooth₂ p.compact₂ θ)) =
      inner ℝ (probe a (topZeroSlices (U [] [j,k]))) (cutColumn η (energyValue I t)) +
      inner ℝ (m1ModeKinetic κ (C+ζ^2/2) T φ) (energyValue I t) +
      inner ℝ (probe a d) (energyGradient I j (cutEnergy I η t)) := by
  intro V S G t d
  have fx : ∀ x ∈ tsupport φ, ξ x = 1 := fun x h => flatX x (sub h)
  have fy : ∀ y ∈ tsupport (⇑η), padY y = 1 := fun y h => flatY y (inside h)
  have chart := probeChartSource I J Rₓ ζ C ξ padY a p.mem₂
    (fun x h => cutoff_eventuallyEq_of_eqOn ξ ho flatX (sub h))
    (fun y h => cutoff_eventuallyEq_of_eqOn padY hO flatY (inside (p.support h))) s.root v Y
  have external := pairExternalProbe P ξ padY η j k a p.smooth p.compact p.mem p.mem₂
    fx fy source (topZeroBox ξ padY Y) box
  have motion := pairXResponse I inj J P ξ padY η κ (C+ζ^2/2) hm Rₓ law j k s X r
    root jet hit ho flatX hx cx a sub p fy
  have radial := radialResponse I ((P.comp J).comp (probe (H := H) a)) padY η fy ζ j k
    a (fun i => energyGradient V i s.root) f g read same p θ
  let h := probe (H := Column 3 H) a (topZeroSlices (U [] [j,k]))
  let K := (obs P) (xProbeKinetic X φ hx cx r)
  have sum := ordinaryPairing P (probe (H := H) p.mem₂) (I θ) (v := K)
    (orderedProbe P a p S) chart
    ((orderedProbe P a p (topZeroBox ξ padY Y)).symm.trans external) motion radial
  have ext := (graphPair I p.smooth p.compact p.mem θ (cutColumn η h)).symm.trans
    (cutColumn_symmetric η h (energyValue I t))
  have kin := (graphPair I p.smooth p.compact p.mem θ (m1ModeKinetic κ (C+ζ^2/2) T φ)).symm
  exact (graphPair I p.smooth₂ p.compact₂ p.mem₂ θ
    (probe (H := Column 3 H) a G - (1/2 : ℝ) • K)).trans
      (sum.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) ext kin) rfl))

end ThermalCrystals.Ground.ColdGain
