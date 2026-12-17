import ThermalCrystals.Ground.GenericAngularGroundTensorEquation
import ThermalCrystals.Ground.GenericAngularTransverseMask
import ThermalCrystals.Ground.GenericMultiplierTagLadder

/-! # Compact tensor factors from the physical transverse form graph -/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain

/-- The inner open ball of the physical tag ladder is a neighbourhood plateau
for every nonzero test value there. Its outer support lies in both Green charts. -/
theorem FieldTagLadder.tensor_chart {S : Lattice} {depth : ℕ} {c R : Phys} {inner outer A : ℝ}
    (p : FieldTagLadder S depth c R inner outer A) (i : Fin (depth+1)) :
    (∀ x, x+c∈tsupport (p.cut i).χ → x∈ball 0 (greenInjectivityRadius S)) ∧
    (∀ y, y+R∈tsupport (p.cut i).η → y∈ball 0 (greenInjectivityRadius S)) ∧
    (∀ x∈ball (0:Phys) inner, (p.cut i).χ =ᶠ[𝓝 (x+c)] fun _ => 1) ∧
    (∀ y∈ball (0:Phys) inner, (p.cut i).η =ᶠ[𝓝 (y+R)] fun _ => 1) := by
  have green := p.green i
  have core {a : Phys → ℝ} {z : Phys} (h : EqOn a 1 (closedBall z inner))
      (x : Phys) (hx : x∈ball (0:Phys) inner) : a =ᶠ[𝓝 (x+z)] fun _ => 1 := by
    have h' : x+z∈ball z inner := by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using hx
    filter_upwards [isOpen_ball.mem_nhds h'] with t ht
    exact h (ball_subset_closedBall ht)
  exact ⟨fun x h => by simpa using green.1 (x+c) h,fun y h => by simpa using green.2 (y+R) h,
    core (p.core i).1,core (p.core i).2⟩

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
variable {S : Lattice} {n : ℕ} {X Y : Cell} {δ : ℝ}
local notation "K" => ColumnSpace' S n
local notation "volY" => (volume : Measure Phys)

omit [CompleteSpace Q] in
/-- Multiplying any vector of the actual transverse graph by a smooth compact
cutoff supplies all the test-side hypotheses of the two-tag tensor equation.
Taking the cutoff to be η² gives the scalar factor of the squared mask test. -/
theorem transverseGraph_compact_tensor (E : Q →L[ℂ] K)
    (dom : ∀ q, TwoHoleFormDomain X Y δ (E q)) {V : Set Phys} (mV : MeasurableSet V)
    (w : graph (embed E mV)) {a : Phys → ℝ} (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) :
    let u := embed E mV w.val.fst
    let v := fun y : Phys => a y • u y
    let dv := fun (i : Fin 3) (y : Phys) =>
      cutoffPartial a i y • u y + a y • (w.val.snd i : Lp K 2 volY) y
    MemLp v 2 volY ∧ (∀ i, MemLp (dv i) 2 volY) ∧ HasHilbertWeakGradient v dv ∧
      (∀ y, y∉tsupport a → v y=0) ∧ (∀ᵐ y ∂volY, TwoHoleFormDomain X Y δ (v y)) := by
  intro u v dv
  have ma := ha.continuous.memLp_top_of_hasCompactSupport ca volY
  have md (i : Fin 3) : MemLp (cutoffPartial a i) ∞ volY :=
    ((ha.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (ca.fderiv_apply ℝ _) volY
  have weak := (mem_graph_iff (embed E mV) w.val).mp w.property
  refine ⟨ma.smul (Lp.memLp u),fun i => ((md i).smul (Lp.memLp u)).add (ma.smul (Lp.memLp (w.val.snd i))),
    HasHilbertWeakGradientN.smooth_smul weak ((Lp.memLp u).locallyIntegrable (by norm_num))
      (fun i => (Lp.memLp (w.val.snd i)).locallyIntegrable (by norm_num)) ha,?_,?_⟩
  · intro y hy
    simp [v,image_eq_zero_of_notMem_tsupport hy]
  · filter_upwards [embed_ae E mV w.val.fst] with y hy
    change TwoHoleFormDomain X Y δ (a y • embed E mV w.val.fst y)
    rw [hy,←E.map_smul_of_tower]
    exact dom _

private theorem compact_sq {η : Phys → ℝ} (h : HasCompactSupport η) :
    HasCompactSupport (fun y => (η y)^2) := by
  rw [hasCompactSupport_iff_eventuallyEq] at h ⊢
  exact h.mono fun y hy => by change η y=0 at hy; simp [hy]

open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier

omit [CompleteSpace Q] in
set_option maxHeartbeats 650000 in
/-- The kinetic value and all three derivatives of the squared graph mask are
represented by the pointwise test factors used in the physical Γ equation. -/
theorem transverseGraph_squared_tensor_ae (E : Q →L[ℂ] K) (inj : Function.Injective E)
    (dom : ∀ q, TwoHoleFormDomain X Y δ (E q)) {V : Set Phys} (mV : MeasurableSet V)
    (B : Q →L[ℂ] Q) (T : K →L[ℂ] K) (same : ∀ q, E (B q)=T (E q)) (self : T.adjoint=T)
    {η : Phys → ℝ} (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) (w : graph (embed E mV)) :
    let G := supportedChart E inj mV
    let J := mask E inj mV B T same self η sη cη
    let W := J.full (J.full w)
    let u := embed E mV w.val.fst
    let v := fun y : Phys => (η y)^2 • u y
    let dv := fun (i : Fin 3) (y : Phys) => cutoffPartial (fun y => (η y)^2) i y • u y +
      (η y)^2 • (w.val.snd i : Lp K 2 volY) y
    ⇑(G.kinetic W) =ᵐ[volY] (fun y => T (T (v y))) ∧
      ∀ i, ⇑(G.dy i W) =ᵐ[volY] fun y => T (T (dv i y)) := by
  intro G J W u v dv
  have h := transverseGraph_compact_tensor E dom mV w (sη.pow 2) (compact_sq cη)
  let A := T.comp T
  have mapped := chartWeak_map A h.1 h.2.1 h.2.2.1
  have val : ⇑(G.kinetic W) =ᵐ[volY] (fun y => T (T (v y))) := by
    change ⇑(G.kinetic (J.full (J.full w))) =ᵐ[volY] _
    rw [J.kinetic,J.kinetic]
    filter_upwards [mask_value_ae E inj mV B T same self η sη cη (J.value (G.kinetic w)),
      mask_value_ae E inj mV B T same self η sη cη (G.kinetic w)] with y h₁ h₂
    rw [h₁,h₂]
    simp only [v,T.map_smul_of_tower,pow_two]
    exact (mul_smul (η y) (η y) (T (T (u y)))).symm
  refine ⟨val,?_⟩
  have ww := (mem_graph_iff (embed E mV) W.val).mp W.property
  exact weakGradientN_unique val (fun i => (Lp.memLp (G.dy i W)).locallyIntegrable (by norm_num))
    (fun i => (A.comp_memLp' (h.2.1 i)).locallyIntegrable (by norm_num)) ww mapped

namespace GroundCell
open PhysicalBoundary GateKinetic
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "Sₗ" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => M.q*l^3-2
local notation "Kₗ" => ColumnSpace' Sₗ ns
local notation "P" => Phys × Phys
local notation "volP" => (volume : Measure P)

omit [CompleteSpace Q] in
/-- Native Γ law for every vector in the supported transverse H¹ form graph.
The scalar η² and two spectator multiplications are the actual squared inner
mask; the y-derivative differentiates both the squared cutoff and the input. -/
theorem twoColumn_gauged_graph_tensor_equation (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys)
    (Z ζ δ : ℝ) (green : GreenLocalRepresentative Sₗ Γ.cell.green) (cut : FieldTagCutoffs Sₗ)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius Sₗ))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius Sₗ))
    {b : Rep ns} (B : FirstDerivatives Sₗ b) (sym : ∀ (π : Equiv.Perm (Fin ns)) q, b (q ∘ π)=b q)
    (plateau : ∀ q, twoHoleSmoothRep ns (greenProjection Sₗ c) (greenProjection Sₗ R) δ q*b q=b q)
    (E : Q →L[ℂ] Kₗ) (dom : ∀ q, TwoHoleFormDomain (greenProjection Sₗ c) (greenProjection Sₗ R) δ (E q))
    {V : Set Phys} (mV : MeasurableSet V) (t : graph (embed E mV))
    {φ : Phys → ℂ} (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    {η : Phys → ℝ} (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η)
    (px : ∀ x, φ x≠0 → cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1)
    (py : ∀ y, η y≠0 → cut.η =ᶠ[𝓝 (y+R)] fun _ => 1) :
    let e := embed E mV t.val.fst
    let v := fun y : Phys => (η y)^2 • e y
    let dv := fun (i : Fin 3) (y : Phys) => cutoffPartial (fun y => (η y)^2) i y • e y +
      (η y)^2 • (t.val.snd i : Lp Kₗ 2 volY) y
    let X := greenProjection Sₗ c
    let Y := greenProjection Sₗ R
    let T := twoHoleSmoothMask Sₗ ns X Y δ
    let J := twoHoleColumnMult Sₗ b
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let F := fun z : P => Γ.twoColumn hn (X+greenProjection Sₗ z.1,Y+greenProjection Sₗ z.2)
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let u := fun z : P => cuspGauge ζ z.2 • f (z.1+c) z.2
    let ux := fun (i : Fin 3) (z : P) => cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    let uy := fun (i : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1+c)) (dy (z.1+c)) i z.2
    let w := fun z : P => φ z.1 • J (J (v z.2))
    let wx := fun (i : Fin 3) (z : P) => fderiv ℝ φ z.1 (EuclideanSpace.single i 1) • J (J (v z.2))
    let wy := fun (i : Fin 3) (z : P) => φ z.1 • J (J (dv i z.2))
    let q := fun z : P => (m z*cuspGauge ζ z.2 : ℝ) • conj
      (Γ.twoHoleRegularFormPair (n:=ns) (by omega) green X Y Z ζ z.1 z.2 (T (F z)) (w z))
    let drift := fun z : P => ζ • ∑ i : Fin 3, cuspDirection i z.2 • uy i z
    let pole := fun z : P => (Z/‖z.1‖) • u z
    let mass := fun z : P => (ζ^2/2) • u z
    (∀ i, Integrable (fun z => ⟪wx i z,ux i z⟫_ℂ) volP ∧ Integrable (fun z => ⟪wy i z,uy i z⟫_ℂ) volP) ∧
    Integrable q volP ∧ Integrable (fun z => ⟪w z,drift z⟫_ℂ) volP ∧
    Integrable (fun z => ⟪w z,pole z⟫_ℂ) volP ∧ Integrable (fun z => ⟪w z,mass z⟫_ℂ) volP ∧
    (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wx i z,ux i z⟫_ℂ) + (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wy i z,uy i z⟫_ℂ) +
      (∫ z, q z) + (∫ z, ⟪w z,drift z⟫_ℂ) - (∫ z, ⟪w z,pole z⟫_ℂ) - (∫ z, ⟪w z,mass z⟫_ℂ) = 0 := by
  intro e v dv
  let a := fun y : Phys => (η y)^2
  have ca : HasCompactSupport a := compact_sq cη
  have h := transverseGraph_compact_tensor E dom mV t (sη.pow 2) ca
  apply Γ.twoColumn_gauged_tensor_equation hn c R Z ζ δ green cut ix iy B sym plateau sφ cφ
    h.1 h.2.1 h.2.2.1 ca (.of_forall h.2.2.2.1) h.2.2.2.2 px
  exact .of_forall fun y hy => py y fun hz => hy (by simp [hz])

end GroundCell
end ThermalCrystals.Ground
