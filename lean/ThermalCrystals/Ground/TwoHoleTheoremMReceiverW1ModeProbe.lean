import ThermalCrystals.Ground.PhysicalSecondTagSourceTests
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseRead
import ThermalCrystals.Ground.LiftColumnTransport
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.LiftReceiverProbe

/-! # Ordered mode readout of the [j,k] graph on scalar y probes -/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff

universe u
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem mode_map_outer (P : H →L[ℝ] H)
    {f : Space n × Phys → H} (mf : MemLp f 2 volume) :
    topZeroOuter (fun z => P (f z)) =
      (P.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume (topZeroOuter f) :=
  (SliceTransport.map_outer P mf).symm

private theorem mode_second {G : Type u}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (V : F →L[ℝ] G) (w dw : energyGraph 3 V)
    (j k : Fin 3) (read : energyValue (n := 3) V dw = energyGradient (n := 3) V k w)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (c : MemLp ψ 2 volume) (d : MemLp (yTestDerivative k (yTestDerivative j ψ)) 2 volume) :
    probe (H := G) c (energyGradient (n := 3) V j dw) =
      probe (H := G) d (energyValue (n := 3) V w) := by
  let u : Column 3 G := energyValue (n := 3) V w
  let v : Column 3 G := energyValue (n := 3) V dw
  let a : Column 3 G := energyGradient (n := 3) V j dw
  let θ : Phys → ℝ := yTestDerivative j ψ
  have hθ : ContDiff ℝ ∞ θ := yTestDerivative_smooth j hs
  have cθ : HasCompactSupport θ := hc.fderiv_apply ℝ _
  have e₁ : yProbe θ v = -yProbe ψ a :=
    yProbe_first (energyValue_gradient (n := 3) V dw) ψ hs hc j
  have e₂ : yProbe (yTestDerivative k θ) u = -yProbe θ (energyGradient (n := 3) V k w) :=
    yProbe_first (energyValue_gradient (n := 3) V w) θ hθ cθ k
  have move : yProbe θ v = yProbe θ (energyGradient (n := 3) V k w) :=
    congrArg (fun x : Column 3 G => yProbe θ x) read
  calc
    _ = yProbe ψ a := probe_apply (n := 3) (H := G) c a
    _ = -yProbe θ v := by rw [e₁, neg_neg]
    _ = -yProbe θ (energyGradient (n := 3) V k w) := congrArg (fun x : G => -x) move
    _ = yProbe (yTestDerivative k θ) u := e₂.symm
    _ = _ := (probe_apply (n := 3) (H := G) d u).symm

set_option maxHeartbeats 950000 in
/-- Test the joint representative returned by m1_graph_from_graded_base.
The intermediate gate J remains inside the final P. Two integrations by
parts in the graph put exactly ∂ₖ∂ⱼ(φ η) on its empty-word value. -/
theorem m1_mode_graph_probe (V : F →L[ℝ] Column n H) (J P : H →L[ℝ] H)
    (χ : Cutoff n) (η : Cutoff 3) (w dw : energyGraph 3 V)
    (j k : Fin 3) (read : energyValue V dw = energyGradient V k w)
    {f g : Space n × Phys → H} (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (root : energyValue V w = topZeroOuter g)
    (seed : cutColumn η ((J.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume
      ((tagCutMap χ).compLpL 2 volume (energyGradient V j dw))) = topZeroOuter f)
    {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (b : MemLp φ 2 volume)
    (d : MemLp (yTestDerivative k (yTestDerivative j (φ * ⇑η))) 2 volume) :
    probe b (topZeroOuter (fun z => P (f z))) =
      cutColumn χ (probe d (topZeroOuter (fun z => P (J (g z))))) := by
  have c : MemLp (φ * ⇑η) 2 volume :=
    (hs.continuous.mul η.continuous).memLp_of_hasCompactSupport hc.mul_right
  let J₀ : Column n H →L[ℝ] Column n H := J.compLpL 2 (volume : Measure (Space n))
  let P₀ : Column n H →L[ℝ] Column n H := P.compLpL 2 (volume : Measure (Space n))
  let X : Column n H →L[ℝ] Column n H := tagCutMap (H := H) χ
  let u : Column 3 (Column n H) := topZeroOuter g
  let v : Column 3 (Column n H) := energyGradient (n := 3) V j dw
  let x : Column 3 (Column n H) := X.compLpL 2 (volume : Measure Phys) v
  let z : Column 3 (Column n H) := J₀.compLpL 2 (volume : Measure Phys) x
  have step : probe (H := Column n H) c v = probe (H := Column n H) d u :=
    (mode_second V w dw j k read (hs.mul η.contDiff) hc.mul_right c d).trans
      (congrArg (probe (H := Column n H) d) root)
  have lhs : probe (H := Column n H) b (topZeroOuter (fun a => P (f a))) =
      P₀ (J₀ (X (probe (H := Column n H) c v))) := by
    calc
      _ = probe (H := Column n H) b (P₀.compLpL 2 (volume : Measure Phys) (topZeroOuter f)) :=
        congrArg (probe (H := Column n H) b) (mode_map_outer P mf)
      _ = P₀ (probe (H := Column n H) b (topZeroOuter f)) := ColumnTransport.probe_map (n := 3) P₀ b _
      _ = P₀ (probe (H := Column n H) b (cutColumn η z)) :=
        congrArg (fun t : Column 3 (Column n H) => P₀ (probe (H := Column n H) b t)) seed.symm
      _ = P₀ (probe (H := Column n H) c z) := congrArg P₀ (ColumnTransport.probe_cut η b c z)
      _ = P₀ (J₀ (probe (H := Column n H) c x)) := congrArg P₀ (ColumnTransport.probe_map (n := 3) J₀ c x)
      _ = _ := congrArg (fun y : Column n H => P₀ (J₀ y)) (ColumnTransport.probe_map (n := 3) X c v)
  have rhs : probe (H := Column n H) d (topZeroOuter (fun a => P (J (g a)))) =
      P₀ (J₀ (probe (H := Column n H) d u)) := by
    calc
      _ = probe (H := Column n H) d
          (P₀.compLpL 2 (volume : Measure Phys) (topZeroOuter (fun a => J (g a)))) :=
        congrArg (probe (H := Column n H) d) (mode_map_outer P (J.comp_memLp' mg))
      _ = P₀ (probe (H := Column n H) d (topZeroOuter (fun a => J (g a)))) :=
        ColumnTransport.probe_map (n := 3) P₀ d _
      _ = P₀ (probe (H := Column n H) d (J₀.compLpL 2 (volume : Measure Phys) u)) :=
        congrArg (fun t : Column 3 (Column n H) => P₀ (probe (H := Column n H) d t)) (mode_map_outer J mg)
      _ = _ := congrArg P₀ (ColumnTransport.probe_map (n := 3) J₀ d u)
  let y : Column n H := probe (H := Column n H) d u
  calc
    _ = P₀ (J₀ (X (probe (H := Column n H) c v))) := lhs
    _ = P₀ (J₀ (X y)) := congrArg (fun a : Column n H => P₀ (J₀ (X a))) step
    _ = P₀ (X (J₀ y)) := congrArg P₀ (cutColumn_compLp (n := n) J χ y)
    _ = X (P₀ (J₀ y)) := cutColumn_compLp (n := n) P χ (J₀ y)
    _ = _ := congrArg X rhs.symm

end ThermalCrystals.Ground.LiftRegularity
