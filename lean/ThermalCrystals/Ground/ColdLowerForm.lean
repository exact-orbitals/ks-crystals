import ThermalCrystals.Ground.LiftColumnEvaluation
import ThermalCrystals.Ground.LiftColumnFactor
import ThermalCrystals.Ground.ColdLocalizeRow
import ThermalCrystals.Ground.ColdOrderedCut
import ThermalCrystals.Ground.ColdThirdRows
import ThermalCrystals.Ground.LiftSecondTagFormFlux

/-! # Form inputs to the next Y equation

The once-gated graph is in the varying form domain. Its bounded
projection gives a column in the original form space and the ordered X
derivatives of that column. Injectivity identifies it with any preimage
used in a physical flux, without a bound for an inverse map.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {Q E H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Word" => List (Fin n)

/-- Existence and ordered X bounds for a form preimage of the prescribed
kinetic column. At the first gain the default order is one. -/
def LowerColumn (I : Q →L[ℝ] H) (f : Column n (Column 3 H)) (b : Word → ℝ)
    (p : ℕ := 1) : Prop :=
  ∃ u : Column n (Column 3 Q),
    (I.compLpL 2 (volume : Measure Phys)).compLpL 2 volume u = f ∧ TopZeroHasRows p u b

theorem columnInj (I : Q →L[ℝ] H) (inj : Function.Injective I) :
    Function.Injective (I.compLpL 2 (volume : Measure Phys)) :=
  ColumnTransport.injective I inj

/-- A flux may select its own form witness. Only its value has to agree. -/
theorem LowerColumn.bound {I : Q →L[ℝ] H} {f : Column n (Column 3 H)} {b : Word → ℝ}
    {p : ℕ} (h : LowerColumn I f b p) (inj : Function.Injective I) {u : Column n (Column 3 Q)}
    (hit : (I.compLpL 2 (volume : Measure Phys)).compLpL 2 volume u = f) :
    TopZeroHasRows p u b := by
  obtain ⟨r, eq, rows⟩ := h
  have same : u = r := by
    let V := I.compLpL 2 (volume : Measure Phys)
    apply Lp.ext
    filter_upwards [V.coeFn_compLpL u, V.coeFn_compLpL r] with x a b
    have e := congrArg (fun z : Column n (Column 3 H) => z x) (hit.trans eq.symm)
    exact columnInj I inj (a.symm.trans (e.trans b))
  rw [same]
  exact rows

/-- Factor the graph evaluation through a bounded projection to the
form column. The same projection acts on the derivative rows. -/
theorem lowerProjection (I : Q →L[ℝ] H) (X : E →L[ℝ] Column 3 H) (V : E →L[ℝ] Column 3 Q)
    (act : ∀ z, X z = I.compLpL 2 volume (V z)) {d : ℝ} (norm : ‖V‖ ≤ d)
    {p : ℕ} {b : Word → ℝ} {f : Column n (Column 3 H)}
    (state : ∃ z : energyGraph n X, energyValue X z = f ∧
      TopZeroHasRows p (energyTransverse X z) b) :
    LowerColumn I f (fun a => d * b a) p := by
  obtain ⟨z, eq, rows⟩ := state
  refine ⟨V.compLpL 2 volume (energyTransverse X z), ?_, topZero_rows_fiber V norm rows⟩
  exact (ColumnTransport.factor V (I.compLpL 2 (volume : Measure Phys)) X act
    (energyTransverse X z)).symm.trans eq

/-- The wide and narrow readings and the localization loss all refer
to the same state. Only the loss may use a second weight. -/
def Gate.CutRows {X : E →L[ℝ] H} (P : Gate X) (p : ℕ) (χ : Cutoff n)
    (w : energyGraph n X) (f : Column n H) (a b l : Word → ℝ) : Prop :=
  let u := energyValue X (cutEnergy X χ w)
  TopZeroHasRows p (P.observe.compLpL 2 volume (energyValue X w)) a ∧
    P.observe.compLpL 2 volume u = f ∧
    TopZeroHasRows p (P.observe.compLpL 2 volume u) b ∧
    TopZeroHasRows p (P.loss.compLpL 2 volume u) l

def orderedGateCost (p : ℕ) (χ : Cutoff n) (a b l g s : Word → ℝ) : Word → ℝ :=
  signedGraphCost (fun v => g v + orderedErrorCost p χ a v) s (b []) l

/-- Retain the form rows and the last ambient derivative from a single
energy witness before choosing a physical projection. -/
private theorem measuredGain {X : E →L[ℝ] H} (P : Gate X) (inj : Function.Injective X)
    {p : ℕ} (hn : 2 < n) {Ω : Set (Space n)} (ho : IsOpen Ω)
    (χ : Cutoff n) (sub : tsupport (⇑χ) ⊆ Ω)
    {w : energyGraph n X} {f : Column n H} {a b l : Word → ℝ}
    (measured : P.CutRows (p+1) χ w f a b l)
    {G : Column n H} {S : Column n E} {g s : Word → ℝ}
    (off : M1ReceiverXTensor X P.form (Ω \ {0}) w G S)
    (src : TopZeroHasRows p (cutColumn χ G) g) (flux : TopZeroHasRows (p+1) (cutColumn χ S) s) :
    let cost := orderedGateCost p χ a b l g s
    (∃ z : energyGraph n X, energyValue X z = f ∧
        TopZeroHasRows (p+1) (energyTransverse X z) cost) ∧
      TopZeroHasRows (p+2) f (nextCost (p+1) b cost) := by
  intro cost
  obtain ⟨outer, value, inner, loss⟩ := measured
  have law := m1_receiver_x_extend X inj P.form P.observe P.commute
    P.symmetric ho χ sub w G S (unpuncture hn P.form off)
  have source := topZero_rows_sub src (orderedChartError (p := p) P χ w outer)
  obtain ⟨z, base, grad, size, bound⟩ := signedEnergyRows (p := p) X P.form P.observe
    P.loss P.commute P.symmetric P.localization (cutEnergy X χ w) _ _
    law source flux inner loss
  have root : energyValue X (z []) = f :=
    (congrArg (energyValue X) base).trans
      ((transverseMask_value X P.form P.observe P.commute (cutEnergy X χ w)).trans value)
  exact ⟨⟨z [], root, transverseRows (p := p) X inj z grad bound⟩,
    nextRows (p := p+1) X z root grad size bound⟩

variable (I : Q →L[ℝ] H)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (chart : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    {D : ℝ} (hD : 1 ≤ D)
    (bounds : ∀ᵐ y ∂volume, ∀ z : Q, (1/D) * ‖z‖^2 ≤ inner ℝ (B y z) z ∧
      inner ℝ (B y z) z ≤ D * ‖z‖^2)
include hD bounds

/-- The observed rows and loss can have independent budgets. One
localized equation supplies the form column and one more measured order. -/
theorem orderedGateRows {p : ℕ} (hn : 2 < n) :
    let X := (energyValue (n := 3) I).comp chart.toGraph.toContinuousLinearMap
    ∀ (P : Gate X), Function.Injective X → ∀ {Ω : Set (Space n)}, IsOpen Ω →
    ∀ χ : Cutoff n, tsupport (⇑χ) ⊆ Ω →
    ∀ {w : energyGraph n X} {f : Column n (Column 3 H)} {a b l : Word → ℝ},
      P.CutRows (p+1) χ w f a b l →
    ∀ {G : Column n (Column 3 H)} {S : Column n chart.Carrier} {g s : Word → ℝ},
      M1ReceiverXTensor X P.form (Ω \ {0}) w G S →
      TopZeroHasRows p (cutColumn χ G) g → TopZeroHasRows (p+1) (cutColumn χ S) s →
      let cost := orderedGateCost p χ a b l g s
      LowerColumn I f (fun t => Real.sqrt D * cost t) (p+1) ∧
      TopZeroHasRows (p+2) f (nextCost (p+1) b cost) := by
  intro X P inj Ω ho χ sub w f a b l measured G S g s off src flux budget
  let V := (energyTransverse I).comp chart.toGraph.toContinuousLinearMap
  have hd : 0 < D := zero_lt_one.trans_le hD
  have norm : ‖V‖ ≤ Real.sqrt D := by
    simpa only [V, one_div, inv_inv] using varying_transverse_norm I B chart
      (one_div_pos.mpr hd) ((div_le_one hd).mpr hD) hD bounds
  have gain := measuredGain P inj hn ho χ sub measured off src flux
  exact ⟨lowerProjection I X V (fun _ => rfl) norm gain.1, gain.2⟩

end ThermalCrystals.Ground.ColdGain
