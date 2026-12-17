import ThermalCrystals.Ground.ColdYColumn
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox
import ThermalCrystals.Ground.ColdChartSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
import ThermalCrystals.Ground.LiftMixedWindow
import ThermalCrystals.Ground.LiftSliceTransport

/-! # The first Y derivative of the localized physical source

The X drift is a fixed bounded map on X energy. It acts on the same
form rows as the chart error. Only the radial term in Y needs the
three-dimensional Hardy estimate.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Reading an arbitrary joint representative of the seed needs only the two
plateaus. The physical root law needs joint almost-everywhere agreement
before testing, so a scalar probe identity alone would not suffice. -/
theorem seedPlateau {m : ℕ} {L : ℝ} (α : Cutoff m) (β : Cutoff 3)
    (hx : ∀ x ∈ ball (0 : Space m) L, α x = 1) (hy : ∀ y ∈ ball (0 : Phys) L, β y = 1)
    {u f : Space m × Phys → H} (mu : MemLp u 2 volume) (mf : MemLp f 2 volume)
    (val : topZeroOuter u = topZeroBox α β f) :
    u =ᵐ[volume.restrict (ball 0 L)] f := by
  have swap : (fun z : Phys × Space m => u z.swap) =ᵐ[volume.restrict (ball 0 L)]
      (fun z => f z.swap) := by
    apply M1Tight.joint_match (SliceTransport.memLp_swap mu) (SliceTransport.memLp_swap mf)
    have rep := topZeroOuter_ae mu
    rw [val] at rep
    filter_upwards [rep, topZeroBox_ae α β mf] with y a b
    filter_upwards [a, b] with x e r iy ix
    change u (x, y) = f (x, y)
    rw [← e, r, hx x ix, hy y iy, one_smul, one_smul]
  have sw : MeasurePreserving Prod.swap (volume : Measure (Space m × Phys)) volume :=
    Measure.measurePreserving_swap
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [sw.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_ball).mp swap)]
    with z e hz
  exact e (by simpa only [mem_ball_zero_iff, Prod.norm_def, Prod.fst_swap, Prod.snd_swap,
    max_comm] using hz)

private def YDerivative (f : Column 3 H) (g : Fin 3 → Column 3 H) : Prop :=
  HasHilbertWeakGradientN f (fun i => g i)

private theorem YDerivative.map (A : Q →L[ℝ] H) {f : Column 3 Q} {g : Fin 3 → Column 3 Q}
    (h : YDerivative f g) :
    YDerivative (A.compLpL 2 volume f) (fun i => A.compLpL 2 volume (g i)) :=
  weakGradient_fiber A f g h

private theorem YDerivative.add {f g : Column 3 H} {a b : Fin 3 → Column 3 H}
    (ha : YDerivative f a) (hb : YDerivative g b) : YDerivative (f + g) (fun i => a i + b i) := by
  unfold YDerivative at *
  have loc (v : Column 3 H) : LocallyIntegrable (⇑v) volume :=
    (Lp.memLp v).locallyIntegrable (by norm_num)
  exact weakGradient_congr_ae
    (ha.add hb (loc f) (loc g) (fun i => loc (a i)) (fun i => loc (b i)))
    (Lp.coeFn_add f g).symm (fun i => (Lp.coeFn_add (a i) (b i)).symm)

private theorem YDerivative.sub {f g : Column 3 H} {a b : Fin 3 → Column 3 H}
    (ha : YDerivative f a) (hb : YDerivative g b) : YDerivative (f - g) (fun i => a i - b i) := by
  have neg : YDerivative (-g) (fun i => -b i) := by
    unfold YDerivative at hb ⊢
    simpa only [neg_one_smul] using weakGradient_congr_ae (hb.smul (-1 : ℝ))
      (Lp.coeFn_smul (-1 : ℝ) g).symm (fun i => (Lp.coeFn_smul (-1 : ℝ) (b i)).symm)
  simpa only [sub_eq_add_neg] using ha.add neg

/-- One derivative in Y of a column, with no bound on the derivative. -/
def HasYDerivative (f : Column 3 H) : Prop :=
  ∃ g : Fin 3 → Column 3 H, HasHilbertWeakGradientN f (fun i => g i)

/-- Differentiate the observed source before specializing the form fibre
to the X graph. Only the transverse derivative of the state is needed. -/
private theorem sourceDerivative {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (V : Q →L[ℝ] H) (inj : Function.Injective V)
    (X : Q →L[ℝ] H) (K cut : H →L[ℝ] H) (err : Q →L[ℝ] H) (ζ C : ℝ)
    {P : energyGraph 3 V →L[ℝ] Column 3 F} {u : Column 3 H} (s : FirstRows V P u)
    {f : Column 3 H} {df : Fin 3 → Column 3 H} (raw : YDerivative f df) :
    HasHilbertWeakGradientN
      (localizeSourceRow cut err (energyTransverse V s.root)
        (observedSourceRow X K (energyTransverse V s.root) f (principalSecondTag V ζ C s.root)))
      (fun i => localizeSourceRow cut err (energyTransverse V (s.first i))
        (observedSourceRow X K (energyTransverse V (s.first i)) (df i)
          (m1YForceDerivative V ζ C s.first i))) := by
  have rows : YDerivative (energyTransverse V s.root) (fun i => energyTransverse V (s.first i)) :=
    (physical_derivative_rows (n := 3) V inj s.root s.first s.read).1
  have radial : YDerivative (principalSecondTag V ζ C s.root) (m1YForceDerivative V ζ C s.first) :=
    m1_y_force_weak V ζ C s.root s.first s.read
  have total := raw.add (((rows.map X).add radial).map K)
  exact (total.map cut).sub (rows.map err)

variable {m p : ℕ}

private theorem outerJetDerivative
    {Y : List (Fin m) → List (Fin 3) → Space m × Phys → H}
    (src : IsMixedSobolevJet p 2 Y) :
    YDerivative (topZeroOuter (Y [] [])) (fun i => topZeroOuter (Y [] [i])) :=
  topZero_outer_weakY (n := m) (H := H) (f := Y [] []) (g := fun i => Y [] [i])
    (src.memLp [] [] (Nat.zero_le p) (Nat.zero_le 2))
    (fun i => src.memLp [] [i] (Nat.zero_le p) (Nat.le_succ 1))
    (src.weakY [] [] (Nat.zero_le p) (Nat.zero_lt_succ 1))

/-- The same Y rows differentiate the X drift and the X commutator.
The chart commutator enters with a minus sign after the X cutoff. -/
theorem rootChartGradientWith (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (J : H →L[ℝ] H)
    (X : energyGraph m I →L[ℝ] Column m H) (ζ C : ℝ) (χ : Cutoff m)
    {u : Column 3 (Column m H)} (seed : YSeed I u)
    {Y : List (Fin m) → List (Fin 3) → Space m × Phys → H}
    (src : IsMixedSobolevJet p 2 Y) :
    HasHilbertWeakGradientN (chartSourceWith I J X ζ C χ seed.root (Y [] []))
      (fun k => rowChartSourceWith I J X χ (seed.first k) (Y [] [k])
        (m1YForceDerivative (energyValue (n := m) I) ζ C seed.first k)) :=
  let K := J.compLpL 2 (volume : Measure (Space m))
  sourceDerivative (Q := energyGraph m I) (H := Column m H) (F := Column m Q)
    (energyValue (n := m) I) (energyValue_injective (m := m) I inj)
    X K (tagCutMap (H := H) χ) (K.comp (topZeroChartErrorMap I χ)) ζ C
    (P := formColumn (n := m) I) (u := u) seed (outerJetDerivative (m := m) (p := p) src)

theorem rootChartWeakWith (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (J : H →L[ℝ] H)
    (X : energyGraph m I →L[ℝ] Column m H) (ζ C : ℝ) (χ : Cutoff m)
    {u : Column 3 (Column m H)} (seed : YSeed I u)
    {Y : List (Fin m) → List (Fin 3) → Space m × Phys → H}
    (src : IsMixedSobolevJet p 2 Y) :
    HasYDerivative (chartSourceWith I J X ζ C χ seed.root (Y [] [])) :=
  ⟨fun k => rowChartSourceWith I J X χ (seed.first k) (Y [] [k])
    (m1YForceDerivative (energyValue (n := m) I) ζ C seed.first k),
    rootChartGradientWith I inj J X ζ C χ seed src⟩

end ThermalCrystals.Ground.ColdGain
