import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseGain
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroXReceiver

/-! # Transport the uncut forcing through the single X localization -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private principal_mask from ThermalCrystals.Ground.LiftPrincipalSecondTag
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The unit G1 column Y carries its own single gate. Only the two
principal drift terms and the shifts are multiplied here. -/
def m1WindowRhs (I : Q →L[ℝ] H) (hm : 2 < m) (κ ζ c : ℝ)
    (K : Column m H →L[ℝ] Column m H) (w : energyGraph 3 (energyValue (n := m) I))
    (Y : Space m × Phys → H) : Column 3 (Column m H) :=
  topZeroOuter Y + K.compLpL 2 volume
    ((m1XForce I hm κ).compLpL 2 volume (energyTransverse (energyValue (n := m) I) w) +
      principalSecondTag (energyValue (n := m) I) ζ c w)

omit [CompleteSpace Q] [CompleteSpace H] in
private theorem cut_rhs_algebra {G E : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (𝓛 𝓚 : Column 3 G →L[ℝ] Column 3 G)
    (F C X : Column 3 E →L[ℝ] Column 3 G) (y p q : Column 3 G) (s : Column 3 E)
    (comm : ∀ x, 𝓛 (𝓚 x) = 𝓚 (𝓛 x)) (hx : X s = 𝓛 (F s) - C s) (hq : q = 𝓛 p) :
    𝓛 (y + 𝓚 (F s + p)) - 𝓚 (C s) = 𝓛 y + 𝓚 (X s + q) := by
  rw [hx, hq, map_add, map_add, map_add, comm, comm, map_add, map_sub]
  abel

omit [CompleteSpace Q] [CompleteSpace H] in
private theorem compLpL_sub' {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A B : E →L[ℝ] F) (u : Column 3 E) :
    (A - B).compLpL 2 (volume : Measure Phys) u =
      A.compLpL 2 (volume : Measure Phys) u - B.compLpL 2 (volume : Measure Phys) u := by
  apply Lp.ext
  filter_upwards [(A - B).coeFn_compLpL u, A.coeFn_compLpL u, B.coeFn_compLpL u,
    Lp.coeFn_sub (A.compLpL 2 (volume : Measure Phys) u) (B.compLpL 2 (volume : Measure Phys) u)]
    with y h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3]
  rfl

/-- The chart error is subtracted exactly once. The receiver drift
commutes with χ because χ acts only in X. -/
theorem m1_window_cut_rhs (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (P : H →L[ℝ] H) (hm : 2 < m) (κ ζ c : ℝ) (χ : Cutoff m)
    (w : energyGraph 3 (energyValue (n := m) I)) (Y : Space m × Phys → H) :
    let V := energyValue (n := m) I
    let K := P.compLpL 2 (volume : Measure (Space m))
    let X := tagCutEnergyMap I inj χ
    let L := tagCutMap (H := H) χ
    let cx : V.comp X = L.comp V := ContinuousLinearMap.ext fun v => cutEnergy_value I χ v
    let cut := transverseMask V X L cx w
    let s := energyTransverse V w
    L.compLpL 2 volume (m1WindowRhs I hm κ ζ c K w Y) -
        (K.comp (topZeroChartErrorMap I χ)).compLpL 2 volume s =
      m1CutRhs I hm κ ζ c χ K s cut Y := by
  intro V K X L cx cut s
  let 𝓛 := L.compLpL 2 (volume : Measure Phys)
  let 𝓚 := K.compLpL 2 (volume : Measure Phys)
  have kl : L.comp K = K.comp L := ContinuousLinearMap.ext fun v => (cutColumn_compLp P χ v).symm
  have comm (x : Column 3 (Column m H)) : 𝓛 (𝓚 x) = 𝓚 (𝓛 x) :=
    (fiber_comp K L x).trans ((congrArg (fun T : Column m H →L[ℝ] Column m H =>
      T.compLpL 2 (volume : Measure Phys) x) kl).trans (fiber_comp L K x).symm)
  have xl : m1XLocalized I hm κ χ = L.comp (m1XForce I hm κ) - topZeroChartErrorMap I χ := rfl
  have hx : (m1XLocalized I hm κ χ).compLpL 2 volume s =
      𝓛 ((m1XForce I hm κ).compLpL 2 volume s) - (topZeroChartErrorMap I χ).compLpL 2 volume s :=
    (congrArg (fun T : energyGraph m I →L[ℝ] Column m H => T.compLpL 2 (volume : Measure Phys) s) xl).trans
      ((compLpL_sub' _ _ s).trans (congrArg (· - (topZeroChartErrorMap I χ).compLpL 2 volume s)
        (fiber_comp (m1XForce I hm κ) L s).symm))
  have cy : principalSecondTag V ζ c cut = 𝓛 (principalSecondTag V ζ c w) :=
    principal_mask V X L cx ζ c w
  exact (congrArg (fun t => 𝓛 (m1WindowRhs I hm κ ζ c K w Y) - t)
    (fiber_comp (topZeroChartErrorMap I χ) K s).symm).trans
    (cut_rhs_algebra 𝓛 𝓚 ((m1XForce I hm κ).compLpL 2 volume) ((topZeroChartErrorMap I χ).compLpL 2 volume)
      ((m1XLocalized I hm κ χ).compLpL 2 volume) (topZeroOuter Y) (principalSecondTag V ζ c w)
      (principalSecondTag V ζ c cut) s comm hx cy)

/-- The two compact tests use the same window as the physical bottom
law. The conclusion is precisely the last premise of M1BaseGain. -/
theorem m1_window_tensor_of_x (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (A : Q →L[ℝ] Q) (P : H →L[ℝ] H) (cmp : I.comp A = P.comp I)
    (sym : P.toLinearMap.IsSymmetric) (hm : 2 < m) (κ ζ c : ℝ) (χ : Cutoff m)
    {Ω : Set (Space m)} (ho : IsOpen Ω) (sub : tsupport (⇑χ) ⊆ Ω)
    (O : Set Phys) (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (w : energyGraph 3 (energyValue (n := m) I)) (Y : Space m × Phys → H) :
    let V := energyValue (n := m) I
    let K := P.compLpL 2 (volume : Measure (Space m))
    let X := tagCutEnergyMap I inj χ
    let L := tagCutMap (H := H) χ
    let cx : V.comp X = L.comp V := ContinuousLinearMap.ext fun v => cutEnergy_value I χ v
    let cut := transverseMask V X L cx w
    let s := energyTransverse V w
    let G := m1WindowRhs I hm κ ζ c K w Y
    (∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ O →
      let b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
      TopZeroXContract I A Ω (probe b s) (probe b (topZero_x_form_action I B s))
        (topZero_receiver_contraction hs hc (fun i => energyGradient V i w)) (probe b G)) →
    ReceiverTopOnceTensor V (receiverSeedXField (energyTransverse I) B)
      (energyMaskMap I inj A P cmp) O cut (m1CutRhs I hm κ ζ c χ K s cut Y) := by
  intro V K X L cx cut s G law
  have eq := topZero_receiver_tensor_of_x_contract I inj A P cmp sym Ω ho χ sub O B w G law
  exact (congrArg (ReceiverTopOnceTensor V (receiverSeedXField (energyTransverse I) B)
    (energyMaskMap I inj A P cmp) O cut) (m1_window_cut_rhs I inj P hm κ ζ c χ w Y)).mp eq

end ThermalCrystals.Ground.LiftRegularity
