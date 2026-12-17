import ThermalCrystals.Ground.LiftCutoffPlateau
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftSliceTransport

/-! # Project the actual receiver-outer weak form differences onto an X test -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ThermalCrystals.Ground.LiftRegularity
open private swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
open private split_x from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {n : ℕ} {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

private theorem seed_form_probe {φ : Space n → ℝ} (hc : Continuous φ)
    (cc : HasCompactSupport φ) {u v : Space n × Phys → Q}
    (mu : MemLp u 2 volume) (mv : MemLp v 2 volume)
    {O : Set Phys} (eq : ∀ y ∈ O, ∀ x, u (x,y) = v (x,y)) :
    let b := hc.memLp_of_hasCompactSupport cc
    ∀ᵐ y ∂volume, y ∈ O → probe b (topZeroSlices u) y = probe b (topZeroSlices v) y := by
  intro b
  rw [split_x mu hc cc,split_x mv hc cc]
  let P := probe (H := Q) b
  filter_upwards [P.coeFn_compLpL (topZeroOuter u),P.coeFn_compLpL (topZeroOuter v),
    topZeroSlices_ae (swap_lp mu),topZeroSlices_ae (swap_lp mv)] with y l r a c hy
  have same : topZeroOuter u y = topZeroOuter v y := by
    apply Lp.ext
    filter_upwards [a,c] with x e f
    exact e.trans ((eq y hy x).trans f.symm)
  exact l.trans ((congrArg P same).trans r.symm)

set_option maxHeartbeats 950000 in
/-- Apply to the U, G and weak gradient from seed_form_difference.
Only G retains the cutoff derivative. After probing in X, the actual
next column agrees on the whole open plateau, including zeros of η. -/
theorem m1_seed_form_column (χ : Cutoff n) (padY : Cutoff 3)
    {O : Set Phys} (ho : IsOpen O) (one : ∀ y ∈ O, padY y = 1)
    {φ : Space n → ℝ} (hc : Continuous φ) (cc : HasCompactSupport φ)
    (f : Space n × Phys → Q) (g : Fin 3 → Space n × Phys → Q) :
    let U := fun z : Space n × Phys => padY z.2 • χ z.1 • f z
    let V := fun i (z : Space n × Phys) => padY z.2 • χ z.1 • g i z
    let G := fun i (z : Space n × Phys) => cutDeriv i padY z.2 • χ z.1 • f z + V i z
    let b := hc.memLp_of_hasCompactSupport cc
    MemLp U 2 volume → (∀ i, MemLp (G i) 2 volume) →
    HasHilbertWeakGradientN (topZeroOuter U) (fun i => topZeroOuter (G i)) →
    (∀ i, MemLp (V i) 2 volume) →
    HasHilbertWeakGradientN (probe (H := Column 3 Q) b (topZeroSlices U))
      (fun i => probe (H := Column 3 Q) b (topZeroSlices (G i))) ∧
    ∀ i, ∀ᵐ y ∂volume, y ∈ O →
      probe (H := Column 3 Q) b (topZeroSlices (G i)) y = probe (H := Column 3 Q) b (topZeroSlices (V i)) y := by
  intro U V G b mu mg weak mv
  constructor
  · have eq : (fun i => ⇑(probe (H := Column 3 Q) b (topZeroSlices (G i)))) =
        (fun i => ⇑((probe (H := Q) b).compLpL 2 volume (topZeroOuter (G i)))) :=
      funext fun i => congrArg (fun v : Column 3 Q => ⇑v) (split_x (mg i) hc cc)
    rw [eq,split_x mu hc cc]
    exact weakGradient_fiber (probe (H := Q) b) (topZeroOuter U) (fun i => topZeroOuter (G i)) weak
  · intro i
    refine seed_form_probe hc cc (mg i) (mv i) ?_
    intro y hy x
    change cutDeriv i padY y • χ x • f (x,y) + V i (x,y) = V i (x,y)
    rw [cutDeriv_eq_zero_of_plateau padY ho one hy,zero_smul,zero_add]

set_option maxHeartbeats 400000 in
/-- The single receiver cutoff can be applied after projection or to
the actual joint preimage. This also pays its global integrability. -/
theorem m1_seed_form_cut (χ : Cutoff n) (padY η : Cutoff 3)
    (one : ∀ y ∈ tsupport (⇑η), padY y = 1)
    {φ : Space n → ℝ} (b : MemLp φ 2 volume) (f : Space n × Phys → Q) :
    let U := fun (ξ : Cutoff 3) (z : Space n × Phys) => ξ z.2 • χ z.1 • f z
    MemLp (U padY) 2 volume →
    MemLp (U η) 2 volume ∧
    cutColumn η (probe (H := Column 3 Q) b (topZeroSlices (U padY))) =
      probe (H := Column 3 Q) b (topZeroSlices (U η)) := by
  intro U mu
  have eq (z : Space n × Phys) : η z.2 • U padY z = U η z := by
    by_cases h : z.2 ∈ tsupport (⇑η)
    · simp only [U,one z.2 h,one_smul]
    · simp only [U,image_eq_zero_of_notMem_tsupport h,zero_smul]
  have m : MemLp (fun z : Space n × Phys => η z.2) ∞ volume :=
    memLp_top_of_bound (η.continuous.comp continuous_snd).aestronglyMeasurable
      ‖(η : Phys →ᵇ ℝ)‖
      (.of_forall fun z => (η : Phys →ᵇ ℝ).norm_coe_le_norm z.2)
  have mv : MemLp (U η) 2 volume :=
    (show MemLp ((fun z : Space n × Phys => η z.2) • U padY) 2 volume from m.smul mu).ae_eq
      (.of_forall eq)
  refine ⟨mv,?_⟩
  have cut : (tagCutMap η).compLpL 2 volume (topZeroSlices (U padY)) = topZeroSlices (U η) := by
    apply Lp.ext
    filter_upwards [(tagCutMap (H := Q) η).coeFn_compLpL (topZeroSlices (U padY)),
      topZeroSlices_ae mu,topZeroSlices_ae mv] with x a s t
    refine a.trans ?_
    change cutColumn η (topZeroSlices (U padY) x) = topZeroSlices (U η) x
    apply Lp.ext
    refine (cutColumn_ae η _).trans ?_
    exact Filter.EventuallyEq.trans (s.mono fun y h => (congrArg (fun q : Q => η y • q) h).trans
      (eq (x,y))) (Filter.EventuallyEq.symm t)
  rw [← cut,probe_fiber,tagCutMap_apply]

end ThermalCrystals.Ground.LiftRegularity
