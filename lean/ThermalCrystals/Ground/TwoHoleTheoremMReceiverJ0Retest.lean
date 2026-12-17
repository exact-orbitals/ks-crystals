import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerBox
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphGate

/-! # Restrict a signed receiver test to the inner spectator mask -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One original signed unit equation with the projected prices needed
for the next receiver step. The two actions K and B belong to the
inner mask, while A and P are the original unit W₁ actions. -/
def M2ReceiverEntry (p : ℕ) (J : F →L[ℝ] Column 3 H) (A : F →L[ℝ] F)
    (P : Column 3 H →L[ℝ] Column 3 H) (cmp : J.comp A = P.comp J)
    (W : Column 3 H →L[ℝ] Column 3 H) (χ : Cutoff n) (ω : Cutoff 3)
    (u y : Space n × Phys → H) (K : Column 3 H →L[ℝ] Column 3 H) (B : F →L[ℝ] F)
    (g s : List (Fin n) → ℝ) : Prop :=
  ∃ (w : energyGraph n J) (G : Column n (Column 3 H)) (S : Column n F),
    M1ReceiverEquation J A P cmp w (m1_box χ ω y + G) S ∧
    W.compLpL 2 volume (energyValue J w) = m1_box χ ω u ∧
    TopZeroHasRows p (K.compLpL 2 volume G) g ∧
    TopZeroHasRows (p+1) (B.adjoint.compLpL 2 volume S) s

set_option maxHeartbeats 750000 in
/-- Retest on the original graph through a smaller supported multiplier.
Only the kinetic multiplier must be symmetric. The form source acquires
the adjoint of the new form action. -/
theorem m2_receiver_retest (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A B : F →L[ℝ] F) (P K : H →L[ℝ] H)
    (cmp : I.comp A = P.comp I) (act : I.comp B = K.comp I)
    (absorb : P.comp K = K) (sym : K.toLinearMap.IsSymmetric)
    (w : energyGraph n I) (G : Column n H) (S : Column n F)
    (law : M1ReceiverEquation I A P cmp w G S) :
    M1ReceiverEquation I B K act w (K.compLpL 2 volume G) (B.adjoint.compLpL 2 volume S) := by
  let wide := transverseMask (n := n) I A P cmp
  let tight := transverseMask (n := n) I B K act
  have restrict (z : energyGraph n I) : wide (tight z) = tight z := by
    apply energyValue_injective I inj
    simp only [wide,tight,transverseMask_value,fiber_comp K P,absorb]
  intro t gate
  have eq : inner ℝ w (wide (wide (tight (tight t)))) =
      inner ℝ G (energyValue I (wide (tight (tight t)))) +
      inner ℝ S (energyTransverse I (wide (tight (tight t)))) := law (tight (tight t))
  simp only [restrict] at eq
  change inner ℝ w (tight (tight t)) =
    inner ℝ (K.compLpL 2 volume G) (energyValue I (tight t)) +
    inner ℝ (B.adjoint.compLpL 2 volume S) (energyTransverse I (tight t))
  rw [eq,symmetric_column_pair K sym,← fiber_adjoint_pair B]
  exact congrArg₂ (· + ·)
    (congrArg (inner ℝ G) (transverseMask_value I B K act (tight t)))
    (congrArg (inner ℝ S) (transverseMask_transverse I B K act (tight t)))

open private m1_box_ae from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair
open private tower_box_congr from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerMatch

set_option maxHeartbeats 700000 in
/-- Apply one spectator action on the same product support. The two
jets can differ away from the chart and have different X orders. -/
theorem m2_receiver_box (χ : Cutoff n) (ω : Cutoff 3)
    {O : Set (Space n × Phys)} (ho : IsOpen O) (sub : tsupport (⇑χ) ×ˢ tsupport (⇑ω) ⊆ O)
    (K : H →L[ℝ] H) {p q : ℕ}
    {U V : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (wide : IsMixedSobolevJet p 2 U) (tight : IsMixedSobolevJet q 2 V)
    (root : (fun z => K (U [] [] z)) =ᵐ[volume.restrict O] V [] [])
    (v : List (Fin 3)) (hv : v.length ≤ 2) :
    (K.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (m1_box χ ω (U [] v)) =
      m1_box χ ω (V [] v) := by
  let A := K.compLpL 2 (volume : Measure Phys)
  have same := topZero_chart_words (wide.map_clm K) tight ho root [] v (by simp) (by simp) hv hv
  have m := wide.memLp [] v (by simp) hv
  have mk : MemLp (fun z => K (U [] v z)) 2 volume := K.comp_memLp' m
  refine Eq.trans ?_ (tower_box_congr χ ω ho sub mk (tight.memLp [] v (by simp) hv) same)
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (m1_box χ ω (U [] v)),m1_box_ae χ ω m,
    m1_box_ae χ ω mk] with x e h h'
  change A.compLpL 2 volume (m1_box χ ω (U [] v)) x = _
  rw [e]
  apply Lp.ext
  filter_upwards [K.coeFn_compLpL (m1_box χ ω (U [] v) x),h,h'] with y a b c
  change K.compLpL 2 volume (m1_box χ ω (U [] v) x) y = _
  rw [a,b,c,map_smul,map_smul]

end ThermalCrystals.Ground.LiftRegularity
