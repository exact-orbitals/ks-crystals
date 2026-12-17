import ThermalCrystals.Ground.LiftPhysicalDerivativeRows
import ThermalCrystals.Ground.LiftDriftSubcritical

/-! # The differentiated physical radial drift in the mixed energy equation -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bundle the valid Sobolev rows in L². The value outside the available jet
orders is immaterial. -/
def jetColumn (f : Space n → H) : Column n H :=
  open Classical in if h : MemLp f 2 volume then h.toLp f else 0

theorem jetColumn_ae {f : Space n → H} (h : MemLp f 2 volume) :
    ⇑(jetColumn f) =ᵐ[volume] f := by
  simpa [jetColumn,h] using h.coeFn_toLp

private theorem jetColumn_gradient {p : ℕ} {J : List (Fin n) → Space n → H}
    (jet : IsHilbertSobolevJet p J) (w : List (Fin n)) (hw : w.length < p) :
    HasHilbertWeakGradientN (jetColumn (J w)) (fun j => jetColumn (J (j::w))) :=
  weakGradient_congr_ae (jet.weak w hw) (jetColumn_ae (jet.memLp w hw.le)).symm
    (fun j => (jetColumn_ae (jet.memLp (j::w) (by simpa using hw))).symm)

private theorem gradient_add {f v : Column n H} {g h : Fin n → Column n H}
    (a : HasHilbertWeakGradientN f (fun j => g j)) (b : HasHilbertWeakGradientN v (fun j => h j)) :
    HasHilbertWeakGradientN (f+v : Column n H) (fun j => (g j+h j : Column n H)) := by
  apply (weakGradient_iff_tests _ _).mpr
  intro φ hd hc e
  have x := (weakGradient_iff_tests _ _).mp a φ hd hc e
  have y := (weakGradient_iff_tests _ _).mp b φ hd hc e
  simp only [map_add,smul_add,Finset.sum_add_distrib]
  linear_combination (norm := abel) x + y

private theorem gradient_smul (c : ℝ) {f : Column n H} {g : Fin n → Column n H}
    (a : HasHilbertWeakGradientN f (fun j => g j)) :
    HasHilbertWeakGradientN (c • f : Column n H) (fun j => (c • g j : Column n H)) := by
  apply (weakGradient_iff_tests _ _).mpr
  intro φ hd hc v
  have x := congrArg (c • ·) ((weakGradient_iff_tests _ _).mp a φ hd hc v)
  simpa only [map_smul,smul_add,Finset.smul_sum,smul_comm c,smul_zero] using x

private theorem gradient_sum {ι : Type*} (s : Finset ι) (f : ι → Column n H)
    (g : ι → Fin n → Column n H) (weak : ∀ i ∈ s, HasHilbertWeakGradientN (f i) (fun j => g i j)) :
    HasHilbertWeakGradientN (∑ i ∈ s, f i : Column n H) (fun j => (∑ i ∈ s, g i j : Column n H)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply (weakGradient_iff_tests _ _).mpr
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact gradient_add (weak a (Finset.mem_insert_self ..))
      (ih fun i h => weak i (Finset.mem_insert_of_mem h))

/-- The full right side after moving the gauge drift and the energy shift to the
source. Only diagonal products bᵢ∂ᵢU occur. -/
def physicalDriftSource (κ : ℝ) (G J : List (Fin n) → Space n → H) (w : List (Fin n)) : Column n H :=
  jetColumn (G w) + (-1:ℝ) • (∑ j, jetColumn (chartCutoffJet (liftDriftComponent κ j)
    (fun v => J (v++[j])) w)) + (κ^2/2) • jetColumn (J w)

private theorem source_gradient {κ : ℝ} {p : ℕ} {G J : List (Fin n) → Space n → H}
    (source : IsHilbertSobolevJet p G) (u : IsHilbertSobolevJet p J)
    (products : ∀ j, IsHilbertSobolevJet p (chartCutoffJet (liftDriftComponent κ j) (fun v => J (v++[j]))))
    (w : List (Fin n)) (hw : w.length < p) :
    HasHilbertWeakGradientN (physicalDriftSource κ G J w) (fun i => physicalDriftSource κ G J (i::w)) := by
  apply gradient_add _ (gradient_smul _ (jetColumn_gradient u w hw))
  apply gradient_add (jetColumn_gradient source w hw)
  apply gradient_smul
  exact gradient_sum Finset.univ _ _ (fun j _ => jetColumn_gradient (products j) w hw)

/-- Before the radial endpoint one only uses the ordinary Hardy inequality at the
available order. -/
theorem physicalDriftSource_subcritical {κ : ℝ} {p : ℕ} {G J : List (Fin n) → Space n → H}
    (source : IsHilbertSobolevJet p G) (u : IsHilbertSobolevJet (p+1) J) (dimension : 2 ≤ n)
    (short : 2*p < n) (w : List (Fin n)) (hw : w.length < p) :
    HasHilbertWeakGradientN (physicalDriftSource κ G J w) (fun i => physicalDriftSource κ G J (i::w)) :=
  source_gradient source ⟨fun v h => u.memLp v (by omega), fun v h => u.weak v (by omega)⟩ (fun j => liftDrift_gradient_product_subcritical u dimension short κ j j) w hw

/-- At the last level the radial Hardy bound supplies the full right side, including
dimension three. -/
theorem physicalDriftSource_critical (k : ℕ) {κ : ℝ}
    {G J : List (Fin (2*k+3)) → Space (2*k+3) → H} (source : IsHilbertSobolevJet (k+2) G)
    (u : IsHilbertSobolevJet (k+3) J) {f : ℝ → H} (radial : J [] =ᵐ[volume] fun x => f ‖x‖)
    (w : List (Fin (2*k+3))) (hw : w.length < k+2) :
    HasHilbertWeakGradientN (physicalDriftSource κ G J w) (fun i => physicalDriftSource κ G J (i::w)) :=
  source_gradient source ⟨fun v h => u.memLp v (by omega), fun v h => u.weak v (by omega)⟩ (fun j => liftDrift_gradient_product k u radial κ j j) w hw

/-- With zero nuclear charge the entire source row is the original forcing, at all
orders. This identity requires no radiality or Hardy hypothesis. -/
@[simp] theorem physicalDriftSource_zero (G J : List (Fin n) → Space n → H) (w : List (Fin n)) :
    physicalDriftSource 0 G J w = jetColumn (G w) := by
  have h (j : Fin n) : chartCutoffJet (liftDriftComponent 0 j) (fun v => J (v++[j])) w = 0 :=
    funext fun x => liftDrift_zero_charge j _ w x
  have zero : jetColumn (0 : Space n → H) = 0 := by simp [jetColumn]
  simp [physicalDriftSource,h,zero]

end ThermalCrystals.Ground.LiftRegularity
