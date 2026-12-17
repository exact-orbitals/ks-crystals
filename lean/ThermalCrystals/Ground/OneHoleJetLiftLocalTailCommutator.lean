import ThermalCrystals.Ground.OneHoleJetLiftLocalTailRadial
import ThermalCrystals.Ground.OneHoleJetLiftProjectedRecovery
import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveCut

/-! # The radial cutoff commutator on an angular tail

In the energy pairing both the kinetic form and the radial cutoff
commute with the projection. Recover the whole error column by scalar
tests. Its two summands need never commute separately.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private raw_id from ThermalCrystals.Ground.OneHoleJetLiftModeTrace
open private tail_graph from ThermalCrystals.Ground.OneHoleJetLiftLocalTailLaw
open private tail_pair from ThermalCrystals.Ground.OneHoleJetLiftLocalTailOrder
open private tail_radial_cut from ThermalCrystals.Ground.OneHoleJetLiftLocalTailRadial
open private probe_tensor probe_pair from ThermalCrystals.Ground.OneHoleJetLiftProjectedRecovery
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem free_test_ext (u v : Column 3 H) :
    let I := (ContinuousLinearMap.id ℂ H).restrictScalars ℝ
    (∀ z : energyGraph 3 I, inner ℝ u (energyValue I z) = inner ℝ v (energyValue I z)) →
      u = v := by
  intro I pair
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro ψ s c
  apply ext_inner_right ℝ
  intro b
  let t := jetColumn (fun x => ψ x • b)
  let d := fun i : Fin 3 => jetColumn (fun x => fderiv ℝ ψ x (EuclideanSpace.single i (1:ℝ)) • b)
  have idt : I.compLpL 2 volume t = t := raw_id t
  let z := energyOf I t d (by rw [idt]; exact probe_tensor ψ s c b)
  have read : energyValue I z = t := idt
  have test := pair z
  rw [read] at test
  rw [← probe_pair ψ s.continuous c b u,← probe_pair ψ s.continuous c b v]
  -- The column inner product is the L2 one on the real structure of `H`.
  have comm (w : Column 3 H) : inner ℝ t w = inner ℝ w t :=
    @real_inner_comm _ _ MeasureTheory.L2.innerProductSpace w t
  rw [comm u,comm v]
  exact test

/-- The physical product rule before estimating any derivatives.
Only weak gradients of the two columns enter. -/
theorem oneHole_tail_commutator (k : ℕ) (φ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, φ x = p ‖x‖) (u : Column 3 H)
    (g v : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN u (fun i => g i))
    (high : HasHilbertWeakGradientN (angularTail k u) (fun i => v i)) :
    angularTail k (∑ j, (cutColumn (cutDeriv j φ) (g j) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) u)) =
    ∑ j, (cutColumn (cutDeriv j φ) (v j) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) (angularTail k u)) := by
  let E := ContinuousLinearMap.id ℂ H
  let I := E.restrictScalars ℝ
  obtain ⟨T,read,pair⟩ := tail_graph k E
  have commute (z : energyGraph 3 I) : T (cutEnergy I φ z) = cutEnergy I φ (T z) := by
    apply energyValue_injective I (fun _ _ h => h)
    rw [read,cutEnergy_value,cutEnergy_value,read,tail_radial_cut k φ rad]
  have value (w : energyGraph 3 I) :
      angularTail k (chartError I φ w) = chartError I φ (T w) := by
    apply free_test_ext
    intro z
    rw [tail_pair,← read z]
    have lhs := chart_energy_commutator I φ w (T z)
    have rhs := chart_energy_commutator I φ (T w) z
    rw [← commute w,pair,pair,commute z] at rhs
    linarith only [lhs,rhs]
  have idu : I.compLpL 2 volume u = u := raw_id u
  let w := energyOf I u g (by rw [idu]; exact weak)
  have wu : energyValue I w = u := idu
  have tv : energyValue I (T w) = angularTail k u := (read w).trans (congrArg (angularTail k) wu)
  have grad (z : energyGraph 3 I) {a : Column 3 H} (eq : energyValue I z = a)
      (b : Fin 3 → Column 3 H) (h : HasHilbertWeakGradientN a (fun i => b i)) :
      ∀ i, energyGradient I i z = b i := by
    intro i
    have d := difference_tendsto _ _ (energyValue_gradient I z) i
    rw [eq] at d
    exact tendsto_nhds_unique d (difference_tendsto _ _ h i)
  simpa only [chartError,grad w wu g weak,grad (T w) tv v high,wu,tv] using value w

def oneHoleTailCutCost (s : ℕ) (D T : ℝ) : ℝ :=
  let A := 2^s * (D*T)
  3 * (A + |(1/2:ℝ)| * A)

/-- An order-s commutator requires s+1 derivatives of the high column
and s+2 of the cutoff. No derivatives above one of the full column
are required. -/
theorem oneHole_tail_commutator_order (k s : ℕ) (φ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, φ x = p ‖x‖) (u : Column 3 H)
    (g : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN u (fun i => g i))
    {D T : ℝ} (cap : OneHoleLocalCap (s+2) φ D)
    (top : OneHoleModeOrder (s+1) (angularTail k u) T) :
    OneHoleModeOrder s (angularTail k (∑ j, (cutColumn (cutDeriv j φ) (g j) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) u))) (oneHoleTailCutCost s D T) := by
  have val := oneHole_order_down top
  rw [OneHoleModeOrder] at top
  obtain ⟨_,v,high,paid⟩ := top
  rw [oneHole_tail_commutator k φ rad u g v weak high]
  unfold oneHoleTailCutCost
  refine oneHole_order_sum_three _ ?_
  intro i
  rw [OneHoleLocalCap] at cap
  have c := cap.2 i
  have d := oneHole_cap_down c
  rw [OneHoleLocalCap] at c
  exact oneHole_order_plus (oneHole_local_order_cut d (paid i))
    (oneHole_order_scale (oneHole_local_order_cut (c.2 i) val) (1/2))

end ThermalCrystals.Ground.LiftRegularity
