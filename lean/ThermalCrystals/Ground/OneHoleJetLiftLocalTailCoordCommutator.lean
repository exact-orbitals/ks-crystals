import ThermalCrystals.Ground.OneHoleJetLiftLocalTailCoordCut
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailCommutator

/-! # The projected coordinate commutator from the high column

In the free graph write M for multiplication by the coordinate cutoff.
The two identities needed in the test are E₊M = E₊ME and ME₊ = EME₊.
Only the second uses the ambient adjoint. Neither differentiates a
low harmonic in isolation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private tail_graph tailLawGraphInner from ThermalCrystals.Ground.OneHoleJetLiftLocalTailLaw
open private tail_pair from ThermalCrystals.Ground.OneHoleJetLiftLocalTailOrder
open private free_test_ext from ThermalCrystals.Ground.OneHoleJetLiftLocalTailCommutator
open private raw_id from ThermalCrystals.Ground.OneHoleJetLiftModeTrace
attribute [local instance] InnerProductSpace.complexToReal
-- State graph pairings with the same instance as `tail_graph`.
attribute [local instance 2200] tailLawGraphInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem coord_dual (k : ℕ) (i : Fin 3) (χ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖) (u : Column 3 H) :
    let φ := oneHoleCoordCut χ i
    angularTail k (cutColumn φ (angularTail (k+1) u)) =
      cutColumn φ (angularTail (k+1) u) := by
  intro φ
  -- Test against the L² real inner product, the one `tail_pair` is stated with.
  apply @ext_inner_right ℝ _ _ _ MeasureTheory.L2.innerProductSpace
  intro v
  rw [tail_pair,cutColumn_symmetric,cutColumn_symmetric,tail_pair,tail_pair]
  exact congrArg (inner ℝ u) (oneHole_tail_coord_cut k i χ rad v).symm

/-- The identity fibre map, viewed as a real map. -/
private abbrev idReal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →L[ℝ] H :=
  (ContinuousLinearMap.id ℂ H).restrictScalars ℝ

private theorem coord_left (k : ℕ) (i : Fin 3) (χ : Cutoff 3) (T P : energyGraph 3 (idReal H) → energyGraph 3 (idReal H))
    (read : ∀ w, energyValue (idReal H) (T w) = angularTail k (energyValue (idReal H) w))
    (val : ∀ w, energyValue (idReal H) (P w) = angularTail (k+1) (energyValue (idReal H) w))
    (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖) (w : energyGraph 3 (idReal H)) :
    P (cutEnergy (idReal H) (oneHoleCoordCut χ i) w) =
      P (cutEnergy (idReal H) (oneHoleCoordCut χ i) (T w)) := by
  apply energyValue_injective (idReal H) (fun _ _ h => h)
  rw [val,val,cutEnergy_value,cutEnergy_value,read]
  exact oneHole_tail_coord_cut k i χ rad _

private theorem coord_right (k : ℕ) (i : Fin 3) (χ : Cutoff 3) (T P : energyGraph 3 (idReal H) → energyGraph 3 (idReal H))
    (read : ∀ w, energyValue (idReal H) (T w) = angularTail k (energyValue (idReal H) w))
    (val : ∀ w, energyValue (idReal H) (P w) = angularTail (k+1) (energyValue (idReal H) w))
    (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖) (z : energyGraph 3 (idReal H)) :
    T (cutEnergy (idReal H) (oneHoleCoordCut χ i) (P z)) =
      cutEnergy (idReal H) (oneHoleCoordCut χ i) (P z) := by
  apply energyValue_injective (idReal H) (fun _ _ h => h)
  rw [read,cutEnergy_value,val]
  exact coord_dual k i χ rad _

private theorem coord_step (k : ℕ) (i : Fin 3) (χ : Cutoff 3) (T P : energyGraph 3 (idReal H) → energyGraph 3 (idReal H))
    (read : ∀ w, energyValue (idReal H) (T w) = angularTail k (energyValue (idReal H) w))
    (val : ∀ w, energyValue (idReal H) (P w) = angularTail (k+1) (energyValue (idReal H) w))
    (pair : ∀ w v, inner ℝ (T w) v = inner ℝ w (T v))
    (dual : ∀ w v, inner ℝ (P w) v = inner ℝ w (P v))
    (left : ∀ w, P (cutEnergy (idReal H) (oneHoleCoordCut χ i) w) =
      P (cutEnergy (idReal H) (oneHoleCoordCut χ i) (T w)))
    (right : ∀ z, T (cutEnergy (idReal H) (oneHoleCoordCut χ i) (P z)) =
      cutEnergy (idReal H) (oneHoleCoordCut χ i) (P z))
    (w : energyGraph 3 (idReal H)) :
    angularTail (k+1) (chartError (idReal H) (oneHoleCoordCut χ i) w) =
      angularTail (k+1) (chartError (idReal H) (oneHoleCoordCut χ i) (T w)) := by
  apply free_test_ext
  intro z
  rw [tail_pair,tail_pair,← val z]
  have lhs := chart_energy_commutator (idReal H) (oneHoleCoordCut χ i) w (P z)
  have rhs := chart_energy_commutator (idReal H) (oneHoleCoordCut χ i) (T w) (P z)
  rw [← dual,left,dual] at lhs
  rw [pair,right] at rhs
  linarith only [lhs,rhs]

/-- The angular tail of the chart error is unchanged when the column is first
projected. The three steps above are kept apart so that each has its own budget. -/
private theorem coord_law (k : ℕ) (i : Fin 3) (χ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖) :
    ∃ T : energyGraph 3 (idReal H) → energyGraph 3 (idReal H),
      (∀ w, energyValue (idReal H) (T w) = angularTail k (energyValue (idReal H) w)) ∧
      ∀ w, angularTail (k+1) (chartError (idReal H) (oneHoleCoordCut χ i) w) =
        angularTail (k+1) (chartError (idReal H) (oneHoleCoordCut χ i) (T w)) := by
  obtain ⟨T,read,pair⟩ := tail_graph k (ContinuousLinearMap.id ℂ H)
  obtain ⟨P,val,dual⟩ := tail_graph (k+1) (ContinuousLinearMap.id ℂ H)
  exact ⟨T,read,coord_step k i χ T P read val pair dual (coord_left k i χ T P read val rad)
    (coord_right k i χ T P read val rad)⟩

/-- Exact weak commutator with the change of angular threshold.
This requires only the physical gradient before projection. -/
theorem oneHole_tail_coord_commutator (k : ℕ) (i : Fin 3) (χ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖) (u : Column 3 H)
    (g v : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN u (fun j => g j))
    (high : HasHilbertWeakGradientN (angularTail k u) (fun j => v j)) :
    let φ := oneHoleCoordCut χ i
    angularTail (k+1) (∑ j, (cutColumn (cutDeriv j φ) (g j) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) u)) =
    angularTail (k+1) (∑ j, (cutColumn (cutDeriv j φ) (v j) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) (angularTail k u))) := by
  intro φ
  let I := (ContinuousLinearMap.id ℂ H).restrictScalars ℝ
  by_contra hne1
  obtain ⟨T,read,law⟩ := coord_law (H := H) k i χ rad
  apply hne1
  have idu : I.compLpL 2 volume u = u := raw_id u
  let w := energyOf I u g (by rw [idu]; exact weak)
  have wu : energyValue I w = u := idu
  have tv : energyValue I (T w) = angularTail k u := (read w).trans (congrArg (angularTail k) wu)
  have grad (z : energyGraph 3 I) {a : Column 3 H} (eq : energyValue I z = a)
      (b : Fin 3 → Column 3 H) (h : HasHilbertWeakGradientN a (fun j => b j)) :
      ∀ j, energyGradient I j z = b j := by
    intro j
    -- Rewrite the variable `a`, not the energy value inside the limit.
    have hz : HasHilbertWeakGradientN a (fun j => energyGradient I j z) := by
      rw [← eq]
      exact energyValue_gradient I z
    exact tendsto_nhds_unique (difference_tendsto a (fun j => energyGradient I j z) hz j)
      (difference_tendsto a b h j)
  have e₁ : chartError I φ w = ∑ j, (cutColumn (cutDeriv j φ) (g j) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) u) := by
    simp only [chartError,grad w wu g weak,wu]
  have e₂ : chartError I φ (T w) = ∑ j, (cutColumn (cutDeriv j φ) (v j) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) (angularTail k u)) := by
    simp only [chartError,grad (T w) tv v high,tv]
  exact (congrArg (angularTail (k+1)) e₁).symm.trans ((law w).trans (congrArg (angularTail (k+1)) e₂))

/-- At order four the high input needs five derivatives and the
coordinate cutoff needs six. The same estimate also pays the value. -/
theorem oneHole_tail_coord_bounds (k s : ℕ) (i : Fin 3) (χ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖) (u : Column 3 H)
    (g : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN u (fun j => g j))
    {D T : ℝ} (cap : OneHoleLocalCap (s+2) (oneHoleCoordCut χ i) D)
    (top : OneHoleModeOrder (s+1) (angularTail k u) T) :
    let φ := oneHoleCoordCut χ i
    OneHoleModeOrder (s+1) (angularTail (k+1) (cutColumn φ u))
        (oneHoleTailOrderCost (s+1) (2^(s+1)*(D*T))) ∧
    OneHoleModeOrder s (angularTail (k+1) (∑ j, (cutColumn (cutDeriv j φ) (g j) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) u)))
        (oneHoleTailOrderCost s (oneHoleTailCutCost s D T)) := by
  intro φ
  constructor
  · rw [oneHole_tail_coord_cut k i χ rad]
    exact oneHole_local_tail_order _ _ _ (oneHole_local_order_cut (oneHole_cap_down cap) top)
  have lower := oneHole_order_down top
  rw [OneHoleModeOrder] at top
  obtain ⟨_,v,high,paid⟩ := top
  rw [oneHole_tail_coord_commutator k i χ rad u g v weak high]
  apply oneHole_local_tail_order
  unfold oneHoleTailCutCost
  refine oneHole_order_sum_three _ ?_
  intro j
  rw [OneHoleLocalCap] at cap
  have c := cap.2 j
  have d := oneHole_cap_down c
  rw [OneHoleLocalCap] at c
  exact oneHole_order_plus (oneHole_local_order_cut d (paid j))
    (oneHole_order_scale (oneHole_local_order_cut (c.2 j) lower) (1/2))

end ThermalCrystals.Ground.LiftRegularity
