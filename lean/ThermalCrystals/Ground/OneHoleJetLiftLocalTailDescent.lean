module

public import ThermalCrystals.Ground.OneHoleJetLiftLocalPlateau

/-! A weak Cartesian derivative lowers the angular threshold of a column by at most one degree. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnRegularity
attribute [local instance] InnerProductSpace.complexToReal
-- Pair the projected energy graph in the real inner product.
attribute [local instance 2200] tailLawGraphInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

omit [TopologicalSpace.SeparableSpace H] in
/-- The chart error has the angular tail prescribed by the two energy graph projections. -/
private theorem high_error_law (k : ℕ) (φ : Cutoff 3)
    (w : energyGraph 3 ((ContinuousLinearMap.id ℂ H).restrictScalars ℝ))
    (T P : energyGraph 3 ((ContinuousLinearMap.id ℂ H).restrictScalars ℝ) →
      energyGraph 3 ((ContinuousLinearMap.id ℂ H).restrictScalars ℝ))
    (read : ∀ z, energyValue _ (T z) = angularTail k (energyValue _ z))
    (pair : ∀ a b, inner ℝ (T a) b = inner ℝ a (T b))
    (dual : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (keep : P w = w) (cut : T (cutEnergy _ φ w) = cutEnergy _ φ w)
    (other : ∀ z, P (cutEnergy _ φ z) = P (cutEnergy _ φ (T z))) :
    angularTail k (chartError ((ContinuousLinearMap.id ℂ H).restrictScalars ℝ) φ w) =
      chartError ((ContinuousLinearMap.id ℂ H).restrictScalars ℝ) φ w := by
  let I := (ContinuousLinearMap.id ℂ H).restrictScalars ℝ
  apply eq_of_inner_energyValue
  intro z
  have same : inner ℝ w (cutEnergy I φ z) = inner ℝ w (cutEnergy I φ (T z)) := by
    calc
      _ = inner ℝ (P w) (cutEnergy I φ z) := by rw [keep]
      _ = _ := by rw [dual,other,← dual,keep]
  have a := chart_energy_commutator I φ w (T z)
  rw [← pair,cut,← same] at a
  rw [inner_angularTail,← read z]
  linarith only [a,chart_energy_commutator I φ w z]

private theorem high_error (k : ℕ) (i : Fin 3) (τ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, τ x = p ‖x‖)
    (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) (high : angularTail (k+1) u = u) :
    let φ := oneHoleCoordCut τ i
    angularTail k (oneHoleCutError φ u g) = oneHoleCutError φ u g := by
  intro φ
  let E := ContinuousLinearMap.id ℂ H
  let I := E.restrictScalars ℝ
  obtain ⟨T,read,pair⟩ := exists_angularTail_graph k E
  obtain ⟨P,val,dual⟩ := exists_angularTail_graph (k+1) E
  let w := energyOf I u g (by rw [show I.compLpL 2 volume u = u from id_compLpL u]; exact weak)
  have wu : energyValue I w = u := id_compLpL u
  have wg (j) : energyGradient I j w = g j := gradientRow_energyRows u g j
  have keep : P w = w := by
    apply energyValue_injective I (fun _ _ h => h)
    rw [val,wu,high]
  have cut : T (cutEnergy I φ w) = cutEnergy I φ w := by
    apply energyValue_injective I (fun _ _ h => h)
    rw [read,cutEnergy_value,wu]
    simpa only [high] using coord_dual k i τ rad u
  have other (z : energyGraph 3 I) : P (cutEnergy I φ z) = P (cutEnergy I φ (T z)) := by
    apply energyValue_injective I (fun _ _ h => h)
    rw [val,val,cutEnergy_value,cutEnergy_value]
    exact (oneHole_tail_coord_cut k i τ rad _).trans
      (congrArg (fun t => angularTail (k+1) (cutColumn φ t)) (read z).symm)
  have law : angularTail k (chartError I φ w) = chartError I φ w :=
    high_error_law k φ w T P read pair dual keep cut other
  simpa only [chartError,oneHoleCutError,wu,wg] using law

/-- Weak Cartesian differentiation of a high angular column decreases its angular threshold by at
most one. -/
theorem oneHole_tail_derivative (k : ℕ) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) (high : angularTail (k+1) u = u)
    (i : Fin 3) : angularTail k (g i) = g i := by
  have local_eq (n : ℕ) : ∀ᵐ x ∂volume, ‖x‖ < (n:ℝ)+1 → angularTail k (g i) x = g i x := by
    let r := (n:ℝ)+1
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨χ,sub,flat,rad⟩ := oneHole_regular_pad 3 hr (show r < r+1 by linarith)
      (show r+1 < r+2 by linarith)
    obtain ⟨τ,_,plateau,rad'⟩ := oneHole_regular_pad 3 (show 0 < r+2 by linarith)
      (show r+2 < r+3 by linarith) (show r+3 < r+4 by linarith)
    have p := plateau_error i χ τ (fun x hx => plateau x (sub hx)) u g
    have eq : cutColumn χ (angularTail k (g i)) = cutColumn χ (g i) := by
      rw [← angularTail_radial_cut k χ rad,← p,angularTail_radial_cut k χ rad,
        high_error k i τ rad' u g weak high]
    have ce := cutColumn_ae χ (angularTail k (g i))
    rw [eq] at ce
    filter_upwards [ce,cutColumn_ae χ (g i)] with x a b hx
    have one := (flat x (mem_ball_zero_iff.mpr hx)).eq_of_nhds
    simpa only [one,one_smul] using a.symm.trans b
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr local_eq] with x h
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact h n (by linarith)

end ThermalCrystals.Ground.LiftRegularity
