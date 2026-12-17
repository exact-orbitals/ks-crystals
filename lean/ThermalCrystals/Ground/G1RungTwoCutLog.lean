import ThermalCrystals.Ground.G1RungTwoCutBudget
import ThermalCrystals.Ground.TwoHoleShellRatesExpTower

/-! # The receiver cutoff commutes with every log step -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open private splits splits_length term from ThermalCrystals.Ground.HilbertSobolevCutoff
open private g1_list_get_sum from ThermalCrystals.Ground.G1RungTwoReceiverCutCost

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {Y : Set Phys} {k : ℕ} {L : ℝ}

/-- For each receiver the ordered cutoff expands into a finite sum
with scalar coefficients independent of the log variable. -/
private theorem g1_cut_steps (θ : Phys → ℝ) (hY : MeasurableSet Y)
    (V : ℕ → List (Fin 3) → ℝ → Phys → K)
    (hV : ∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      (∀ i ≤ k+1, LocallyIntegrableOn (fun x => V i v x y) (Iio L)) ∧
      ∀ i < k+1, HasLogShellDerivativeOn (Iio L) (fun x => V i v x y) (fun x => V (i+1) v x y))
    (v : List (Fin 3)) (hv : v.length ≤ 2) :
    ∀ᵐ y : Phys,
      (∀ i ≤ k+1, LocallyIntegrableOn (fun x => g1ReceiverCut θ Y V i v x y) (Iio L)) ∧
      ∀ i < k+1, HasLogShellDerivativeOn (Iio L) (fun x => g1ReceiverCut θ Y V i v x y)
        (fun x => g1ReceiverCut θ Y V (i+1) v x y) := by
  let p := fun i : Fin (splits v).length => (splits v).get i
  have short (i) : (p i).2.length ≤ 2 := by
    have h := splits_length (w := v) (t := p i) (List.get_mem (splits v) i)
    omega
  have all := ae_all_iff.mpr fun i => (ae_restrict_iff' hY).mp (hV (p i).2 (short i))
  filter_upwards [all] with y hy
  by_cases h : y ∈ Y
  · let c := fun i => hardyCartesianDerivative θ (p i).1 y
    let f := fun (j : ℕ) i (x : ℝ) => c i • V j (p i).2 x y
    have eq (j : ℕ) (x : ℝ) : g1ReceiverCut θ Y V j v x y = ∑ i, f j i x := by
      unfold g1ReceiverCut chartCutoffJet
      rw [g1_list_get_sum]
      simp only [term,indicator_of_mem h,f,c,p]
    have loc (j) (hj : j ≤ k+1) (i) : LocallyIntegrableOn (f j i) (Iio L) :=
      ((hy i h).1 j hj).smul (c i)
    simp only [eq]
    constructor
    · intro j hj
      rw [locallyIntegrableOn_iff isOpen_Iio.isLocallyClosed]
      intro S hS hc
      exact integrable_finsetSum Finset.univ (f := f j) fun i _ =>
        (loc j hj i).integrableOn_compact_subset hS hc
    · intro j hj
      refine ShellRates.HasLogShellDerivativeOn.finset_sum Finset.univ (f := f j) (df := f (j+1))
        (fun i _ => loc j hj.le i) (fun i _ => loc (j+1) hj i) ?_
      intro i _
      exact ShellRates.HasLogShellDerivativeOn.clm (c i • ContinuousLinearMap.id ℝ K)
        ((hy i h).1 j hj.le) ((hy i h).1 (j+1) hj) ((hy i h).2 j hj)
  · have zero (j : ℕ) (x : ℝ) : g1ReceiverCut θ Y V j v x y = 0 := by
      unfold g1ReceiverCut chartCutoffJet
      rw [g1_list_get_sum]
      simp [term,h]
    constructor
    · intro i hi
      simp only [zero]
      exact locallyIntegrableOn_const 0
    · intro i hi φ hd hc hs
      simp [zero]

/-- The signed sum uses the actual weak profiles separately supplied on Y.
The zero extension is in y alone. -/
theorem g1_rungTwo_cut_log (θ : Phys → ℝ) (hY : MeasurableSet Y)
    (V W : ℕ → List (Fin 3) → ℝ → Phys → K)
    (hV : ∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      (∀ i ≤ k+1, LocallyIntegrableOn (fun x => V i v x y) (Iio L)) ∧
      ∀ i < k+1, HasLogShellDerivativeOn (Iio L) (fun x => V i v x y) (fun x => V (i+1) v x y))
    (hW : ∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      (∀ i ≤ k+1, LocallyIntegrableOn (fun x => W i v x y) (Iio L)) ∧
      ∀ i < k+1, HasLogShellDerivativeOn (Iio L) (fun x => W i v x y) (fun x => W (i+1) v x y)) :
    let U := fun j v x y => g1ReceiverCut θ Y V j v x y + g1ReceiverCut θ Y W j v x y
    ∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y : Phys,
      ∀ i < k+1, HasLogShellDerivativeOn (Iio L) (fun x => U i v x y) (fun x => U (i+1) v x y) := by
  intro U v hv
  filter_upwards [g1_cut_steps θ hY V hV v hv,g1_cut_steps θ hY W hW v hv] with y a b
  intro i hi
  exact ShellRates.HasLogShellDerivativeOn.add' (a.1 i hi.le) (a.1 (i+1) hi) (b.1 i hi.le)
    (b.1 (i+1) hi) (a.2 i hi) (b.2 i hi)

end ThermalCrystals.Ground
