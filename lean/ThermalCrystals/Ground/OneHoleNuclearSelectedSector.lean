import ThermalCrystals.Ground.OneHoleNuclearSelectedKinetic

/-! # First derivative of the selected column from the sector energy

The labelled derivative uses one factor of the local count. The
sector energy supplies that count plus one, on the same physical ball.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private lintegral_columnMeasure from ThermalCrystals.Ground.SpectatorForm
open private selectedJet_first_energy from ThermalCrystals.Ground.OneHoleNuclearSelectedKinetic

/-- The second sector cost in the weighted patch kinetic bound, including
all occupied levels, both tag spins and every spectator label. -/
def oneHoleNuclear_sectorEnergy (S : Lattice) {n : ℕ}
    (y : Phys) (b : ℝ) (z : ColumnSpace S n) : ℝ≥0∞ :=
  let U := radialCoreBall S y b
  (∑' j : ℕ, ∑ σ : Fin 2,
    ∫⁻ q, ENNReal.ofReal
        ((1 + taggedCount U q) *
          ∑ i : Fin n,
            U.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ∑ d : Fin 3, ‖hardySectorGradient S (columnSlice z j σ) i d q‖ ^ 2)
      ∂fermionConfigMeasure S n)

private theorem labelled_kinetic_le {n : ℕ} (U : Set Cell) (q : SectorConfig n)
    (g : Fin n → Fin 3 → ℂ) :
    (∑ d : Fin 3, ∑ i : Fin n,
      U.indicator (fun _ => (1 : ℝ≥0∞)) (q i).1 * ENNReal.ofReal (taggedCount U q) *
        ‖g i d‖ₑ ^ 2) ≤
      ENNReal.ofReal ((1 + taggedCount U q) *
        ∑ i : Fin n, U.indicator (fun _ => (1 : ℝ)) (q i).1 * ∑ d : Fin 3, ‖g i d‖ ^ 2) := by
  have hN := LocalBudget.taggedCount_nonneg U q
  have hpos (i : Fin n) : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (q i).1 *
      ∑ d : Fin 3, ‖g i d‖ ^ 2 :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.sum_comm, ENNReal.ofReal_mul (add_nonneg zero_le_one hN),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hpos i), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : (q i).1 ∈ U
  · simp only [Set.indicator_of_mem hi, one_mul]
    rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (by linarith : taggedCount U q ≤ 1 + taggedCount U q)) zero_le
  · simp [Set.indicator_of_notMem hi]

/-- Integrating the selected derivative never costs a factor depending
on the number of particles beyond the sector energy. -/
theorem oneHoleNuclear_countKinetic_le_sector (S : Lattice) {n : ℕ} (z : ColumnSpace S n)
    (y : Phys) (r : ℝ) :
    (∑ d, oneHoleNuclear_countKinetic S z y r d) ≤ oneHoleNuclear_sectorEnergy S y r z := by
  let U := radialCoreBall S y r
  let χ := U.indicator (fun _ => (1 : ℝ≥0∞))
  let G (d : Fin 3) (i : Fin n) (p : ColumnIndex n) :=
    hardySectorGradient S (columnSlice z p.1 p.2.1) i d p.2.2
  let F (d : Fin 3) (i : Fin n) (p : ColumnIndex n) :=
    χ (p.2.2 i).1 * ENNReal.ofReal (taggedCount U p.2.2) * ‖G d i p‖ₑ ^ 2
  have hU : MeasurableSet U := measurableSet_radialCoreBall S y r
  have hχ : Measurable χ := measurable_const.indicator hU
  have hG (d i) : Measurable (G d i) := measurable_from_prod_countable_right fun j =>
    measurable_from_prod_countable_right fun σ =>
      (Lp.stronglyMeasurable (hardySectorGradient S (columnSlice z j σ) i d)).measurable
  have hF (d i) : Measurable (F d i) :=
    ((hχ.comp (measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd)))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_taggedCount hU).comp
        (measurable_snd.comp measurable_snd)))).mul ((hG d i).eNorm.pow_const 2)
  have hM (d) : Measurable (fun p => ∑ i, F d i p) :=
    Finset.measurable_sum _ fun i _ => hF d i
  have hAll : Measurable (fun p => ∑ d, ∑ i, F d i p) :=
    Finset.measurable_sum _ fun d _ => hM d
  calc
    _ = ∑ d, ∫⁻ p, ∑ i, F d i p ∂columnMeasure S n :=
      Finset.sum_congr rfl fun d _ =>
        (lintegral_finsetSum (μ := columnMeasure S n) Finset.univ (fun i _ => hF d i)).symm
    _ = ∫⁻ p, ∑ d, ∑ i, F d i p ∂columnMeasure S n :=
      (lintegral_finsetSum (μ := columnMeasure S n) Finset.univ (fun d _ => hM d)).symm
    _ ≤ _ := by
      rw [lintegral_columnMeasure hAll]
      unfold oneHoleNuclear_sectorEnergy
      refine ENNReal.tsum_le_tsum fun j => Finset.sum_le_sum fun σ _ => lintegral_mono fun q => ?_
      exact labelled_kinetic_le U q (fun i d => hardySectorGradient S (columnSlice z j σ) i d q)

/-- Local first derivative at the original nuclear radius. The operator
domain supplies the gradient columns. Finiteness is used only to return a
real bound on the integral. No uniform estimate on the residual is needed. -/
theorem oneHoleNuclear_selected_derivative
    {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (c y : Phys) (Z : ℝ) {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (k : ℕ) (a : Fin (2 * k + 1)) (hn : spectators M l = (spectators M l - 1) + 1)
    (hfit : Transport.ChartFits (Λ.supercell l hl) (2 * r₀))
    (hdom : SpectatorOperatorDomain E (Transport.cellPoint (Λ.supercell l hl) c)
      (oneHoleMaskedTrace E c Z δ k a)) :
    let S := Λ.supercell l hl
    let z := oneHoleMaskedTrace E c Z δ k a
    let T := oneHoleNuclear_sectorEnergy S y (2 * r₀) z
    T ≠ ∞ →
    ∃ (O : Set Phys) (J : List (Fin 3) → Phys → ColumnSpace' S (spectators M l - 1)),
      IsOpen O ∧ closedBall y (2 * r₀) ⊆ O ∧ IsHilbertSobolevJetOn O 1 J ∧
      (∀ᵐ x ∂volume.restrict (closedBall y (2 * r₀)),
        J [] x = nuclearRestCountMul S (spectators M l - 1) y (2 * r₀)
          (singleSelection S hn z (Transport.cellPoint S x))) ∧
      (∑ w : Fin 1 → Fin 3, ∫ x in closedBall y (2 * r₀),
        ‖J (List.ofFn w) x‖ ^ 2) ≤ T.toReal := by
  intro S z T hT
  obtain ⟨D, hD, hJ⟩ := oneHoleNuclear_selected_weighted_weak_jet E c y Z hδ hr₀ k a hn hfit hdom
  refine ⟨ball y (3 * r₀), _, isOpen_ball, closedBall_subset_ball (by linarith), hJ,
    ae_of_all _ fun _ => rfl, selectedJet_first_energy hr₀ hJ ENNReal.toReal_nonneg ?_⟩
  rw [ENNReal.ofReal_toReal hT]
  refine le_trans (Finset.sum_le_sum fun d _ => ?_)
    (oneHoleNuclear_countKinetic_le_sector S z y (2 * r₀))
  exact (oneHoleNuclear_selected_gradient_energy_eq hn z hdom.fermion hdom.memH1
    y (by positivity) hfit d (D (tagSlot hn) d) (hD (tagSlot hn) d)).le

end ThermalCrystals.Ground
