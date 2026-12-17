import ThermalCrystals.Ground.TransportObjects

/-!
# Signed transport: the smear energy as a pair sum, the field budget as a field integral

Two identities for the configuration-level objects of `TransportObjects`:

* `smearEnergy_eq_pairSum` (A1): `E_η(X) = (n/2) S_a(0) + ∑_{j<i} S_a(y_i - y_j)` with
  `S_a = symmetricSmearPair S G η`, from the Dirichlet identity `dirichletFieldEnergy_list` and
  the pairing of smeared charge lists `smear_pairing_list`;
* `fieldBudget_eq_field` (A2): the field budget `F_O` is the integral over `O` of the squared
  library field at the projected point `c + v`, from `smeared_chart_gradient`.
-/

noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

/-- A full double sum splits into its diagonal and the two triangles. -/
private theorem ordered_pair_sum {n : ℕ} (r : Fin n → Cell) (k : Cell → ℝ) :
    (∑ i, ∑ j, k (r i - r j)) =
      n * k 0 + ∑ i, ∑ j ∈ Finset.Iio i, (k (r i - r j) + k (r j - r i)) := by
  classical
  let F (i j : Fin n) := k (r i - r j)
  have tri (f : Fin n → Fin n → ℝ) (i : Fin n) :
      (∑ j ∈ Finset.Iio i, f i j) = ∑ j, if j < i then f i j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have pt (i j : Fin n) : F i j = (if j = i then k 0 else 0) +
      (if j < i then F i j else 0) + (if i < j then F i j else 0) := by
    rcases lt_trichotomy j i with h | h | h
    · simp [h, h.ne, h.not_gt]
    · subst j
      simp [F]
    · simp [h, h.ne', h.not_gt]
  have sw : (∑ i, ∑ j, if i < j then F i j else 0) =
      ∑ i, ∑ j, if j < i then F j i else 0 := Finset.sum_comm
  change (∑ i, ∑ j, F i j) = _
  conv_lhs => enter [2, i, 2, j]; rw [pt]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sw]
  simp_rw [tri (fun i j => k (r i - r j)), tri (fun i j => k (r j - r i))]
  dsimp [F]
  ring

/-- **(A1) Green double sum.** `E_η(X) = (n/2) S_a(0) + ∑_{j<i} S_a(y_i - y_j)` with
`S_a = symmetricSmearPair S G η` (`= G ∗ η ∗ η`). -/
theorem smearEnergy_eq_pairSum (S : Lattice) (G : Cell → ℝ) (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (n : ℕ) (q : Fin n → Cell × Fin 2) :
    smearEnergy S G η q =
      (n : ℝ) / 2 * symmetricSmearPair S G η 0 + pairEnergy (symmetricSmearPair S G η) q := by
  have hsum : (∫ θ, smearedCharge S η (electronCharges q) θ *
      smearedPotential S G η (electronCharges q) θ ∂cellMeasure S) =
      ∑ i, ∑ j, smearPair S G η ((q i).1 - (q j).1) := by
    rw [smear_pairing_list S hG η]
    simp [electronCharges, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  have hk0 : symmetricSmearPair S G η 0 = smearPair S G η 0 := by
    simp [symmetricSmearPair]
  have hk (d : Cell) :
      smearPair S G η d + smearPair S G η (-d) = 2 * symmetricSmearPair S G η d := by
    unfold symmetricSmearPair
    ring
  have hpair : (∑ i, ∑ j ∈ Finset.Iio i, (smearPair S G η ((q i).1 - (q j).1) +
      smearPair S G η ((q j).1 - (q i).1))) = 2 * pairEnergy (symmetricSmearPair S G η) q := by
    unfold pairEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hk, neg_sub]
  unfold smearEnergy
  rw [dirichletFieldEnergy_list S hG η, hsum, ordered_pair_sum (fun i => (q i).1), hpair, hk0]
  field_simp
  ring

/-- **(A2) The field budget in field form:** `F_O(X)` is the integral over the displacements
`v ∈ O` of the squared library field of the electron list at the projection of `c + v`. -/
theorem fieldBudget_eq_field (S : Lattice) (G : Cell → ℝ) (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (c : Phys) (O : Set Phys) (n : ℕ) (q : Fin n → Cell × Fin 2) :
    fieldBudget S G η c O q =
      ∫ v in O, ‖neutralField S G η (electronCharges q) (toCell (toCoord S (c + v)))‖ ^ 2 := by
  have hpt (v : Phys) :
      ‖gradient (smearChart S G η (electronCharges q) (toCoord S c)) v‖ ^ 2 =
        ‖neutralField S G η (electronCharges q) (toCell (toCoord S (c + v)))‖ ^ 2 := by
    have hadd : toCoord S (c + v) = toCoord S c + toCoord S v := Matrix.mulVec_add _ _ _
    change ‖gradient (fun r => smearedPotential S G η (electronCharges q)
      (toCell (toCoord S c + toCoord S r))) v‖ ^ 2 = _
    rw [smeared_chart_gradient S hG η (electronCharges q) (toCoord S c) v, norm_neg, hadd]
  rw [fieldBudget_eq, funext hpt]

end Transport

end ThermalCrystals.Ground
