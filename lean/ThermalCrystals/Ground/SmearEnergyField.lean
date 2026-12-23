module

public import ThermalCrystals.Ground.LocalFlowEnergies

/-!
# The smear energy as a pair sum, the local field energy as an integral

Two identities for a configuration `X` of electrons:

* `smearEnergy_eq_pairSum`: `E_η(X) = (n/2) S_a(0) + ∑_{j<i} S_a(y_i - y_j)` with
  `S_a = symmetricSmearPair S G η`, from the Dirichlet identity `dirichletFieldEnergy_list` and
  the pairing of smeared charge lists `smear_pairing_list`;
* `localFieldEnergy_eq_field`: the local field energy `F_O` is the integral over `v ∈ O` of the squared
  field at the projection of `c + v`, from `smeared_chart_gradient`.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

/-- **Green double sum.** `E_η(X) = (n/2) S_a(0) + ∑_{j<i} S_a(y_i - y_j)` with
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

/-- **The local field energy:** `F_O(X)` is the integral over the displacements
`v ∈ O` of the squared smeared field of the electrons at the projection of `c + v`. -/
theorem localFieldEnergy_eq_field (S : Lattice) (G : Cell → ℝ) (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (c : Phys) (O : Set Phys) (n : ℕ) (q : Fin n → Cell × Fin 2) :
    localFieldEnergy S G η c O q =
      ∫ v in O, ‖neutralField S G η (electronCharges q) (toCell (toCoord S (c + v)))‖ ^ 2 := by
  have hpt (v : Phys) :
      ‖gradient (smearChart S G η (electronCharges q) (toCoord S c)) v‖ ^ 2 =
        ‖neutralField S G η (electronCharges q) (toCell (toCoord S (c + v)))‖ ^ 2 := by
    have hadd : toCoord S (c + v) = toCoord S c + toCoord S v := Matrix.mulVec_add _ _ _
    change ‖gradient (fun r => smearedPotential S G η (electronCharges q)
      (toCell (toCoord S c + toCoord S r))) v‖ ^ 2 = _
    rw [smeared_chart_gradient S hG η (electronCharges q) (toCoord S c) v, norm_neg, hadd]
  rw [localFieldEnergy_eq, funext hpt]

end Transport

end ThermalCrystals.Ground
