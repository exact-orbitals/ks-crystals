import ThermalCrystals.Ground.OneHoleResidualAnnularJet
import ThermalCrystals.Ground.OneHoleResidualAnnularStress

/-! # Kinetic readout of the literal annular test -/

noncomputable section

open Filter MeasureTheory Metric Set

namespace ThermalCrystals.Ground.AnnularResidual

open CuspRadialTests PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- Only the zeroth entry of the explicit jet is identified with the chart.
The adjoint test has the same annular support restriction as the test itself. -/
theorem tested_kinetic (c : Phys) (Z δ N : ℝ) (k : ℕ) (a : Fin (2*k+1))
    (J : List (Fin (2*k+3)) → PartialWaveSpace k → ColumnSpace S n)
    (hj : IsHilbertSobolevJet (k+4) J) {r s : ℝ} (hs : 0 < s) (sr : s ≤ r)
    (hu : ∀ᵐ X, X ∈ ball 0 r → J [] X = oneHoleMaskedLiftedProfile E c Z δ k a X)
    {bc : Fin 3 → ℝ} (chart : ball c s ⊆ hardyChartRegion S bc) :
    let κ := oneHoleCuspRate Z k
    ∃ f : ℝ → ℝ, Good s f ∧
      (∀ X : PartialWaveSpace k, f ‖X‖ = oneHoleResidualAnnularTest k s X) ∧
      Integrable (fun x => test k a Z f x • forcing E c Z δ N x) volume ∧
      (∫ X, oneHoleResidualAnnularTest k s X • oneHoleResidualJetBase κ (κ^2/2+N) J X) =
        (partialWaveArea k).toReal • ∫ x, test k a Z f x • forcing E c Z δ N x := by
  intro κ
  let b := κ^2/2 + N
  obtain ⟨f, hf, eqf⟩ := profile k hs
  obtain ⟨hi, e⟩ := stress_test E c Z δ N k a hs chart hf
  refine ⟨f, hf, eqf, hi, ?_⟩
  have hg := good_adjointRad k κ b hf
  have hjet := jet_adjoint (k := k) hj κ b hf
  simp_rw [eqf] at hjet
  refine hjet.trans (Eq.trans ?_ (((polar_chart E c Z δ k a hs hg).2).trans
    (congrArg ((partialWaveArea k).toReal • ·) e)))
  apply integral_congr_ae
  filter_upwards [hu] with X hX
  by_cases small : ‖X‖ < s
  · rw [hX (mem_ball_zero_iff.mpr (small.trans_le sr))]
  · have hz : adjointRad k κ b f ‖X‖ = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => small (hg.2.2 h).2)
    rw [hz, zero_smul, zero_smul]

end ThermalCrystals.Ground.AnnularResidual
