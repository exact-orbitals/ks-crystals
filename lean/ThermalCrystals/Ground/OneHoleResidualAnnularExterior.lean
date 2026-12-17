import ThermalCrystals.Ground.OneHoleHarmonicTrace

/-! # Continuity at the trace in the fixed-cell exterior graph

The coefficient D below is allowed to depend on the whole cell. It is
used only for integrability of finitely many derivatives of the given jet.
-/

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary Transport
open private secondCountable_of_injective_hilbert_map from ThermalCrystals.Ground.OneHoleFormTrace
open private oneHoleExteriorGraph_norm_sq from ThermalCrystals.Ground.OneHoleExteriorForm

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l
local notation "H" => ColumnSpace S n

private theorem graph_mass (z : Cell) (w C : ℝ)
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (oneHoleExteriorGraph S n z w)]
    [BorelSpace (oneHoleExteriorGraph S n z w)]
    [SecondCountableTopology (oneHoleExteriorGraph S n z w)]
    (hI : MeasurableEmbedding (oneHoleExteriorEmbed S n z w))
    {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → H) (hu : MemLp u 2 volume)
    (hd : ∀ᵐ X, OneHoleFormDomain z w (u X))
    (hq : Integrable (fun X => holeForm E z (u X) + C * ‖u X‖ ^ 2) volume) :
    Integrable (fun X => ‖hI.invFun (u X)‖ ^ 2) volume := by
  obtain ⟨_, _, D, _, _, _, bound⟩ := E.oneHole_fixed_form_bounds z
  have hm : AEStronglyMeasurable (fun X => hI.invFun (u X)) volume :=
    (hI.measurable_invFun.comp_aemeasurable hu.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  refine ((hq.const_mul 4).add (hi.const_mul (1 + 4*(D-C)))).mono' (hm.norm.pow 2) ?_
  filter_upwards [hd] with X hX
  have ran : u X ∈ range (oneHoleExteriorEmbed S n z w) := by
    rw [range_oneHoleExteriorEmbed]
    exact hX
  have he := hI.leftInverse_invFun.rightInvOn_range ran
  have low := (bound (u X) (hX.toSpectatorFormDomain E z z w)).1
  change ‖‖hI.invFun (u X)‖ ^ 2‖ ≤
    4 * (holeForm E z (u X) + C * ‖u X‖ ^ 2) + (1 + 4*(D-C)) * ‖u X‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _), oneHoleExteriorGraph_norm_sq, he]
  linarith only [low]

/-- Lift the *same* wider jet. Its continuous graph representative has the
prescribed trace and evaluates to the original masked profile on the ball. -/
theorem continuous_exterior_profile (c : Phys) (Z δ : ℝ) (k : ℕ) (a : Fin (2*k+1))
    {r C : ℝ} (J : List (Fin (2*k+3)) → PartialWaveSpace k → H)
    (hj : IsHilbertSobolevJet (k+4) J)
    (profile : ∀ᵐ X, X ∈ ball 0 r → J [] X = oneHoleMaskedLiftedProfile E c Z δ k a X)
    (zero : hilbertRep (J []) 0 = oneHoleMaskedTrace E c Z δ k a)
    (levels : ∀ t : List (Fin (2*k+3)), t.length ≤ k+3 →
      (∀ᵐ X, OneHoleFormDomain (cellPoint S c) (δ/(l:ℝ)) (J t X)) ∧
      Integrable (fun X => holeForm E (cellPoint S c) (J t X) + C * ‖J t X‖ ^ 2) volume) :
    let z := cellPoint S c
    let w := δ/(l:ℝ)
    let I := oneHoleExteriorEmbed S n z w
    ∃ V : PartialWaveSpace k → oneHoleExteriorGraph S n z w, Continuous V ∧
      I (V 0) = oneHoleMaskedTrace E c Z δ k a ∧
      ∀ᵐ X, X ∈ ball 0 r → I (V X) = oneHoleMaskedLiftedProfile E c Z δ k a X := by
  intro z w I
  let Q := ↥(oneHoleExteriorGraph S n z w)
  let _ : InnerProductSpace ℝ Q := InnerProductSpace.rclikeToReal ℂ Q
  let _ : SecondCountableTopology Q :=
    secondCountable_of_injective_hilbert_map I (oneHoleExteriorEmbed_injective S n z w)
  let _ : MeasurableSpace Q := borel Q
  let _ : BorelSpace Q := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  have hI : MeasurableEmbedding I := I.continuous.measurableEmbedding
    (oneHoleExteriorEmbed_injective S n z w)
  have short : IsHilbertSobolevJet (k+3) J := by
    simpa only [List.append_nil] using hj.from_component (i := k+3) [] (by simp)
  have rangeJ (t : List (Fin (2*k+3))) (ht : t.length ≤ k+3) :
      ∀ᵐ X, J t X ∈ range (I.restrictScalars ℝ) := by
    change ∀ᵐ X, J t X ∈ range (oneHoleExteriorEmbed S n z w)
    rw [range_oneHoleExteriorEmbed]
    exact (levels t ht).1
  have hi (t : List (Fin (2*k+3))) (ht : t.length ≤ k+3) :
      Integrable (fun X => ‖hI.invFun (J t X)‖ ^ 2) volume :=
    graph_mass E z w C hI (J t) (short.memLp t ht) (levels t ht).1 (levels t ht).2
  obtain ⟨hQ, eq⟩ := oneHole_ambient_jet_lift_holds (2*k+3) (k+3) Q H
    (I.restrictScalars ℝ) hI J short rangeJ hi
  let u := fun X => hI.invFun (J [] X)
  obtain ⟨cont, rep⟩ := sobolevEmbed_continuous_ae hQ (show 2*k+3 < 2*(k+3) by omega)
  refine ⟨hilbertRep u, cont, ?_, ?_⟩
  · have h := (hilbertRep_map_clm (I.restrictScalars ℝ) u cont rep).symm.trans
      (hilbertRep_congr_ae (eq [] (by simp)))
    exact (congrFun h 0).trans zero
  · filter_upwards [rep, eq [] (by simp), profile] with X hX he hp hx
    exact (congrArg I hX).trans (he.trans (hp hx))

end ThermalCrystals.Ground.AnnularResidual
