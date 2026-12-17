import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierEquation

/-! # Feed the physical squared-mask law to the descending induction

Use one unprojected carrier column for all coordinate products.
Only the signed increment is passed to the adjoint. The remaining
forcing includes the radial drift, both shifts and the entire cutoff
commutator. It is paid before the first difference quotient.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
local notation "Word" => List (Fin 3)

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace H]

theorem oneHole_carrier_apply (s : ℕ) (E : F →L[ℂ] H) (K₀ J₀ : H →L[ℂ] H)
    {C D X Y N P : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (G : Word → Phys → F →L[ℝ] F) (table : OneHoleMatrixRows (2*s) D G)
    (zero : G [] 0 = 0) (small : ∀ x u, ‖G [] x u‖ ≤ (1/4:ℝ)*‖u‖) :
    let I := E.restrictScalars ℝ
    let K := K₀.restrictScalars ℝ
    let J := J₀.restrictScalars ℝ
    ∀ (inj : Function.Injective I) (L : F →L[ℝ] F) (compat : I.comp L = K.comp I),
      K.toLinearMap.IsSymmetric →
      (∀ f : F, ‖L f‖^2 ≤ inner ℝ f (L (L f)) + ‖(Real.sqrt C • J) (I f)‖^2) →
    ∀ H₀ : F → Prop, (∀ f, H₀ (L (L f))) →
    ∀ (Z t : ℝ), |t| ≤ N → ∀ (u : energyGraph 3 I) (A : Column 3 H) (U : Set Phys),
      (∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
        (∀ᵐ x ∂volume, H₀ (energyTransverse I θ x)) →
          EnergyEquationAt I u θ (originalDriftForcing I Z (⇑A) u) 0) →
      (∀ φ : Cutoff 3, tsupport (⇑φ) ⊆ U → ∀ b : Column 3 F,
        I.compLpL 2 volume b = tagMaskedColumn φ K (energyValue I u) →
          ∀ᵐ x ∂volume, I.adjoint (tagMaskedColumn φ K (A - t • energyValue I u) x) = G [] x (b x)) →
    ∀ (V : Column 3 H) (d : Fin 3 → Column 3 H) (O : Set Phys),
      (∀ᵐ x ∂volume, x ∈ O → V x = K (energyValue I u x)) →
      HasHilbertWeakGradientN V (fun j => d j) →
    ∀ χ : Cutoff 3, tsupport (⇑χ) ⊆ U → tsupport (⇑χ) ⊆ O →
      let k := oneHoleLedgerFloor s
      let value := fun w => angularTail (k w) (tagMaskedColumn (oneHoleWordCut χ w) K (energyValue I u))
      let loss := fun w => angularTail (k w) (tagMaskedColumn (oneHoleWordCut χ w) J (energyValue I u))
      (∀ w : Word, w.length < s → OneHoleModeOrder (s+1) (value w) X) →
      (∀ w : Word, w.length < s → OneHoleModeOrder (s+1) (loss w) Y) →
      (∀ w : Word, w.length < s →
        OneHoleModeOrder s (angularTail (k w) (oneHoleDriftCut Z (oneHoleWordCut χ w) V d)) P) →
      ∀ w : Word, w.length < s → OneHoleModeOrder (s+2) (value w)
        (oneHoleLedgerCost s C (P + (N*X + |Z^2/2| * X)) X Y D (s-1)) := by
  intro I K J inj L compat sym ims H₀ range Z t ht u A U law signed V d O same weak χ sub inside
    k value loss high low rest
  let φ := oneHoleWordCut χ
  let W := energyTransverse I (transverseMask I L K compat u)
  let z := oneHoleWordValue χ W
  let f := fun w => tagMaskedColumn (φ w) K (A - t • energyValue I u)
  let total := fun w => angularTail (k w) (K.compLpL 2 volume
    (cutColumn (φ w) (originalDriftForcing I Z (⇑A) u) - chartError I (φ w) u))
  let g := fun w => total w - angularTail (k w) (f w)
  have supp (w : Word) : tsupport (⇑(φ w)) ⊆ U := (oneHole_word_support χ w).trans sub
  have pieces (w : Word) : ∃ v : energyGraph 3 I,
      energyValue I v = value w ∧ ∀ r, OneHoleIMSPair I C r v (total w) (loss w) :=
    oneHole_carrier_all_pairs (k w) E K₀ J₀ hC inj L compat sym ims H₀ range u
      (originalDriftForcing I Z (⇑A) u) U law (φ w) (supp w)
  choose v val pairs using pieces
  have rep (w : Word) : I.compLpL 2 volume (z w) = tagMaskedColumn (φ w) K (energyValue I u) :=
    oneHole_carrier_cut_value I L K compat u χ w
  have src (w : Word) (_ : w.length < s) : ∀ᵐ x ∂volume, I.adjoint (f w x) = G [] x (z w x) :=
    signed (φ w) (supp w) (z w) (rep w)
  have ev (w : Word) (_ : w.length < s) : energyTransverse I (v w) = angularTail (k w) (z w) :=
    oneHole_carrier_mask_transverse I inj (k w) (v w) (z w) _ (rep w) (val w)
  have test (w : Word) (_ : w.length < s) (r : ℕ) :
      OneHoleIMSPair I C r (v w) (angularTail (k w) (f w) + g w) (loss w) := by
    rw [show angularTail (k w) (f w) + g w = total w by unfold g; abel]
    exact pairs w r
  have reg (w : Word) (hw : w.length < s) :
      OneHoleModeOrder s (g w) (P + (N*X + |Z^2/2| * X)) :=
    oneHole_carrier_regular s (k w) I u K Z t A V d same weak (φ w)
      ((oneHole_word_support χ w).trans inside) ht (high w hw) (rest w hw)
  have paid := oneHole_carrier_ledger s I v z f g loss hC hD G table zero small
    (fun w _ i => oneHole_word_axis χ W i w) src ev test
    (fun w hw => by rw [val w]; exact high w hw) low reg
  intro w hw
  rw [← val w]
  exact (paid w hw).2

end ThermalCrystals.Ground.LiftRegularity
