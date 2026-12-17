import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierMask
import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierPad

/-! # A single physical graph for all tested orders

The low IMS column is evaluated on the original unmasked graph under J.
The tested graph uses K. The equality from the localized squared-mask
law is retained for every difference order of that same graph.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
local notation "Word" => List (Fin 3)
open private tail_over_map from ThermalCrystals.Ground.OneHoleJetLiftLocalTailLaw

theorem oneHole_carrier_all_pairs {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (k : ℕ) (E : F →L[ℂ] H) (K₀ J₀ : H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C) :
    let I := E.restrictScalars ℝ
    let K := K₀.restrictScalars ℝ
    let J := J₀.restrictScalars ℝ
    ∀ (inj : Function.Injective I) (A : F →L[ℝ] F) (compat : I.comp A = K.comp I),
      K.toLinearMap.IsSymmetric →
      (∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2) →
    ∀ D : F → Prop, (∀ f, D (A (A f))) →
    ∀ (w : energyGraph 3 I) (G : Column 3 H) (U : Set Phys),
      (∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
        (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0) →
    ∀ φ : Cutoff 3, tsupport (⇑φ) ⊆ U →
      let V := angularTail k (tagMaskedColumn φ K (energyValue I w))
      let W := angularTail k (tagMaskedColumn φ J (energyValue I w))
      let S := angularTail k (K.compLpL 2 volume (cutColumn φ G - chartError I φ w))
      ∃ v : energyGraph 3 I, energyValue I v = V ∧ ∀ s, OneHoleIMSPair I C s v S W := by
  intro I K J inj A compat sym ims D range w G U base φ inside V W S
  obtain ⟨u,eq,law⟩ := oneHole_tail_squared_law k E K₀ inj A compat D range w G U base φ inside
  let v := transverseMask I A K compat u
  have val (L : H →L[ℂ] H) :
      (L.restrictScalars ℝ).compLpL 2 volume (energyValue I u) =
        angularTail k (tagMaskedColumn φ (L.restrictScalars ℝ) (energyValue I w)) := by
    rw [eq,← tail_over_map,cutColumn_compLp] <;> rfl
  have ev : energyValue I v = V := by
    unfold v
    rw [transverseMask_value]
    exact val K₀
  refine ⟨v,ev,?_⟩
  intro s
  unfold W S
  rw [← val J₀,tail_over_map k K₀]
  exact oneHole_ims_pair_of_law I A K J compat hC sym ims s u _ law

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- The source left after removing the actual signed product costs
only Hˢ. Both scalar shifts are charged on the old value row. -/
theorem oneHole_carrier_regular (s k : ℕ) (I : F →L[ℝ] H) (w : energyGraph 3 I)
    (K : H →L[ℝ] H) (Z t : ℝ) (A V : Column 3 H) (g : Fin 3 → Column 3 H)
    {U : Set Phys} (same : ∀ᵐ x ∂volume, x ∈ U → V x = K (energyValue I w x))
    (weak : HasHilbertWeakGradientN V (fun j => g j)) (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ U)
    {R N X : ℝ} (ht : |t| ≤ N)
    (val : OneHoleModeOrder (s+1) (angularTail k (tagMaskedColumn φ K (energyValue I w))) X)
    (rest : OneHoleModeOrder s (angularTail k (oneHoleDriftCut Z φ V g)) R) :
    OneHoleModeOrder s
      (angularTail k (K.compLpL 2 volume
        (cutColumn φ (originalDriftForcing I Z (⇑A) w) - chartError I φ w)) -
       angularTail k (tagMaskedColumn φ K (A - t • energyValue I w)))
      (R + (N*X + |Z^2/2| * X)) := by
  have lower := oneHole_order_down val
  rw [oneHole_coord_match K _ V same φ inside] at lower
  have shift := oneHole_order_mono (oneHole_order_scale lower t)
    (mul_le_mul_of_nonneg_right ht ((norm_nonneg _).trans (oneHole_order_mass lower)))
  let P := tagMaskedColumn φ K (A - t • energyValue I w)
  let W := cutColumn φ V
  have eq : K.compLpL 2 volume (cutColumn φ (originalDriftForcing I Z (⇑A) w) -
      chartError I φ w) - P = oneHoleDriftCut Z φ V g + (t • W + (Z^2/2) • W) := by
    rw [oneHole_axis_source_split I w K Z t A V g same weak φ inside,neg_one_smul]
    unfold oneHoleDriftCut P W
    abel
  rw [← map_sub,eq]
  simp only [map_add (angularTail (H := H) k),
    ContinuousLinearMap.map_smul_of_tower (R := ℝ) (angularTail (H := H) k)]
  exact oneHole_order_plus rest (oneHole_order_plus shift (oneHole_order_scale lower (Z^2/2)))

variable [TopologicalSpace.SeparableSpace F]

/-- The coordinate identity uses only the same masked graph. All
angular projections are taken after multiplication by the word. -/
theorem oneHole_carrier_cut_value (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (v : energyGraph 3 I) (χ : Cutoff 3) (w : Word) :
    I.compLpL 2 volume (oneHoleWordValue χ (energyTransverse I (transverseMask I A K compat v)) w) =
      tagMaskedColumn (oneHoleWordCut χ w) K (energyValue I v) := by
  unfold oneHoleWordValue
  rw [cutColumn_compLp]
  exact congrArg (cutColumn (oneHoleWordCut χ w)) (transverseMask_value I A K compat v)

end ThermalCrystals.Ground.LiftRegularity
