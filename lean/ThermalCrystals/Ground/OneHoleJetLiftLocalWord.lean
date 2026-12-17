import ThermalCrystals.Ground.OneHoleJetLiftLocalSignedRemainder
import ThermalCrystals.Ground.OneHoleJetLiftLocalCoordinateRadial
import ThermalCrystals.Ground.OneHoleJetLiftLocalQuadCollar

/-! # Products of tag coordinates on a common pad

Prepending a letter places one coordinate on the cutoff. Moving
that letter to the column leaves a single first derivative in the
commutator. Moving it past an existing derivative leaves a scalar
multiple of the column with both letters deleted.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private ThermalCrystals.Ground.axis_support from ThermalCrystals.Ground.OneHoleJetLiftLocalQuadCollar
open private axis_read from ThermalCrystals.Ground.OneHoleJetLiftLocalFivePole
open private plateau_deriv from ThermalCrystals.Ground.OneHoleJetLiftLocalPlateau

def oneHoleWordCut (χ : Cutoff 3) : List (Fin 3) → Cutoff 3
  | [] => χ
  | i::w => oneHoleCoordCut (oneHoleWordCut χ w) i

theorem oneHole_word_support (χ : Cutoff 3) (w : List (Fin 3)) :
    tsupport (⇑(oneHoleWordCut χ w)) ⊆ tsupport (⇑χ) := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih => exact (ThermalCrystals.Ground.axis_support _ i).trans ih

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

def oneHoleWordValue (τ : Cutoff 3) (U : Column 3 H) (w : List (Fin 3)) :=
  cutColumn (oneHoleWordCut τ w) U

def oneHoleWordGrad (τ : Cutoff 3) (U : Column 3 H) (g : Fin 3 → Column 3 H)
    (w : List (Fin 3)) (j : Fin 3) :=
  cutColumn (cutDeriv j (oneHoleWordCut τ w)) U + cutColumn (oneHoleWordCut τ w) (g j)

variable (χ τ : Cutoff 3) (U : Column 3 H) (g : Fin 3 → Column 3 H)

theorem oneHole_word_weak (weak : HasHilbertWeakGradientN U (fun j => g j))
    (w : List (Fin 3)) : HasHilbertWeakGradientN (oneHoleWordValue τ U w)
      (fun j => oneHoleWordGrad τ U g w j) :=
  cutColumn_gradient (oneHoleWordCut τ w) U g weak

theorem oneHole_word_axis (i : Fin 3) (w : List (Fin 3)) :
    ∀ᵐ x ∂volume, oneHoleWordValue τ U (i::w) x = x i • oneHoleWordValue τ U w x :=
  axis_read (oneHoleWordCut τ w) i U

theorem oneHole_word_product (i j : Fin 3) (w : List (Fin 3)) :
    ∀ᵐ x ∂volume, oneHoleWordGrad τ U g (i::w) j x =
      x i • oneHoleWordGrad τ U g w j x +
        (EuclideanSpace.single j (1:ℝ)) i • oneHoleWordValue τ U w x := by
  let θ := oneHoleWordCut τ w
  let φ := oneHoleCoordCut θ i
  filter_upwards [Lp.coeFn_add (cutColumn (cutDeriv j φ) U) (cutColumn φ (g j)),
    Lp.coeFn_add (cutColumn (cutDeriv j θ) U) (cutColumn θ (g j)),
    cutColumn_ae (cutDeriv j φ) U,cutColumn_ae (cutDeriv j θ) U,cutColumn_ae θ U,
    axis_read θ i (g j)] with x a b c d e f
  change (cutColumn (cutDeriv j φ) U + cutColumn φ (g j)) x = x i •
    (cutColumn (cutDeriv j θ) U + cutColumn θ (g j)) x +
      (EuclideanSpace.single j (1:ℝ)) i • cutColumn θ U x
  rw [a,b,Pi.add_apply,Pi.add_apply,c,d,e]
  unfold φ
  rw [f,oneHole_local_coord_deriv]
  module

/-- The coordinates moved to the column appear in reverse order.
Only the length matters in the estimates. -/
theorem oneHole_word_move (a b : List (Fin 3)) :
    cutColumn (oneHoleWordCut χ a) (oneHoleWordValue τ U b) =
      cutColumn χ (oneHoleWordValue τ U (a.reverse ++ b)) := by
  induction a generalizing b with
  | nil => rfl
  | cons i a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,← ih]
    apply Lp.ext
    filter_upwards [axis_read (oneHoleWordCut χ a) i (oneHoleWordValue τ U b),
      cutColumn_ae (oneHoleWordCut χ a) (oneHoleWordValue τ U (i::b)),
      cutColumn_ae (oneHoleWordCut χ a) (oneHoleWordValue τ U b),oneHole_word_axis τ U i b]
      with x p q h e
    rw [oneHoleWordCut,p,q,h,e,smul_comm]

theorem oneHole_word_cross (a b : List (Fin 3)) (i j : Fin 3) :
    let ψ := oneHoleWordCut χ a
    let c := (EuclideanSpace.single j (1:ℝ)) i
    cutColumn (oneHoleWordCut χ (i::a)) (oneHoleWordGrad τ U g b j) =
      cutColumn ψ (oneHoleWordGrad τ U g (i::b) j) - c • cutColumn ψ (oneHoleWordValue τ U b) := by
  intro ψ c
  let v := cutColumn ψ (oneHoleWordValue τ U b)
  let z := cutColumn ψ (oneHoleWordGrad τ U g (i::b) j)
  apply Lp.ext
  filter_upwards [axis_read ψ i (oneHoleWordGrad τ U g b j),
    cutColumn_ae ψ (oneHoleWordGrad τ U g b j),cutColumn_ae ψ (oneHoleWordGrad τ U g (i::b) j),
    oneHole_word_product τ U g i j b,Lp.coeFn_sub z (c • v),Lp.coeFn_smul c v,
    cutColumn_ae ψ (oneHoleWordValue τ U b)] with x a₀ h₁ h₂ r f e h
  change cutColumn (oneHoleCoordCut ψ i) (oneHoleWordGrad τ U g b j) x = (z - c • v) x
  rw [a₀,h₁,f,Pi.sub_apply,e,Pi.smul_apply]
  unfold z v c
  rw [h₂,r,h]
  module

private theorem word_pad (ψ : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑τ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (i : Fin 3) (w : List (Fin 3)) :
    cutColumn (oneHoleCoordCut ψ i) (oneHoleWordValue τ U w) = oneHoleWordValue τ U (i::w) := by
  apply Lp.ext
  filter_upwards [cutColumn_ae (oneHoleCoordCut ψ i) (oneHoleWordValue τ U w),
    oneHole_word_axis τ U i w,cutColumn_ae (oneHoleWordCut τ w) U] with x a b e
  rw [a,b,show oneHoleCoordCut ψ i x = ψ x * x i from rfl]
  by_cases hx : x ∈ tsupport (⇑τ)
  · rw [(flat x hx).eq_of_nhds,one_mul]
  · unfold oneHoleWordValue
    rw [e,image_eq_zero_of_notMem_tsupport (fun h => hx (oneHole_word_support τ w h)),
      zero_smul,smul_zero,smul_zero]

theorem oneHole_word_split (weak : HasHilbertWeakGradientN U (fun j => g j))
    (ψ : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑τ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (inside : tsupport (⇑χ) ⊆ tsupport (⇑τ)) (a b : List (Fin 3)) (i : Fin 3) :
    oneHoleCutError (oneHoleWordCut χ (i::a)) (oneHoleWordValue τ U b) (oneHoleWordGrad τ U g b) =
      oneHoleCutError (oneHoleWordCut χ a) (oneHoleWordValue τ U (i::b))
        (oneHoleWordGrad τ U g (i::b)) +
      cutColumn (oneHoleWordCut χ a) (oneHoleWordGrad τ U g b i) := by
  let θ := oneHoleCoordCut ψ i
  let V := oneHoleWordValue τ U b
  let d := oneHoleWordGrad τ U g b
  have w := oneHole_word_weak τ U g weak b
  have e := word_pad τ U ψ flat i b
  have p := cutColumn_gradient θ V d w
  change cutColumn θ V = _ at e
  rw [e] at p
  have eq (j : Fin 3) : cutColumn (cutDeriv j θ) V + cutColumn θ (d j) =
      oneHoleWordGrad τ U g (i::b) j :=
    tendsto_nhds_unique (difference_tendsto _ _ p j)
      (difference_tendsto _ _ (oneHole_word_weak τ U g weak (i::b)) j)
  have step := oneHole_plateau_split i (oneHoleWordCut χ a) ψ
    (fun x hx => flat x (inside (oneHole_word_support χ a hx))) V d w
  change oneHoleCutError _ V d = oneHoleCutError _ (cutColumn θ V)
    (fun j => cutColumn (cutDeriv j θ) V + cutColumn θ (d j)) + _ at step
  rw [e,funext eq] at step
  exact step

end ThermalCrystals.Ground.LiftRegularity
