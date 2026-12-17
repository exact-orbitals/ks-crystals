import ThermalCrystals.Ground.OneHoleJetLiftLocalWord

/-! # A common commutator bound for all polynomial degrees

The degrees n, n−1 and n−2 use respectively s+1, s+1 and s
derivatives of the padded column. Only the middle degree needs the
angular threshold lowered by one. At threshold zero all three
columns are unprojected.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private order_deriv order_sub from ThermalCrystals.Ground.OneHoleJetLiftLocalFiveSource
open private unit_coord from ThermalCrystals.Ground.OneHoleJetLiftLocalFivePole
open private tail_radial_cut from ThermalCrystals.Ground.OneHoleJetLiftLocalTailRadial
open private plateau_error from ThermalCrystals.Ground.OneHoleJetLiftLocalPlateau

def oneHoleWordGradCost (s k : ℕ) (D A Y : ℝ) :=
  2^s * (D * (if k = 0 then Y else oneHoleTailOrderCost s (oneHoleTailCutCost s A Y)))

def oneHoleWordCrossCost (B T : ℝ) : ℕ → ℝ
  | 0 => B
  | n+1 => oneHoleWordCrossCost B T n + T

def oneHoleWordErrorCost (X B T : ℝ) : ℕ → ℝ
  | 0 => X
  | n+1 => oneHoleWordErrorCost X B T n + oneHoleWordCrossCost B T n

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem word_derivative (s k : ℕ) (χ ψ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖) (sym : ∃ p : ℝ → ℝ, ∀ x, ψ x = p ‖x‖)
    (flat : ∀ x ∈ tsupport (⇑χ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (V : Column 3 H) (d : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN V (fun j => d j)) (i : Fin 3)
    {D A Y : ℝ} (cap : OneHoleLocalCap s χ D)
    (axis : OneHoleLocalCap (s+2) (oneHoleCoordCut ψ i) A)
    (top : OneHoleModeOrder (s+1) (angularTail (k-1) V) Y) :
    OneHoleModeOrder s (angularTail k (cutColumn χ (d i))) (oneHoleWordGradCost s k D A Y) := by
  cases k with
  | zero =>
    simp [angularTail] at top ⊢
    exact oneHole_local_order_cut cap (order_deriv top weak i)
  | succ k =>
    rw [← plateau_error i χ ψ flat V d,tail_radial_cut (k+1) χ rad]
    exact oneHole_local_order_cut cap (oneHole_tail_coord_bounds k s i ψ sym V d weak axis top).2

private theorem word_cross_order (s k n : ℕ) (χ τ : Cutoff 3) (U : Column 3 H)
    (g : Fin 3 → Column 3 H) {B T : ℝ}
    (first : ∀ w : List (Fin 3), w.length+1 = n → ∀ i : Fin 3,
      OneHoleModeOrder s (angularTail k (cutColumn χ (oneHoleWordGrad τ U g w i))) B)
    (second : ∀ w : List (Fin 3), w.length+2 = n →
      OneHoleModeOrder s (angularTail k (cutColumn χ (oneHoleWordValue τ U w))) T)
    (a b : List (Fin 3)) (len : a.length + b.length + 1 = n) (j : Fin 3) :
    OneHoleModeOrder s (angularTail k (cutColumn (oneHoleWordCut χ a) (oneHoleWordGrad τ U g b j)))
      (oneHoleWordCrossCost B T a.length) := by
  induction a generalizing b with
  | nil => exact first b (by simpa using len) j
  | cons i a ih =>
    rw [List.length_cons] at len
    have h := ih (i::b) (by rw [List.length_cons]; omega)
    have l := second (a.reverse ++ b) (by rw [List.length_append,List.length_reverse]; omega)
    have hT := (norm_nonneg _).trans (oneHole_order_mass l)
    have less := oneHole_order_mono
      (oneHole_order_scale l ((EuclideanSpace.single j (1:ℝ)) i))
      (mul_le_of_le_one_left hT (unit_coord i j))
    rw [oneHole_word_cross χ τ U g a b i j,oneHole_word_move χ τ U a b,map_sub,
      ContinuousLinearMap.map_smul_of_tower]
    exact order_sub h less

def oneHoleWordCutCost (n s k : ℕ) (D A X Y T : ℝ) :=
  oneHoleWordErrorCost (oneHoleTailCutCost s D X) (oneHoleWordGradCost s k D A Y) (2^s*(D*T)) n

/-- The triangular cost counts the ordered pairs of differentiated
letters even when two or more of the coordinate indices coincide. -/
theorem oneHole_word_error_order (s k n : ℕ) (χ τ ψ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖) (sym : ∃ p : ℝ → ℝ, ∀ x, ψ x = p ‖x‖)
    (flat : ∀ x ∈ tsupport (⇑τ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (inside : tsupport (⇑χ) ⊆ tsupport (⇑τ))
    (U : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN U (fun j => g j))
    {D A X Y T : ℝ} (cap : OneHoleLocalCap (s+2) χ D)
    (axis : ∀ i, OneHoleLocalCap (s+2) (oneHoleCoordCut ψ i) A)
    (top : ∀ w : List (Fin 3), w.length = n →
      OneHoleModeOrder (s+1) (angularTail k (oneHoleWordValue τ U w)) X)
    (first : ∀ w : List (Fin 3), w.length+1 = n →
      OneHoleModeOrder (s+1) (angularTail (k-1) (oneHoleWordValue τ U w)) Y)
    (second : ∀ w : List (Fin 3), w.length+2 = n →
      OneHoleModeOrder s (angularTail k (oneHoleWordValue τ U w)) T)
    (a : List (Fin 3)) (len : a.length = n) :
    OneHoleModeOrder s (angularTail k (oneHoleCutError (oneHoleWordCut χ a)
      (oneHoleWordValue τ U []) (oneHoleWordGrad τ U g []))) (oneHoleWordCutCost n s k D A X Y T) := by
  have der := fun w hw i => word_derivative s k χ ψ rad sym (fun x hx => flat x (inside hx))
    (oneHoleWordValue τ U w) (oneHoleWordGrad τ U g w) (oneHole_word_weak τ U g weak w)
    i (oneHole_cap_down (oneHole_cap_down cap)) (axis i) (first w hw)
  have low (w : List (Fin 3)) (hw : w.length+2 = n) :
      OneHoleModeOrder s (angularTail k (cutColumn χ (oneHoleWordValue τ U w))) (2^s*(D*T)) := by
    rw [tail_radial_cut k χ rad]
    exact oneHole_local_order_cut (oneHole_cap_down (oneHole_cap_down cap)) (second w hw)
  have aux (v b : List (Fin 3)) (hv : v.length + b.length = n) :
      OneHoleModeOrder s (angularTail k (oneHoleCutError (oneHoleWordCut χ v)
        (oneHoleWordValue τ U b) (oneHoleWordGrad τ U g b))) (oneHoleWordCutCost v.length s k D A X Y T) := by
    induction v generalizing b with
    | nil =>
      exact oneHole_tail_commutator_order k s χ rad _ _ (oneHole_word_weak τ U g weak b)
        cap (top b (by simpa using hv))
    | cons i v ih =>
      rw [List.length_cons] at hv
      rw [oneHole_word_split χ τ U g weak ψ flat inside v b i,map_add]
      exact oneHole_order_plus (ih (i::b) (by rw [List.length_cons]; omega))
        (word_cross_order s k n χ τ U g der low v b (by omega) i)
  simpa only [len] using aux a [] (by simp [len])

end ThermalCrystals.Ground.LiftRegularity
