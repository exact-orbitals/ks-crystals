import ThermalCrystals.Ground.OneHoleJetLiftModeOrderOps
import ThermalCrystals.Ground.OneHoleJetLiftProduct

/-! # Ordered product estimate for the varying Taylor remainder

The multiplying operators need only their ambient symmetric action.
No action on the form domain is involved.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private matrix_weak_global from ThermalCrystals.Ground.OneHoleJetLiftProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A finite list of ordered tag derivatives, with a single uniform bound. -/
def OneHoleMatrixRows (s : ℕ) (D : ℝ)
    (M : List (Fin 3) → Phys → H →L[ℝ] H) : Prop :=
  ∀ w : List (Fin 3), w.length ≤ s →
    Continuous (M w) ∧ (∀ x, (M w x).toLinearMap.IsSymmetric) ∧
    (∀ x y, ‖M w x y‖ ≤ D*‖y‖) ∧
    (w.length < s → ∀ i x, HasLineDerivAt ℝ (M w) (M (i::w) x) x
      (EuclideanSpace.single i (1:ℝ)))

def oneHoleMatrixColumn (M : Phys → H →L[ℝ] H) (u : Column 3 H) : Column 3 H :=
  jetColumn (fun x => M x (u x))

variable {s : ℕ} {D : ℝ} {M : List (Fin 3) → Phys → H →L[ℝ] H}

private theorem matrix_mem (h : OneHoleMatrixRows s D M) {w : List (Fin 3)}
    (le : w.length ≤ s) (u : Column 3 H) : MemLp (fun x => M w x (u x)) 2 volume := by
  apply ((Lp.memLp u).norm.const_mul D).mono'
  · have app : Continuous (fun p : (H →L[ℝ] H) × H => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact app.comp_aestronglyMeasurable
      ((h w le).1.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))
  · exact ae_of_all _ fun x => (h w le).2.2.1 x (u x)

theorem oneHole_matrix_column_read (h : OneHoleMatrixRows s D M) (u : Column 3 H) :
    ⇑(oneHoleMatrixColumn (M []) u) =ᵐ[volume] fun x => M [] x (u x) :=
  jetColumn_ae (matrix_mem h (w := []) (by simp) u)

private theorem matrix_rows_gradient (h : OneHoleMatrixRows s D M)
    {w : List (Fin 3)} (lt : w.length < s) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => g i)) :
    HasHilbertWeakGradientN (oneHoleMatrixColumn (M w) u)
      (fun i => (oneHoleMatrixColumn (M (i::w)) u + oneHoleMatrixColumn (M w) (g i) :
        Column 3 H)) := by
  have next (i : Fin 3) : (i::w).length ≤ s := by simpa using lt
  have law := matrix_weak_global (M w) (fun i => M (i::w)) (h w lt.le).1
    (fun i => (h _ (next i)).1) (h w lt.le).2.1 (fun i => (h _ (next i)).2.1)
    ((h w lt.le).2.2.2 lt) u g weak (matrix_mem h lt.le u)
    (fun i => matrix_mem h (next i) u) (fun i => matrix_mem h lt.le (g i))
  refine weakGradient_congr_ae law (jetColumn_ae (matrix_mem h lt.le u)).symm ?_
  intro i
  symm
  refine (Lp.coeFn_add (oneHoleMatrixColumn (M (i::w)) u)
    (oneHoleMatrixColumn (M w) (g i))).trans ?_
  filter_upwards [jetColumn_ae (matrix_mem h (next i) u),jetColumn_ae (matrix_mem h lt.le (g i))]
    with x e f
  exact congrArg₂ (· + ·) e f

theorem oneHole_order_matrix (h : OneHoleMatrixRows s D M) (hD : 0 ≤ D)
    {T : ℝ} (hT : 0 ≤ T) (u : Column 3 H) (paid : OneHoleModeOrder s u T) :
    OneHoleModeOrder s (oneHoleMatrixColumn (M []) u) (2^s * (D*T)) := by
  have bound (w : List (Fin 3)) (le : w.length ≤ s) (v : Column 3 H) (hv : ‖v‖ ≤ T) :
      ‖oneHoleMatrixColumn (M w) v‖ ≤ D*T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hD)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [jetColumn_ae (matrix_mem h le v)] with x e
    unfold oneHoleMatrixColumn
    rw [e]
    exact (h w le).2.2.1 _ _
  suffices step : ∀ k : ℕ, ∀ (w : List (Fin 3)) (v : Column 3 H), k+w.length ≤ s →
      OneHoleModeOrder k v T → OneHoleModeOrder k (oneHoleMatrixColumn (M w) v)
        (2^k * (D*T)) from step s [] u (by simp) paid
  intro k
  induction k with
  | zero =>
    intro w v le hv
    rw [pow_zero,one_mul]
    exact bound w (by omega) v hv
  | succ k ih =>
    intro w v le hv
    have base := oneHole_order_down hv
    rw [OneHoleModeOrder] at hv ⊢
    obtain ⟨mass,g,weak,rows⟩ := hv
    refine ⟨(bound w (by omega) v mass).trans (le_mul_of_one_le_left
      (mul_nonneg hD hT) (one_le_pow₀ (by norm_num))),
      fun i => oneHoleMatrixColumn (M (i::w)) v + oneHoleMatrixColumn (M w) (g i),
      matrix_rows_gradient h (by omega : w.length < s) v g weak,?_⟩
    intro i
    have a := ih (i::w) v (by rw [List.length_cons]; omega) base
    have b := ih w (g i) (by omega) (rows i)
    rw [show (2:ℝ)^(k+1) * (D*T) = 2^k*(D*T) + 2^k*(D*T) by ring]
    exact oneHole_order_plus a b

end ThermalCrystals.Ground.LiftRegularity
