import ThermalCrystals.Ground.OneHoleJetLiftLocalWordFullInputs
import ThermalCrystals.Ground.OneHoleJetLiftLocalPolyGraph

/-! # Assemble coordinate words on a common pad

The first j levels are projected. The last product is the one
on which the variable Taylor remainder acts. The column of length
zero needs only a representative on the given pad.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

def OneHoleWordTable {Λ : Lattice} {M : NeutralMotif Λ} (f : OneHoleChartFamily M)
    (τ : Cutoff 3) (d s j : ℕ) : Prop :=
  OneHoleChartOrder f 3 τ ∧
  ∀ w : List (Fin 3), 1 ≤ w.length → w.length ≤ j+1 →
    OneHoleWordAt f (if w.length = j+1 then 0 else d) s (oneHoleWordCut τ w)

private theorem word_children {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : Phys → H) (τ : Cutoff 3) (d s j : ℕ) (B : ℝ)
    (row : ∀ w : List (Fin 3), 1 ≤ w.length → w.length ≤ j+1 →
      ∃ X : Column 3 H, (∀ᵐ x ∂volume, X x = oneHoleWordCut τ w x • f x) ∧
        OneHoleModeOrder s (angularTail (if w.length = j+1 then 0 else d) X) B)
    (v : List (Fin 3)) (Y : Column 3 H)
    (rep : ∀ᵐ x ∂volume, Y x = oneHoleWordCut τ v x • f x)
    (a : ℕ) (len : v.length + a = j) (i : Fin 3) :
    ∃ X : Column 3 H, (∀ᵐ x ∂volume, X x = x i • Y x) ∧ OneHolePolyRows d s B a X := by
  induction a generalizing v Y i with
  | zero =>
    obtain ⟨X,e,h⟩ := row (i::v) (by simp) (by rw [List.length_cons]; omega)
    refine ⟨X,?_,?_⟩
    · filter_upwards [e,rep] with x u r
      rw [u,r]
      change (oneHoleWordCut τ v x * x i) • f x = _
      rw [mul_comm,mul_smul]
    · rw [if_pos (show (i::v).length = j+1 by rw [List.length_cons]; omega)] at h
      simpa [OneHolePolyRows,angularTail] using h
  | succ a ih =>
    obtain ⟨X,e,h⟩ := row (i::v) (by simp) (by rw [List.length_cons]; omega)
    rw [if_neg (show (i::v).length ≠ j+1 by rw [List.length_cons]; omega)] at h
    refine ⟨X,?_,h,fun k => ih (i::v) X e (by rw [List.length_cons]; omega) k⟩
    filter_upwards [e,rep] with x u r
    rw [u,r]
    change (oneHoleWordCut τ v x * x i) • f x = _
    rw [mul_comm,mul_smul]

theorem oneHole_word_poly_at {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (δ Z R r_obs : ℝ) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (d s j p q m : ℕ) (τ : Cutoff 3)
    (supp : tsupport (⇑τ) ⊆ ball 0 (r_obs/4)) (flat : ∀ x ∈ ball (0 : Phys) R, τ x = 1)
    (table : OneHoleWordTable (oneHoleCubicFamily M c δ Z η hη r_obs (p+1) q m (some 0)) τ d s j) :
    OneHolePolyAt M c δ Z R r_obs η hη d s j p q (m+3) := by
  let W := {w : List (Fin 3) | 1 ≤ w.length ∧ w.length ≤ j+1}
  have fin : W.Finite := (List.finite_length_le (Fin 3) (j+1)).subset (fun _ h => h.2)
  letI : Finite W := fin.to_subtype
  obtain ⟨⟨_,L₀,_,base⟩,levels⟩ := table
  choose b t hb rows using fun w : W => levels w.val w.property.1 w.property.2
  obtain ⟨T,bd⟩ := (Set.finite_range b).bddAbove
  obtain ⟨L,lim⟩ := (Set.finite_range t).bddAbove
  refine ⟨τ,supp,flat,max 0 T,max L₀ L,le_max_left _ _,?_⟩
  intro l hl hL E S n z V Y U
  obtain ⟨l₀,h⟩ := max_le_iff.mp hL
  obtain ⟨u,_,rep⟩ := base l hl l₀ E
  refine ⟨u,rep,word_children (fun x => U (V x)) τ d s j (max 0 T) ?_ [] u rep j (by simp)⟩
  intro w lo hi
  let a : W := ⟨w,lo,hi⟩
  obtain ⟨X,r,c⟩ := rows a l hl ((lim ⟨a,rfl⟩).trans h) E
  exact ⟨X,r,oneHole_order_mono c ((bd ⟨a,rfl⟩).trans (le_max_right _ _))⟩

end ThermalCrystals.Ground
