import ThermalCrystals.Ground.OneHoleJetLiftLocalWordRemainder

/-! # Unprojected pole induction along a coordinate product

Start with H¹ of the gradient on the original pad. Each coordinate
raises the number of paid poles by one. Only the top derivative of
the enlarged product needs a separate Sobolev bound. The direction
is multiplied after all coordinates and extends across zero.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private splits splits_length term mul_memLp from ThermalCrystals.Ground.HilbertSobolevCutoff
open private jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private pole_coord pole_cut axis_read from ThermalCrystals.Ground.OneHoleJetLiftLocalFivePole
open private pole_sum coordCoefficient derivativeCut from
  ThermalCrystals.Ground.OneHoleJetLiftLocalTailCoordPoles
open private direction_of_poles direction_constants from
  ThermalCrystals.Ground.OneHoleJetLiftLocalHighDirection

private theorem word_sum_bound (s : ℕ) (χ : Cutoff 3) (i : Fin 3) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ w : List (Fin 3), w.length ≤ s →
      ((splits w).map fun t => coordCoefficient χ i t.1).sum ≤ P := by
  let f := fun w : List (Fin 3) => ((splits w).map fun t => coordCoefficient χ i t.1).sum
  have fin : {w : List (Fin 3) | w.length ≤ s}.Finite := List.finite_length_le _ _
  obtain ⟨P,h⟩ := (fin.image f).bddAbove
  exact ⟨max 0 P,le_max_left _ _,fun w le => (h ⟨w,le,rfl⟩).trans (le_max_right _ _)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem word_pole_term (χ : Cutoff 3) (i : Fin 3)
    {n : ℕ} {V : List (Fin 3) → Phys → H} (jet : IsHilbertSobolevJet n V)
    {B : ℝ} (bd : ∀ w : List (Fin 3), w.length ≤ n → ‖jetColumn (V w)‖ ≤ B)
    (tab : ∀ k (w : List (Fin 3)), k+w.length ≤ n → OneHoleLocalPole k (jetColumn (V w)) B)
    (k : ℕ) (a b : List (Fin 3)) (len : k+(a.length+b.length) ≤ n+1) (hb : b.length ≤ n) :
    let f := term (⇑(oneHoleCoordCut χ i)) V (a,b)
    MemLp f 2 volume ∧ OneHoleLocalPole k (jetColumn f) (coordCoefficient χ i a * B) := by
  intro f
  let φ := oneHoleCoordCut χ i
  let ψ := derivativeCut φ a
  let D := coordCoefficient χ i a
  have hψ : ∀ x, |ψ x| ≤ (oneHole_local_cap 0 ψ).choose := (oneHole_local_cap 0 ψ).choose_spec.2
  have cap (x : Phys) : |ψ x| ≤ D := (hψ x).trans (le_max_right _ _)
  have mb := jet.memLp b hb
  have mf : MemLp f 2 volume := mul_memLp ψ.contDiff.continuous ψ.hasCompactSupport mb
  have eq : jetColumn f = cutColumn ψ (jetColumn (V b)) := by
    apply Lp.ext
    filter_upwards [jetColumn_ae mf,jetColumn_ae mb,cutColumn_ae ψ (jetColumn (V b))] with x h e r
    rw [h,r,e] <;> rfl
  refine ⟨mf,?_⟩
  rw [eq]
  cases k with
  | zero => exact pole_cut ψ cap ⟨_,bd b hb,by simp⟩
  | succ k =>
    cases a with
    | nil =>
      have hχ : ∀ x, |χ x| ≤ (oneHole_local_cap 0 χ).choose :=
        (oneHole_local_cap 0 χ).choose_spec.2
      exact pole_coord i (pole_cut χ (D := coordCoefficient χ i [])
        (fun x => (hχ x).trans (le_max_left _ _)) (tab k b (by simp only [List.length_nil] at len; omega)))
        (axis_read χ i (jetColumn (V b)))
    | cons j t =>
      exact pole_cut ψ cap (tab _ b (by simp only [List.length_cons] at len; omega))

private theorem word_jet_eq {s : ℕ} {J V : List (Fin 3) → Phys → H}
    (jet : IsHilbertSobolevJet (s+1) J) (sub : IsHilbertSobolevJet s V)
    (base : jetColumn (J []) = jetColumn (V [])) (w : List (Fin 3)) (len : w.length ≤ s) :
    jetColumn (J w) = jetColumn (V w) := by
  induction w with
  | nil => exact base
  | cons j w ih =>
    rw [List.length_cons] at len
    have weak := jetColumn_gradient jet w (by omega)
    rw [ih (by omega)] at weak
    exact tendsto_nhds_unique (difference_tendsto _ _ weak j)
      (difference_tendsto _ _ (jetColumn_gradient sub w (by omega)) j)

def oneHoleWordPoleCost (ψ : Cutoff 3) (X : ℕ → ℝ) : List (Fin 3) → ℝ
  | [] => oneHoleHighPoleCost (X 0) 1
  | i::w => max (X (w.length+1)) ((word_sum_bound (w.length+2) ψ i).choose *
      oneHoleWordPoleCost ψ X w)

/-- The induction peels one coordinate only from the lower part of
the jet, preserving the exact physical top derivative. -/
theorem oneHole_word_poles (χ ψ : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ), ψ x = 1) (u : Column 3 H) (X : ℕ → ℝ)
    (w : List (Fin 3))
    (top : ∀ v : List (Fin 3), v.length ≤ w.length →
      OneHoleModeOrder (v.length+1) (cutColumn (oneHoleWordCut χ v) u) (X v.length))
    {J : List (Fin 3) → Phys → H} (jet : IsHilbertSobolevJet (w.length+1) J)
    (root : J [] = ⇑(cutColumn (oneHoleWordCut χ w) u))
    (bd : ∀ a : List (Fin 3), a.length ≤ w.length+1 → ‖jetColumn (J a)‖ ≤ X w.length)
    (p : ℕ) (a : List (Fin 3)) (len : p+a.length ≤ w.length+1) :
    OneHoleLocalPole p (jetColumn (J a)) (oneHoleWordPoleCost ψ X w) := by
  induction w generalizing J p a with
  | nil =>
    refine oneHole_tail_pole_table (k := 0) (s := 1) (by decide) jet ?_ bd p a len
    simp [angularTail]
  | cons i w ih =>
    let θ := oneHoleWordCut χ w
    let ρ := oneHoleCoordCut ψ i
    obtain ⟨V,sub,rep,cost⟩ := oneHole_mode_order_jet (w.length+1) (cutColumn θ u)
      (top w (by simp))
    let W := chartCutoffJet (⇑ρ) V
    have cut : IsHilbertSobolevJet (w.length+1) W :=
      sub.chartCutoff ρ.contDiff ρ.hasCompactSupport
    have agree : jetColumn (J []) = jetColumn (W []) := by
      rw [root]
      have base : jetColumn (⇑(cutColumn (oneHoleWordCut χ (i::w)) u)) =
          cutColumn (oneHoleCoordCut θ i) u := by simp [jetColumn,Lp.memLp,θ,oneHoleWordCut]
      rw [base]
      apply Lp.ext
      filter_upwards [axis_read θ i u,jetColumn_ae (cut.memLp [] (by simp)),
        cutColumn_ae θ u] with x e r h
      rw [e,r]
      simp only [W,chartCutoffJet_nil,rep]
      change x i • cutColumn θ u x = (ψ x * x i) • cutColumn θ u x
      by_cases hx : x ∈ tsupport (⇑θ)
      · rw [flat x (oneHole_word_support χ w hx),one_mul]
      · rw [h,image_eq_zero_of_notMem_tsupport hx,zero_smul,smul_zero,smul_zero]
    let M := oneHoleWordPoleCost ψ X w
    have tab (k : ℕ) (b : List (Fin 3)) (l : k+b.length ≤ w.length+1) :
        OneHoleLocalPole k (jetColumn (V b)) M :=
      ih (fun v hv => top v (by rw [List.length_cons]; omega)) sub rep cost k b l
    have small (b : List (Fin 3)) (l : b.length ≤ w.length+1) : ‖jetColumn (V b)‖ ≤ M := by
      obtain ⟨v,h,e⟩ := tab 0 b (by simpa using l)
      have eq : v = jetColumn (V b) := Lp.ext (by simp at e; exact e)
      exact eq ▸ h
    have pos := (norm_nonneg _).trans (small [] (by simp))
    rw [List.length_cons] at len
    rw [oneHoleWordPoleCost]
    cases p with
    | zero => exact ⟨_,(bd a (by simp only [List.length_cons]; omega)).trans (le_max_left _ _),by simp⟩
    | succ k =>
      have short : a.length ≤ w.length+1 := by omega
      rw [word_jet_eq (s := w.length+1) jet cut agree a short]
      obtain ⟨_,y,normy,read⟩ := pole_sum (splits a) (term (⇑ρ) V)
        (fun t => coordCoefficient ψ i t.1) (k+1) M (fun t ht =>
          word_pole_term ψ i sub small tab (k+1) t.1 t.2
            (by rw [splits_length ht]; exact len) (by have := splits_length ht; omega))
      exact ⟨y,normy.trans ((mul_le_mul_of_nonneg_right
        ((word_sum_bound (w.length+2) ψ i).choose_spec.2 a (by omega)) pos).trans
          (le_max_right _ _)),read⟩

def oneHoleWordDirectionCost (Z : ℝ) (ψ : Cutoff 3) (X : ℕ → ℝ) (w : List (Fin 3)) :=
  (direction_constants (w.length+1) Z).choose * oneHoleWordPoleCost ψ X w

theorem oneHole_word_direction (χ ψ : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ), ψ x = 1) (u : Column 3 H) (X : ℕ → ℝ)
    (w : List (Fin 3))
    (top : ∀ v : List (Fin 3), v.length ≤ w.length →
      OneHoleModeOrder (v.length+1) (cutColumn (oneHoleWordCut χ v) u) (X v.length))
    (Z : ℝ) (j : Fin 3) :
    OneHoleModeOrder (w.length+1) (oneHoleAxisDir Z j (cutColumn (oneHoleWordCut χ w) u))
      (oneHoleWordDirectionCost Z ψ X w) := by
  obtain ⟨J,jet,root,bd⟩ := oneHole_mode_order_jet _ _ (top w le_rfl)
  have paid := direction_of_poles (w.length+1) Z j jet (oneHole_word_poles χ ψ flat u X w top jet root bd)
  have eq : jetColumn (J []) = cutColumn (oneHoleWordCut χ w) u := by
    rw [root]
    simp [jetColumn,Lp.memLp]
  rw [eq] at paid
  exact paid

end ThermalCrystals.Ground.LiftRegularity
