import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierGain

/-! # The order and coordinate ledger for the one-hole forcing

At source order s ≥ 1 the gate has field p+1, count q and m+s+3
additional half masks. The IMS loss has count q+1 and one less mask.
At a fixed s all words use one realization and one radial cutoff.
Length s-1 is unprojected. Descend through s-2,...,0 at angular floor s.
This module takes the squared laws and the regular Hˢ bounds as inputs.
The signed product is charged only through the carrier symbol and the
coordinate relations. The conclusion retains the empty word for the next s.

For the next order the old value is used at m+1 and the old IMS input
at q+1. In oneHole_word_error_order the first and second deletions need
respectively Hˢ⁺¹ at floor s-1 and Hˢ at floor s. Both come from preceding
orders. The unprojected terminal case uses the preceding full words.
The projected drift uses oneHole_word_radial_order exactly at equality.
For s=6 this gives the schedule 5 full, then 4,3,2,1,0 at floor 6 with
gate m+9 and loss m+8. No ambient H⁶ estimate of the multiplier is used.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

local notation "Word" => List (Fin 3)

def oneHoleLedgerFloor (s : ℕ) (w : Word) := if w.length+1 = s then 0 else s

def oneHoleRowCost (s : ℕ) (C N X Y T : ℝ) (J : ℕ → ℝ → ℝ) : ℝ :=
  let B := oneHoleCarrierLadderCost C N X Y T J
  max 0 (max (B (s+1)) (oneHoleSignedTopCost C (J s (B s) + 4*N^2) X Y))

def oneHoleLedgerCost (s : ℕ) (C N X Y D : ℝ) : ℕ → ℝ
  | 0 => oneHoleRowCost s C N X Y 0 (fun r B => (oneHoleTerminalCost D B (r+1))^2)
  | a+1 =>
    let B := oneHoleLedgerCost s C N X Y D a
    let T := (3*oneHoleCarrierCost (s+1) D B a)^2
    max B (oneHoleRowCost s C N X Y T (fun _ _ => T))

private theorem ledger_nonneg (s : ℕ) (C N X Y D : ℝ) (a : ℕ) :
    0 ≤ oneHoleLedgerCost s C N X Y D a := by
  cases a with
  | zero => exact le_max_left _ _
  | succ a => exact (le_max_left _ _).trans (le_max_right _ _)

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace H]

private theorem longer_words (s a : ℕ) (B : ℝ) (z : Word → Column 3 F)
    (coord : ∀ w : Word, w.length+1 < s → ∀ i : Fin 3, ∀ᵐ x ∂volume, z (i::w) x = x i • z w x)
    (old : ∀ w : Word, w.length < s → s ≤ w.length+a+1 →
      OneHoleModeOrder (s+1) (angularTail (oneHoleLedgerFloor s w) (z w)) B)
    (j : ℕ) (le : j ≤ a) (w : Word) (len : w.length+j+2 = s) (i : Fin 3) :
    ∃ u : Column 3 F, (∀ᵐ x ∂volume, u x = x i • z w x) ∧ OneHolePolyRows s (s+1) B j u := by
  induction j generalizing w i with
  | zero =>
    have eq : (i::w).length+1 = s := by rw [List.length_cons]; omega
    have h := old (i::w) (by omega) (by omega)
    rw [oneHoleLedgerFloor,if_pos eq] at h
    exact ⟨z (i::w),coord w (by omega) i,by simpa [OneHolePolyRows,angularTail] using h⟩
  | succ j ih =>
    have lt : (i::w).length+1 < s := by rw [List.length_cons]; omega
    have h := old (i::w) (by omega) (by rw [List.length_cons]; omega)
    rw [oneHoleLedgerFloor,if_neg lt.ne] at h
    exact ⟨z (i::w),coord w (by omega) i,h,fun b =>
      ih (by omega) (i::w) (by rw [List.length_cons]; omega) b⟩

/-- The order-indexed signed argument. The only operator bounds are on
the shifted form carrier. The input f is the *unprojected* signed force.
The g and y columns are already projected, including all collar terms. -/
theorem oneHole_carrier_ledger (s : ℕ) (I : F →L[ℝ] H)
    (v : Word → energyGraph 3 I) (z : Word → Column 3 F) (f g y : Word → Column 3 H)
    {C N X Y D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (G : Word → Phys → F →L[ℝ] F) (table : OneHoleMatrixRows (2*s) D G)
    (zero : G [] 0 = 0) (small : ∀ x u, ‖G [] x u‖ ≤ (1/4:ℝ)*‖u‖)
    (coord : ∀ w : Word, w.length+1 < s → ∀ i : Fin 3, ∀ᵐ x ∂volume, z (i::w) x = x i • z w x)
    (src : ∀ w : Word, w.length < s → ∀ᵐ x ∂volume, I.adjoint (f w x) = G [] x (z w x))
    (ev : ∀ w : Word, w.length < s →
      energyTransverse I (v w) = angularTail (oneHoleLedgerFloor s w) (z w))
    (law : ∀ w : Word, w.length < s → ∀ r, OneHoleIMSPair I C r (v w)
      (angularTail (oneHoleLedgerFloor s w) (f w) + g w) (y w))
    (high : ∀ w : Word, w.length < s → OneHoleModeOrder (s+1) (energyValue I (v w)) X)
    (low : ∀ w : Word, w.length < s → OneHoleModeOrder (s+1) (y w) Y)
    (reg : ∀ w : Word, w.length < s → OneHoleModeOrder s (g w) N) :
    ∀ w : Word, w.length < s →
      let B := oneHoleLedgerCost s C N X Y D (s-1)
      OneHoleModeOrder (s+1) (angularTail (oneHoleLedgerFloor s w) (z w)) B ∧
      OneHoleModeOrder (s+2) (energyValue I (v w)) B := by
  let Fw := fun w => angularTail (oneHoleLedgerFloor s w) (f w)
  let paid := fun (B : ℝ) (w : Word) =>
    OneHoleModeOrder (s+1) (angularTail (oneHoleLedgerFloor s w) (z w)) B ∧
    OneHoleModeOrder (s+2) (energyValue I (v w)) B
  have mono {B U : ℝ} {w : Word} (h : paid B w) (le : B ≤ U) : paid U w :=
    ⟨oneHole_order_mono h.1 le,oneHole_order_mono h.2 le⟩
  have rows (r : ℕ) (le : r ≤ 2*s) : OneHoleMatrixRows r D G := by
    intro w hw
    obtain ⟨a,b,c,d⟩ := table w (hw.trans le)
    exact ⟨a,b,c,fun h => d (h.trans_le le)⟩
  have gain (w : Word) (hw : w.length < s) {T : ℝ} {J : ℕ → ℝ → ℝ}
      (test : OneHoleCarrierCharge I s (v w) (Fw w) T J) :
      paid (oneHoleRowCost s C N X Y T J) w := by
    obtain ⟨a,b⟩ := oneHole_carrier_graph_gain I s (v w) (Fw w) (g w) (y w)
      hC (law w hw) (high w hw) (low w hw) (reg w hw) test
    rw [ev w hw] at a
    exact ⟨oneHole_order_mono a ((le_max_left _ _).trans (le_max_right _ _)),
      oneHole_order_mono b ((le_max_right _ _).trans (le_max_right _ _))⟩
  let B := oneHoleLedgerCost s C N X Y D
  have descend (a : ℕ) (w : Word) (hw : w.length < s) (depth : s ≤ w.length+a+1) :
      paid (B a) w := by
    induction a generalizing w with
    | zero =>
      have last : w.length+1 = s := by omega
      have same : energyTransverse I (v w) = z w := by
        simpa [oneHoleLedgerFloor,last,angularTail] using ev w hw
      have full : Fw w = f w := by simp [Fw,oneHoleLedgerFloor,last,angularTail]
      have eq : ∀ᵐ x ∂volume, I.adjoint (Fw w x) = G [] x (energyTransverse I (v w) x) := by
        rw [full,same]
        exact src w hw
      exact gain w hw (oneHole_terminal_charge I s (v w) (Fw w) hD G
        (rows (s+1) (by omega)) small eq)
    | succ a ih =>
      by_cases ok : s ≤ w.length+a+1
      · exact mono (ih w hw ok) (le_max_left _ _)
      have len : w.length+a+2 = s := by omega
      have children := longer_words s a (B a) z coord (fun u hu h => (ih u hu h).1)
        a le_rfl w len
      have eq : I.adjoint.compLpL 2 volume (f w) = oneHoleMatrixColumn (G []) (z w) := by
        apply Lp.ext
        exact (I.adjoint.coeFn_compLpL (f w)).trans
          (Filter.EventuallyEq.trans (src w hw) (oneHole_matrix_column_read table _).symm)
      have price : OneHoleModeOrder (s+1) (I.adjoint.compLpL 2 volume (Fw w))
          (3*oneHoleCarrierCost (s+1) D (B a) a) := by
        unfold Fw
        rw [oneHoleLedgerFloor,if_neg (show w.length+1 ≠ s by omega),← oneHole_tail_real_map,eq]
        exact oneHole_carrier_taylor s (s+1) a hD (ledger_nonneg s C N X Y D a)
          G (rows (s+1+a+1) (by omega)) zero (z w) children
      exact mono (gain w hw (oneHole_projected_charge I s (v w) (Fw w) price)) (le_max_right _ _)
  exact fun w hw => descend (s-1) w hw (by omega)

end ThermalCrystals.Ground.LiftRegularity
