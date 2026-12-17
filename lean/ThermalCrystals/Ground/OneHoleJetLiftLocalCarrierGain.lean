import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierTerminal

/-! # Gain both orders from a single squared-mask law

At fixed source order s use that law successively at orders 0 through
s+1. This keeps the realization, gate and graph fixed. The terminal
coefficient sees only lower carrier differences from this same sequence.
No carrier bound from a separately chosen realization is an input.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private form_transverse_le from ThermalCrystals.Ground.OneHoleJetLiftLocalFormEnergy
open private steps_of_order from ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierTest
open private terminal_steps carrier_lower from ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierTerminal
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace H]

def OneHoleCarrierCharge (I : F →L[ℝ] H) (s : ℕ) (v : energyGraph 3 I)
    (f : Column 3 H) (T : ℝ) (J : ℕ → ℝ → ℝ) : Prop :=
  OneHoleSignedHalf I T 0 v f ∧
    ∀ r : ℕ, r ≤ s → ∀ B : ℝ, 0 ≤ B → OneHoleModeOrder r (energyTransverse I v) B →
      OneHoleSignedHalf I (J r B) (r+1) v f

def oneHoleCarrierLadderCost (C N X Y T : ℝ) (J : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (2*(T+N*X+C*Y^2))
  | r+1 =>
    let B := oneHoleCarrierLadderCost C N X Y T J r
    max B (Real.sqrt (4*((J r B + 4*N^2) + C*Y^2)))

/-- The longest word starts with just the small principal part. -/
theorem oneHole_terminal_charge (I : F →L[ℝ] H) (s : ℕ) (v : energyGraph 3 I) (f : Column 3 H)
    {D : ℝ} (hD : 0 ≤ D) (G : List (Fin 3) → Phys → F →L[ℝ] F)
    (table : OneHoleMatrixRows (s+1) D G) (small : ∀ x y, ‖G [] x y‖ ≤ (1/4:ℝ)*‖y‖)
    (pair : ∀ᵐ x ∂volume, I.adjoint (f x) = G [] x (energyTransverse I v x)) :
    OneHoleCarrierCharge I s v f 0 (fun r B => (oneHoleTerminalCost D B (r+1))^2) := by
  have trunc (k : ℕ) (le : k ≤ s+1) : OneHoleMatrixRows k D G := by
    intro w hw
    obtain ⟨c,a,b,d⟩ := table w (hw.trans le)
    exact ⟨c,a,b,fun lt => d (lt.trans_le le)⟩
  constructor
  · have eq : I.adjoint.compLpL 2 volume f = oneHoleMatrixColumn (G []) (energyTransverse I v) := by
      apply Lp.ext
      exact (I.adjoint.coeFn_compLpL f).trans
        (Filter.EventuallyEq.trans pair (oneHole_matrix_column_read table _).symm)
    have price := terminal_steps 0 hD (le_refl (0:ℝ)) G (trunc 0 (Nat.zero_le _))
      small (energyTransverse I v) (fun j h => (Nat.not_lt_zero j h).elim)
    rw [← eq] at price
    simpa only [oneHoleTerminalCost,zero_pow (by decide : 2 ≠ 0)] using
      oneHole_carrier_signed_half I 0 v f price
  intro r le B hB old
  exact oneHole_carrier_terminal_half I r v f hD hB G (trunc (r+1) (by omega)) small pair old

/-- For each shorter word the adjoint image is paid by the already
estimated longer words. The charge is independent of the current carrier. -/
theorem oneHole_projected_charge (I : F →L[ℝ] H) (s : ℕ) (v : energyGraph 3 I) (f : Column 3 H)
    {L : ℝ} (paid : OneHoleModeOrder (s+1) (I.adjoint.compLpL 2 volume f) L) :
    OneHoleCarrierCharge I s v f (L^2) (fun _ _ => L^2) := by
  constructor
  · exact oneHole_carrier_signed_half I 0 v f
      (steps_of_order (carrier_lower (Nat.zero_le _) paid) _)
  intro r le _ _ _
  exact oneHole_carrier_signed_half I (r+1) v f
    (steps_of_order (carrier_lower (Nat.succ_le_succ le) paid) _)

/-- Only the value-side old row and the IMS loss are requested at Hˢ⁺¹.
The regular part g costs Hˢ by the backward test. -/
theorem oneHole_carrier_graph_gain (I : F →L[ℝ] H) (s : ℕ)
    (v : energyGraph 3 I) (f g y : Column 3 H) {C N X Y T : ℝ} {J : ℕ → ℝ → ℝ}
    (hC : 0 ≤ C) (pair : ∀ r, OneHoleIMSPair I C r v (f+g) y)
    (high : OneHoleModeOrder (s+1) (energyValue I v) X) (low : OneHoleModeOrder (s+1) y Y)
    (reg : OneHoleModeOrder s g N) (cost : OneHoleCarrierCharge I s v f T J) :
    let B := oneHoleCarrierLadderCost C N X Y T J
    OneHoleModeOrder (s+1) (energyTransverse I v) (B (s+1)) ∧
    OneHoleModeOrder (s+2) (energyValue I v)
      (oneHoleSignedTopCost C (J s (B s) + 4*N^2) X Y) := by
  intro B
  have ladder (r : ℕ) (le : r ≤ s+1) : OneHoleModeOrder r (energyTransverse I v) (B r) := by
    induction r with
    | zero =>
      have sq : ‖v‖^2 ≤ inner ℝ (f+g) (energyValue I v) + C*‖y‖^2 := pair 0
      -- The pairing on the column is the L² inner product; state each piece in the
      -- file's own notation so that linarith sees the same atoms.
      have split : inner ℝ (f+g) (energyValue I v) =
          inner ℝ f (energyValue I v) + inner ℝ g (energyValue I v) :=
        @inner_add_left ℝ _ _ _ MeasureTheory.L2.innerProductSpace f g (energyValue I v)
      rw [split] at sq
      have small : inner ℝ f (energyValue I v) ≤ (1/2:ℝ)*‖v‖^2 + T := cost.1
      have rem : inner ℝ g (energyValue I v) ≤ N * X :=
        (@real_inner_le_norm _ _ MeasureTheory.L2.innerProductSpace g (energyValue I v)).trans
          (mul_le_mul (oneHole_order_mass reg) (oneHole_order_mass high) (norm_nonneg _)
            ((norm_nonneg _).trans (oneHole_order_mass reg)))
      have loss := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (oneHole_order_mass low) 2) hC
      change ‖energyTransverse I v‖ ≤ Real.sqrt (2*(T+N*X+C*Y^2))
      apply (form_transverse_le I v).trans
      apply Real.le_sqrt_of_sq_le
      linarith only [sq,small,rem,loss]
    | succ r ih =>
      have old := ih (by omega)
      have signed := cost.2 r (by omega) (B r) ((norm_nonneg _).trans (oneHole_order_mass old)) old
      have top := oneHole_signed_top_add_order I r v f g signed
        (carrier_lower (show r ≤ s by omega) reg)
      exact oneHole_signed_top_carrier I r v _ y hC (pair (r+1)) old (carrier_lower le low) top
  have old := ladder s (by omega)
  have signed := cost.2 s le_rfl (B s) ((norm_nonneg _).trans (oneHole_order_mass old)) old
  exact ⟨ladder (s+1) le_rfl,oneHole_signed_top_gain I (s+1) v _ y hC (pair (s+1)) high low
    (oneHole_signed_top_add_order I s v f g signed reg)⟩

end ThermalCrystals.Ground.LiftRegularity
