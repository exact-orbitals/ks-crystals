import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierTest
import ThermalCrystals.Ground.OneHoleJetLiftDoubleProduct

/-! # The terminal word at all orders

Split one forward difference at a time. The undifferentiated multiplier
stays at x, so no translated principal coefficient is needed. The other
term is a first difference of the matrix acting on a translation of the
lower column. Its uniform norm uses one fewer carrier derivative.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private line_at from ThermalCrystals.Ground.OneHoleJetLiftLocalTaylorLine
open private first_product from ThermalCrystals.Ground.OneHoleJetLiftDoubleProduct
attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
local notation "Table" => List (Fin 3) → Phys → F →L[ℝ] F

private theorem carrier_translate {s : ℕ} {L : ℝ} (a : Phys) {z : Column 3 F}
    (h : OneHoleModeOrder s z L) : OneHoleModeOrder s (translate a z) L := by
  induction s generalizing z with
  | zero =>
    change ‖translate a z‖ ≤ L
    rw [(translate a).norm_map]
    exact h
  | succ s ih =>
    rw [OneHoleModeOrder] at h ⊢
    obtain ⟨m,g,w,p⟩ := h
    rw [LinearIsometry.norm_map]
    exact ⟨m,fun i => translate a (g i),weakGradient_translate z g w a,fun i => ih (p i)⟩

/-- The divided-difference table is bounded uniformly even as the step
passes through zero. -/
theorem oneHole_matrix_step_rows {s : ℕ} {D : ℝ} {G : Table}
    (h : OneHoleMatrixRows (s+1) D G) (hD : 0 ≤ D) (i : Fin 3) (t : ℝ) :
    OneHoleMatrixRows s D (fun w => oneHoleOpStep (EuclideanSpace.single i 1) t (G w)) := by
  intro w le
  let e := EuclideanSpace.single i (1:ℝ)
  obtain ⟨cont,sym,_,der⟩ := h w (by omega)
  have lt : w.length < s+1 := by omega
  have cap := (h (i::w) (by simpa using le)).2.2.1
  refine ⟨?_,?_,?_,?_⟩
  · exact (continuous_const (y := t⁻¹)).smul
      ((cont.comp (continuous_id.add continuous_const)).sub cont)
  · intro x y z
    change inner ℝ (oneHoleOpStep e t (G w) x y) z = inner ℝ y (oneHoleOpStep e t (G w) x z)
    simp only [oneHoleOpStep,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right]
    have hs (a : Phys) : inner ℝ (G w a y) z = inner ℝ y (G w a z) := sym a y z
    rw [hs,hs]
  · intro x y
    have line (u : ℝ) : HasDerivAt (fun a : ℝ => G w (x + a • e))
        (G (i::w) (x + u • e)) u := by
      have move (b : ℝ) : x + b • e = x + u • e + ((b-u)*1) • e := by
        rw [mul_one,sub_smul]
        abel
      simpa only [one_smul] using line_at (p := fun a => x + a • e) i u 1 move
        (der lt i (x + u • e))
    have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun a : ℝ => G w (x + a • e)) (f' := fun a => G (i::w) (x + a • e))
      (s := Set.univ) (fun a _ => (line a).hasDerivWithinAt)
      (fun a _ => ContinuousLinearMap.opNorm_le_bound _ hD (cap _)) convex_univ
      (Set.mem_univ 0) (Set.mem_univ t)
    simp only [zero_smul,add_zero,sub_zero] at mv
    have bound : ‖oneHoleOpStep e t (G w) x‖ ≤ D := by
      by_cases ht : t = 0
      · simpa [oneHoleOpStep,ht] using hD
      rw [oneHoleOpStep,norm_smul,norm_inv]
      exact (mul_le_mul_of_nonneg_left mv (by positivity : 0 ≤ ‖t‖⁻¹)).trans_eq (by
        rw [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht),mul_one])
    exact ((oneHoleOpStep e t (G w) x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  · intro _ j x
    let d := EuclideanSpace.single j (1:ℝ)
    have a : HasDerivAt (fun u : ℝ => G w (x + t • e + u • d))
        (G (j::w) (x + t • e)) 0 := der lt j _
    have b : HasDerivAt (fun u : ℝ => G w (x + u • d)) (G (j::w) x) 0 := der lt j _
    change HasDerivAt (fun u : ℝ => t⁻¹ • (G w (x + u • d + t • e) - G w (x + u • d)))
      (t⁻¹ • (G (j::w) (x+t • e) - G (j::w) x)) 0
    have swap (u : ℝ) : x + u • d + t • e = x + t • e + u • d := add_right_comm _ _ _
    simp_rw [swap]
    exact (a.sub b).const_smul t⁻¹

def oneHoleTerminalCost (D L : ℝ) : ℕ → ℝ
  | 0 => 0
  | s+1 => oneHoleTerminalCost D L s + 2^s * (D*L)

variable [TopologicalSpace.SeparableSpace F]

private theorem terminal_steps (r : ℕ) {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (G : Table) (table : OneHoleMatrixRows r D G)
    (small : ∀ x y, ‖G [] x y‖ ≤ (1/4:ℝ)*‖y‖)
    (z : Column 3 F) (old : ∀ s : ℕ, s < r → OneHoleModeOrder s z L) :
    OneHoleCarrierSteps (oneHoleTerminalCost D L r) r z (oneHoleMatrixColumn (G []) z) := by
  induction r generalizing z with
  | zero =>
    change ‖oneHoleMatrixColumn (G []) z‖ ≤ (1/4:ℝ)*‖z‖ + 0
    rw [add_zero]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [oneHole_matrix_column_read table z] with x hx
    rw [hx]
    exact small _ _
  | succ s ih =>
    intro i t e
    let Y := fun w => oneHoleOpStep e t (G w)
    have rows : OneHoleMatrixRows s D Y := oneHole_matrix_step_rows table hD i t
    have prev : OneHoleMatrixRows s D G := by
      intro w le
      obtain ⟨a,b,c,d⟩ := table w (by omega)
      exact ⟨a,b,c,fun _ => d (by omega)⟩
    let b := translate (t • e) z
    have eq : difference e t (oneHoleMatrixColumn (G []) z) =
        oneHoleMatrixColumn (G []) (difference e t z) + oneHoleMatrixColumn (Y []) b := by
      apply Lp.ext
      filter_upwards [first_product e t (G []) z _ (oneHole_matrix_column_read table z),
        Lp.coeFn_add (oneHoleMatrixColumn (G []) (difference e t z)) (oneHoleMatrixColumn (Y []) b),
        oneHole_matrix_column_read table (difference e t z),oneHole_matrix_column_read rows b,
        translate_ae (t • e) z] with x m a c d hb
      change b x = z (x + t • e) at hb
      rw [m,a,Pi.add_apply,c,d,hb] <;> rfl
    rw [eq]
    exact oneHole_carrier_steps_add (ih prev _ (fun j hj => oneHole_order_step (old (j+1) (by omega)) i t))
      (oneHole_order_matrix rows hD hL b (carrier_translate _ (old s (by omega))))

private theorem carrier_lower {j s : ℕ} {L : ℝ} {z : Column 3 F} (le : j ≤ s)
    (old : OneHoleModeOrder s z L) : OneHoleModeOrder j z L := by
  induction le with
  | refl => exact old
  | step _ ih => exact ih (oneHole_order_down old)

/-- `oneHole_carrier_signed_half` without the separability instances, which its
proof does not use and which this file's spaces do not carry. -/
private theorem signed_half {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (I : F →L[ℝ] H) (r : ℕ) (v : energyGraph 3 I) (f : Column 3 H) {L : ℝ}
    (paid : OneHoleCarrierSteps L r (energyTransverse I v) (I.adjoint.compLpL 2 volume f)) :
    OneHoleSignedHalf I (L^2) r v f := by
  induction r generalizing v f with
  | zero =>
    let y := I.adjoint.compLpL 2 volume f
    let x := energyTransverse I v
    change ‖y‖ ≤ (1/4:ℝ)*‖x‖ + L at paid
    change inner ℝ f (I.compLpL 2 volume x) ≤ (1/2:ℝ)*‖v‖^2 + L^2
    rw [fiber_adjoint_pair]
    refine (@real_inner_le_norm _ _ MeasureTheory.L2.innerProductSpace y x).trans ?_
    have tle : ‖x‖ ≤ ‖v‖ := by
      simpa only [one_mul] using ((energyTransverse I).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (energyTransverse_norm_le I) (norm_nonneg v))
    have bound : ‖x‖^2 ≤ ‖v‖^2 := pow_le_pow_left₀ (norm_nonneg _) tle 2
    linarith only [mul_le_mul_of_nonneg_right paid (norm_nonneg x),bound,sq_nonneg (‖x‖-2*L)]
  | succ r ih =>
    intro i t e
    apply ih
    rw [energyDifference_transverse,difference_fiber]
    exact paid i t

theorem oneHole_carrier_terminal_half {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (s : ℕ) (v : energyGraph 3 I) (f : Column 3 H)
    {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (G : Table) (table : OneHoleMatrixRows (s+1) D G)
    (small : ∀ x y, ‖G [] x y‖ ≤ (1/4:ℝ)*‖y‖)
    (pair : ∀ᵐ x ∂volume, I.adjoint (f x) = G [] x (energyTransverse I v x))
    (old : OneHoleModeOrder s (energyTransverse I v) L) :
    OneHoleSignedHalf I ((oneHoleTerminalCost D L (s+1))^2) (s+1) v f := by
  have eq : I.adjoint.compLpL 2 volume f = oneHoleMatrixColumn (G []) (energyTransverse I v) := by
    apply Lp.ext
    exact (I.adjoint.coeFn_compLpL f).trans
      (Filter.EventuallyEq.trans pair (oneHole_matrix_column_read table _).symm)
  apply signed_half
  rw [eq]
  apply terminal_steps _ hD hL G table small
  intro j hj
  have le : j ≤ s := by omega
  exact carrier_lower le old

end ThermalCrystals.Ground.LiftRegularity
