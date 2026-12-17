import ThermalCrystals.Ground.PhysicalConormalRemainderMaskedTest
import ThermalCrystals.Ground.TheoremJBSourceIncrement
import ThermalCrystals.Ground.TheoremJTestedEqAdmissible

/-! # The first-lift form remainder and the physical G1 increment -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nₛ" => N-2
local notation "H₀" => ColumnSpace' S nₛ

variable (Γ : GroundCell M l hl) (hn : 2 ≤ (M.q*l^3)) {c R : Phys} {δ C a b b' : ℝ}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {hN : (M.q*l^3) = (M.q*l^3-2)+2}
    {Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) (δ/(l:ℝ)) C}

/-- Subtraction at the same receiver displacement removes the reference shift
and the common kinetic form on the very same exterior carrier. -/
theorem firstLift_frozen_increment (mat : JointPotentialMatrix Q b') (z : Phys × Phys)
    (hz : ‖z‖ ≤ b') (u v : Q.Carrier) :
    frozenXForm Q u v z = ∫ p : ColumnIndex' nₛ, (Γ.twoHoleFirstTagIncrement hn gr c R z.1 z.2 p.2.2.2 : ℂ) *
      (conj (Q.evaluation u p) * Q.evaluation v p) ∂columnMeasure' S nₛ := by
  let f := fun (w : Phys × Phys) (p : ColumnIndex' nₛ) =>
    (Γ.twoHolePotentialIncrement hN gr (greenProjection S c) (greenProjection S R) w p.2.2.2 : ℂ) *
      (conj (Q.evaluation u p) * Q.evaluation v p)
  have row (w : Phys × Phys) (hw : ‖w‖ ≤ b') :
      Integrable (f w) (columnMeasure' S nₛ) ∧
      referenceChartPair Q u v w - inner ℂ u v = ∫ p, f w p ∂columnMeasure' S nₛ := by
    have jet := mat.jets 0 Fin.elim0 w hw u v
    exact ⟨by simpa only [f, iteratedFDeriv_zero_apply] using jet.1,
      by simpa only [f, iteratedFDeriv_zero_apply] using jet.2.1 rfl⟩
  have hz₀ : ‖((0 : Phys), z.2)‖ ≤ b' :=
    (show ‖((0 : Phys), z.2)‖ ≤ ‖z‖ by simp [Prod.norm_def]).trans hz
  obtain ⟨hi, he⟩ := row z hz
  obtain ⟨hi₀, he₀⟩ := row (0,z.2) hz₀
  have diff : frozenXForm Q u v z =
      (∫ p, f z p ∂columnMeasure' S nₛ) - (∫ p, f (0,z.2) p ∂columnMeasure' S nₛ) := by
    rw [← he, ← he₀, frozenXForm]
    ring
  rw [diff, ← integral_sub hi hi₀]
  apply integral_congr_ae
  filter_upwards with p
  simp only [f, twoHoleFirstTagIncrement, Complex.ofReal_sub, sub_mul]
  <;> rfl

/-- The Riesz remainder has the positive B matrix element. The minus sign in
the projected forcing comes from the signed dual row of the ground equation.
The exterior cutoff on B is at the G1 scale δ/2. -/
theorem firstLift_remainder_pair {D : ℝ} {K : ℕ → ℝ} (F : PhysicalSecondTagFields Q a D K)
    (G : FullSpectatorFields Q b K) (mat : JointPotentialMatrix Q b') (ba : b ≤ a)
    (hδ : 0 < δ) (z : Phys × Phys) (hz : ‖z‖ < b) (hz' : ‖z‖ ≤ b')
    (hx : ‖greenProjection S z.1‖ ≤ (δ/2)/(l:ℝ))
    (u v : Q.Carrier) (w : H₀)
    (base : Q.evaluation u = Γ.twoHolePhysicalSmoothMask c R δ w)
    (fixed : Γ.twoHolePhysicalSmoothMask c R δ (Q.evaluation v) = Q.evaluation v) :
    inner ℝ (G.remainder 0 Fin.elim0 z u) v =
      inner ℝ (Γ.twoHoleBMultiplier hn gr c R (δ/2) z.1 z.2 w) (Q.evaluation v) := by
  have lp : 0 < (l:ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  have hd : 0 < δ/(l:ℝ) := div_pos hδ lp
  have small : (δ/2)/(l:ℝ) ≤ δ/(l:ℝ) := div_le_div_of_nonneg_right (by linarith) lp.le
  let X := cellPoint S c
  let Y := cellPoint S R
  change twoHoleSmoothMask S nₛ X Y (δ/(l:ℝ)) (Q.evaluation v) = Q.evaluation v at fixed
  have supp := mem_twoHoleSupport_of_smoothMask_fixed hd small fixed
  have sv := twoHoleSmoothMask_coe S nₛ X Y (δ/(l:ℝ)) (Q.evaluation v)
  rw [fixed] at sv
  have sw := twoHoleSmoothMask_coe S nₛ X Y (δ/(l:ℝ)) w
  change Q.evaluation u = twoHoleSmoothMask S nₛ X Y (δ/(l:ℝ)) w at base
  rw [← base] at sw
  have mult := (Γ.firstTagSymbol_bdd hn gr c R (half_pos hδ) (fun _ => (0,0)) hx z.2).coe w
  have hpair : frozenXForm Q u v z =
      inner ℂ (Γ.twoHoleBMultiplier hn gr c R (δ/2) z.1 z.2 w) (Q.evaluation v) := by
    rw [Γ.firstLift_frozen_increment hn mat z hz', Γ.twoHoleBMultiplier_eq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [supp, sv, sw, mult] with p hp hfix hw hb
    by_cases zero : Q.evaluation v p = 0
    · simp [zero]
    have one : (twoHoleSmooth X Y (δ/(l:ℝ)) nₛ p : ℂ) = 1 := by
      have h : ((twoHoleSmooth X Y (δ/(l:ℝ)) nₛ p : ℂ) - 1) * Q.evaluation v p = 0 := by
        rw [sub_mul, ← hfix]
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right zero)
    have symbol : Γ.firstTagSymbol hn gr c R (δ/2) z.1 z.2 p =
        Γ.twoHoleFirstTagIncrement hn gr c R z.1 z.2 p.2.2.2 :=
      Set.indicator_of_mem (hp zero) _
    rw [hw, one, one_mul, hb, symbol]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [G.remainder_pair F 0 Fin.elim0 z hz ba u v, iteratedFDeriv_zero_apply, hpair,
    L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℂ)]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)).symm.trans
    (integral_congr_ae (.of_forall fun x => (real_inner_eq_re_inner ℂ _ _).symm))

end ThermalCrystals.Ground.GroundCell
