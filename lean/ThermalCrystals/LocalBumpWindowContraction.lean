module

public import ThermalCrystals.LocalBumpWindowBound
public import ThermalCrystals.FourierModeAllocation

/-! The localized Fourier modes of all electrons together, normalized by the numbers of modes,
define a contraction. This gives occupation numbers at most one for the trial state. -/

@[expose] public noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace ThermalCrystals.Crowding

/-- An injective choice of `m` frequencies in the cube. -/
def frequencyPacking (m : ℕ) : Fin m ↪ FourierMode :=
  (exists_box_mode_packing m).some.trans
    ⟨fun k i => ((k i : ℕ):ℤ),fun k l eq => funext fun i => Fin.ext (by
      have h : ((k i : ℕ):ℤ) = ((l i : ℕ):ℤ) := congrFun eq i
      exact_mod_cast h)⟩

/-- A set of `m` frequencies contained in a cube of side of order `m^(1/3)`. -/
def windowModes (m : ℕ) : Finset FourierMode := univ.map (frequencyPacking m)

theorem windowModes_card (m : ℕ) : (windowModes m).card = m := by simp [windowModes]

/-- The bump centred at `y` times the real part of the trigonometric polynomial with coefficients
`c`, periodized. -/
def windowSynthesis (S : Lattice) (u : Phys → ℝ) (a : ℝ) (y : Phys)
    (F : Finset FourierMode) (c : FourierMode → ℂ) : Cell → ℝ := periodizedSmear S (fun x => bumpRoot u a y x *
      (∑ k ∈ F, c k * UnitAddTorus.mFourier k (windowRefProjection (a⁻¹ • (x-y)))).re)

private theorem synthesis_smooth {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (y : Phys) (F : Finset FourierMode) (c : FourierMode → ℂ) :
    IsSmoothCell (windowSynthesis S u a y F c) := by
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') y
  have hs : ContDiff ℝ ∞ (bumpRoot u a y) := contDiff_const.mul ht.1
  have hc : HasCompactSupport (bumpRoot u a y) := ht.2.1.mul_left
  apply periodizedSmear_smooth S _ hc.mul_right
  apply hs.mul
  apply Complex.reCLM.contDiff.comp
  apply ContDiff.sum
  intro k _
  apply contDiff_const.mul
  exact (Uniqueness.contDiff_lift_mFourier NeutralMotif.cubicLattice k).comp
    (show ContDiff ℝ ∞ (fun x : Phys => (1/4 : ℝ) • (a⁻¹ • (x-y))) by fun_prop)

/-- Let the `i`-th bump have `mᵢ` modes, each multiplied by `mᵢ^(-1/2)`. The squared norm of a
linear combination of all these functions is at most the sum of the squared coefficients, also
when the bumps overlap. -/
theorem window_contraction {u : Phys → ℝ} (hu : UnitBump u)
    {U : ℝ} (bound : ∀ x, |u x| ≤ U) (S : Lattice) {n : ℕ} {a : Fin n → ℝ}
    (h : ∀ i, 0 < a i) (y : Fin n → Phys)
    (small : ∀ i, a i ≤ greenInjectivityRadius S) (c : Fin n → FourierMode → ℂ) :
    let A := max 1 (64*U^2)
    let m := bumpModeCount A (fun i => (a i)^(-(6/5):ℝ))
    (∫ θ, (∑ i, (Real.sqrt (m i : ℝ))⁻¹ *
        windowSynthesis S u (a i) (y i) (windowModes (m i)) (c i) θ)^2 ∂cellMeasure S)
      ≤ ∑ i, ∑ k ∈ windowModes (m i), ‖c i k‖^2 := by
  intro A m
  obtain ⟨_,cap,_⟩ := bump_mode_allocation A (le_max_left _ _) (fun i => (a i)^(-(6/5):ℝ))
    fun i => Real.rpow_pos_of_pos (h i) _
  let v i := windowSynthesis S u (a i) (y i) (windowModes (m i)) (c i)
  let w i := (Real.sqrt (m i : ℝ))⁻¹
  let d i := ∑ k ∈ windowModes (m i), ‖c i k‖^2
  have sqw i : (w i)^2 = (m i : ℝ)⁻¹ := by rw [show w i = _ from rfl,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have cont i : Continuous (v i) := continuous_of_isSmoothCell (synthesis_smooth hu S (h i) _ _ _)
  have cint (f : Cell → ℝ) (hf : Continuous f) : Integrable f (cellMeasure S) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have point θ := Finset.sum_mul_sq_le_sq_mul_sq univ w (fun i => v i θ)
  change (∫ θ, (∑ i, w i*v i θ)^2 ∂cellMeasure S) ≤ ∑ i, d i
  calc
    _ ≤ ∫ θ, (∑ i, (w i)^2)*(∑ i, (v i θ)^2) ∂cellMeasure S := integral_mono
      (cint _ ((continuous_finsetSum _ (fun i _ => continuous_const.mul (cont i))).pow 2))
      (cint _ (continuous_const.mul (continuous_finsetSum _ (fun i _ => (cont i).pow 2)))) point
    _ = (∑ i, (m i : ℝ)⁻¹)*(∑ i, ∫ θ, (v i θ)^2 ∂cellMeasure S) := by
      rw [integral_const_mul,integral_finsetSum (f:=fun i θ => (v i θ)^2) univ (fun i _ => cint _ ((cont i).pow 2))]; simp only [sqw]
    _ ≤ A⁻¹ * ∑ i, 64*U^2*d i := mul_le_mul cap
      (sum_le_sum fun i _ => cellWindow_fourier_synthesis hu bound S (h i) (small i) _ _ _)
      (sum_nonneg fun i _ => integral_nonneg fun θ => sq_nonneg _) (by positivity [show 0<A from lt_of_lt_of_le zero_lt_one (le_max_left _ _)])
    _ ≤ ∑ i, d i := by
      rw [← mul_sum,← mul_assoc]
      apply mul_le_of_le_one_left (sum_nonneg fun i _ => sum_nonneg fun k _ => sq_nonneg _)
      have pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [← div_eq_inv_mul,div_le_one pos]
      exact le_max_right _ _

/-- Every coordinate of these frequencies lies between zero and the side of the cube. -/
theorem windowModes_coord {m : ℕ} {k : Fin 3 → ℤ} (mem : k ∈ windowModes m) (j : Fin 3) :
    0 ≤ k j ∧ k j < (boxModeSide m : ℤ) := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp mem
  change 0 ≤ (((exists_box_mode_packing m).some i j : ℕ) : ℤ) ∧ (((exists_box_mode_packing m).some i j : ℕ) : ℤ) < (boxModeSide m : ℤ)
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ((exists_box_mode_packing m).some i j).isLt⟩

end ThermalCrystals.Crowding
