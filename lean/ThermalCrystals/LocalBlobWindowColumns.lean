import ThermalCrystals.LocalBlobWindowContraction

/-! # Identification of the physical synthesis columns and reciprocal phase -/
noncomputable section
open Finset
namespace ThermalCrystals.BlobBudget

private abbrev Freq₃ := Fin 3 → ℤ

theorem window_character (a : ℝ) (y x : Phys) (k : Freq₃) :
    UnitAddTorus.mFourier k (windowRefProjection (a⁻¹ • (x-y))) =
      Complex.exp ((cellWindowPhase (4*a) y k x : ℂ) * Complex.I) := by
  let v := (1/4 : ℝ) • (a⁻¹ • (x-y))
  change NeutralMotif.probeLattice.lift (fun θ => UnitAddTorus.mFourier k θ) v = _
  rw [Uniqueness.lift_mFourier_exp]
  apply congrArg Complex.exp
  simp [Lattice.momentum,NeutralMotif.probeLattice,v,cellWindowPhase,Fin.sum_univ_three,
    PiLp.smul_apply,PiLp.sub_apply,div_eq_mul_inv]
  ring

/-- The linear combination tested by the physical contraction theorem is
exactly the sum of the concrete sine and cosine columns in physical volume. -/
theorem windowSynthesis_columns {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (small : a ≤ greenInjectivityRadius S) (y : Phys)
    (F : Finset Freq₃) (c : Freq₃ → ℂ) (θ : Cell) :
    windowSynthesis S u a y F c θ =
      ∑ k ∈ F, ((c k).re * (cellWindowPair S u a (4*a) y k θ).1 -
        (c k).im * (cellWindowPair S u a (4*a) y k θ).2) := by
  simp only [windowSynthesis,cellWindowPair]
  rcases cellWindow_common_lift hu S ha small y θ with h | ⟨x,_,_,h⟩
  · simp_rw [h]; simp
  · simp_rw [h]
    rw [Complex.re_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [Complex.mul_re,window_character,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    ring

end ThermalCrystals.BlobBudget
