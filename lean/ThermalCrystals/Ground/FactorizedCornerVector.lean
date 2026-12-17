import ThermalCrystals.Ground.FactorizedCornerSource

/-! # The factorized Laplacian and axis identity on complex and Banach-valued dipoles -/

noncomputable section
open InnerProductSpace
open scoped ContDiff Laplacian
namespace ThermalCrystals.Ground.FactorizedCorner

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def vectorSubtraction {n : ℕ} (Z κ ζ : ℝ) (v u : Space 3 →L[ℝ] H) (x : Space n) (y : Space 3) :=
  (radialFactor n Z κ ‖x‖*dipoleFactor ζ ‖y‖) • v y + correction n ζ ‖x‖ ‖y‖ • u y

def vectorHamiltonian {n : ℕ} (Z ζ : ℝ) (w : Space n → Space 3 → H) (x : Space n) (y : Space 3) :=
  (-(1/2):ℝ) • ((Δ (fun z => w z y)) x+(Δ (w x)) y) - (Z/‖x‖+ζ/‖y‖) • w x y

theorem vector_axis {n : ℕ} (Z κ ζ : ℝ) (v u : Space 3 →L[ℝ] H) (y : Space 3) :
    -vectorSubtraction (n := n) Z κ ζ v u 0 y = (ζ*‖y‖^5/360) • u y := by
  simp [vectorSubtraction,radialFactor,correction,← neg_smul]
  module

/-- The source decomposition used in (35), now for genuine vector dipoles. Its real-linear
maps include arbitrary complex-valued tested vectors. -/
theorem vector_source_remainder {n : ℕ} (hn : 0<n) (Z κ ζ : ℝ) (α u : Space 3 →L[ℝ] H)
    {x : Space n} {y : Space 3} (hx : x ≠ 0) (hy : y ≠ 0) :
    let r := ‖x‖
    let s := ‖y‖
    let v := (α-u) y
    let e := dipoleFactor ζ s
    vectorHamiltonian Z ζ (vectorSubtraction Z κ ζ (α-u) u) x y -
      ((-leading n*r^2+leading n*κ*r^3) • v +
        (leading n*ζ*r^2*s) • ((1/2:ℝ) • α y-u y)) =
      (-leading n*r^2*(e-1+ζ*s/2) + leading n*κ*r^3*(e-1) -
        (Z*quintic n Z κ*r^4+ζ^2/8*radialFactor n Z κ r)*e) • v -
        ((Z/r+ζ/s)*correction n ζ r s) • u y := by
  let w := vectorSubtraction (n := n) Z κ ζ (α-u) u
  have nx := contDiffAt_norm (n := 2) ℝ hx
  have ny := contDiffAt_norm (n := 2) ℝ hy
  have sx : ContDiffAt ℝ 2 (fun z => w z y) x := by
    dsimp [w,vectorSubtraction,radialFactor,correction,dipoleFactor]; fun_prop
  have sy : ContDiffAt ℝ 2 (w x) y := by
    change ContDiffAt ℝ 2 (fun z => _) y
    dsimp [w,vectorSubtraction,radialFactor,correction,dipoleFactor]; fun_prop
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  let A := L.comp α
  let U := L.comp u
  have proj (X : Space n) (Y : Space 3) :
      L (w X Y) = subtraction Z κ ζ (A-U) U X Y := by
    simp [w,A,U,vectorSubtraction,subtraction,smul_eq_mul,mul_assoc]
  have eqx : L ∘ (fun z => w z y) = fun z => subtraction Z κ ζ (A-U) U z y := funext fun z => proj z y
  have eqy : L ∘ w x = subtraction Z κ ζ (A-U) U x := funext fun z => proj x z
  have PX := sx.laplacian_CLM_comp_left (l := L)
  have PY := sy.laplacian_CLM_comp_left (l := L)
  rw [eqx] at PX
  rw [eqy] at PY
  simp only [Function.comp_apply] at PX PY
  unfold vectorHamiltonian
  change L ((-(1/2):ℝ) • ((Δ (fun z => w z y)) x + (Δ (w x)) y) - _ • w x y - _) = _
  simp only [map_add,map_sub,map_smul,smul_eq_mul,← PX,← PY,proj,sub_apply]
  have eqn := corner_source_remainder hn Z κ ζ A U hx hy
  dsimp only [cornerHamiltonian,A,U,ContinuousLinearMap.comp_apply] at eqn
  dsimp only [A,U,ContinuousLinearMap.comp_apply]
  linear_combination eqn

end ThermalCrystals.Ground.FactorizedCorner
