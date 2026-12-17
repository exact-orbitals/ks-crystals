import ThermalCrystals.Ground.FactorizedCornerDipole
import ThermalCrystals.Ground.FactorizedCornerPowers

/-! # Exact two-centre source of the factorized corner subtraction -/

noncomputable section
open InnerProductSpace
open scoped Laplacian ContDiff
namespace ThermalCrystals.Ground.FactorizedCorner

private def comb {E : Type*} (A : ℝ) (f : E → ℝ) (B : ℝ) (g : E → ℝ) (x : E) :=
  A*f x + B*g x

private theorem comb_lap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (A B : ℝ) :
    (Δ (comb A f B g)) x = A*(Δ f) x + B*(Δ g) x := by
  change (Δ (A • f + B • g)) x = _
  calc _ = (Δ (A • f)) x + (Δ (B • g)) x := (hf.const_smul A).laplacian_add (hg.const_smul B)
       _ = _ := by rw [laplacian_smul A hf,laplacian_smul B hg]; rfl

private theorem radial_nat_lap {n : ℕ} {x : Space n} (hx : x ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    (Δ (fun z : Space n => ‖z‖^k)) x = k*((k:ℝ)+n-2)*‖x‖^(k-2) := by
  have he : (k:ℝ)-2 = ((k-2:ℕ):ℝ) := by simp [Nat.cast_sub hk]
  simpa only [he,Real.rpow_natCast] using laplacian_radial_power (k:ℝ) hx

private theorem dipole_nat_lap (v : Space 3 →L[ℝ] ℝ) {y : Space 3} (hy : y ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    (Δ (fun z : Space 3 => ‖z‖^k*v z)) y = k*((k:ℝ)+3)*‖y‖^(k-2)*v y := by
  have he : (k:ℝ)-2 = ((k-2:ℕ):ℝ) := by simp [Nat.cast_sub hk]
  simpa only [he,Real.rpow_natCast] using laplacian_solid_dipole_power (k:ℝ) v hy

/-- Add the two Coulomb centres after taking the Euclidean Laplacian in each independent variable. -/
def cornerHamiltonian {n : ℕ} (Z ζ : ℝ) (w : Space n → Space 3 → ℝ) (x : Space n) (y : Space 3) :=
  -((Δ (fun z => w z y)) x+(Δ (w x)) y)/2-(Z/‖x‖+ζ/‖y‖)*w x y

def subtraction {n : ℕ} (Z κ ζ : ℝ) (v u : Space 3 →L[ℝ] ℝ) (x : Space n) (y : Space 3) :=
  radialFactor n Z κ ‖x‖*(dipoleFactor ζ ‖y‖*v y) + correction n ζ ‖x‖ ‖y‖*u y

private theorem radialFactor_lap {n : ℕ} (Z κ : ℝ) {x : Space n} (hx : x ≠ 0) :
    (Δ (fun z : Space n => radialFactor n Z κ ‖z‖)) x =
      4*(n+2:ℝ)*quartic n*‖x‖^2 + 5*(n+3:ℝ)*quintic n Z κ*‖x‖^3 := by
  have sm := contDiffAt_norm (n := 2) ℝ hx
  change (Δ (comb (quartic n) (fun z : Space n => ‖z‖^4) (quintic n Z κ) (fun z => ‖z‖^5))) x = _
  rw [comb_lap (sm.pow 4) (sm.pow 5),radial_nat_lap hx (show 2 ≤ 4 by decide),radial_nat_lap hx (show 2 ≤ 5 by decide)]
  norm_num
  ring

private theorem correction_x {n : ℕ} (ζ : ℝ) (u : Space 3 →L[ℝ] ℝ) {x : Space n} (hx : x ≠ 0) (y : Space 3) :
    (Δ (fun z : Space n => correction n ζ ‖z‖ ‖y‖ * u y)) x =
      ζ*(leading n/18)*(2*n)*‖y‖^3*u y := by
  have eqn : (fun z : Space n => correction n ζ ‖z‖ ‖y‖ * u y) =
      comb (ζ*(leading n/18)*‖y‖^3*u y) (fun z => ‖z‖^2) (-ζ*‖y‖^5/360*u y) (fun _ => 1) := by
    funext z; dsimp [comb,correction]; ring
  rw [eqn,comb_lap ((contDiffAt_norm (n := 2) ℝ hx).pow 2) contDiffAt_const,
    radial_nat_lap hx (show 2 ≤ 2 by decide),laplacian_const]
  norm_num
  ring

private theorem correction_y {n : ℕ} (ζ : ℝ) (u : Space 3 →L[ℝ] ℝ) (x : Space n) {y : Space 3} (hy : y ≠ 0) :
    (Δ (fun z : Space 3 => correction n ζ ‖x‖ ‖z‖ * u z)) y =
      ζ*((leading n/18)*‖x‖^2*(18*‖y‖) - 40*‖y‖^3/360)*u y := by
  have eqn : (fun z : Space 3 => correction n ζ ‖x‖ ‖z‖ * u z) =
      comb (ζ*(leading n/18)*‖x‖^2) (fun z => ‖z‖^3*u z) (-ζ/360) (fun z => ‖z‖^5*u z) := by
    funext z; dsimp [comb,correction]; ring
  have sm := contDiffAt_norm (n := 2) ℝ hy
  rw [eqn,comb_lap ((sm.pow 3).mul u.contDiff.contDiffAt) ((sm.pow 5).mul u.contDiff.contDiffAt),
    dipole_nat_lap u hy (show 2 ≤ 3 by decide),dipole_nat_lap u hy (show 2 ≤ 5 by decide)]
  norm_num
  ring

/-- The true joint Euclidean Laplacian of the dipole correction on the two punctured axes. -/
theorem correction_laplacian {n : ℕ} (hn : 0<n) (ζ : ℝ) (u : Space 3 →L[ℝ] ℝ)
    {x : Space n} {y : Space 3} (hx : x ≠ 0) (hy : y ≠ 0) :
    -((Δ (fun z : Space n => correction n ζ ‖z‖ ‖y‖*u y)) x+
      (Δ (fun z : Space 3 => correction n ζ ‖x‖ ‖z‖*u z)) y)/2 =
      -leading n*ζ*‖x‖^2*‖y‖/2*u y := by
  rw [correction_x ζ u hx,correction_y ζ u x hy]
  linear_combination (u y)*correction_coefficients hn ζ ‖x‖ ‖y‖

/-- The exact two-centre identity contains both original charges. The Coulomb potential acting
on the correction and the degree-four radial terms are kept for the parent remainder estimate. -/
theorem corner_source_identity {n : ℕ} (hn : 0 < n) (Z κ ζ : ℝ) (v u : Space 3 →L[ℝ] ℝ)
    {x : Space n} {y : Space 3} (hx : x ≠ 0) (hy : y ≠ 0) :
    let r := ‖x‖
    let s := ‖y‖
    cornerHamiltonian Z ζ (subtraction Z κ ζ v u) x y =
      (-leading n*r^2+leading n*κ*r^3-Z*quintic n Z κ*r^4-ζ^2/8*radialFactor n Z κ r)*
        (dipoleFactor ζ s*v y) - leading n*ζ*r^2*s/2*u y -
        (Z/r+ζ/s)*(correction n ζ r s*u y) := by
  have sx := contDiffAt_norm (n := 2) ℝ hx
  have sy := contDiffAt_norm (n := 2) ℝ hy
  let f := fun z : Space n => radialFactor n Z κ ‖z‖
  let d := fun z : Space 3 => dipoleFactor ζ ‖z‖*v z
  let cx := fun z : Space n => correction n ζ ‖z‖ ‖y‖*u y
  let cy := fun z : Space 3 => correction n ζ ‖x‖ ‖z‖*u z
  have sf : ContDiffAt ℝ 2 f x := by dsimp [f,radialFactor]; fun_prop
  have sd : ContDiffAt ℝ 2 d y := by dsimp [d,dipoleFactor]; fun_prop
  have scx : ContDiffAt ℝ 2 cx x := by dsimp [cx,correction]; fun_prop
  have scy : ContDiffAt ℝ 2 cy y := by dsimp [cy,correction]; fun_prop
  have eqx : (fun z : Space n => subtraction Z κ ζ v u z y) = comb (d y) f 1 cx := by
    funext z; dsimp [subtraction,comb,d,f,cx]; ring
  have eqy : subtraction Z κ ζ v u x = comb (f x) d 1 cy := by
    funext z; dsimp [subtraction,comb,d,f,cy]; ring
  have X := radial_coefficients n Z κ ‖x‖ (norm_ne_zero_iff.mpr hx)
  have Y := physical_dipole_eigenvalue ζ v hy
  have S := correction_laplacian hn ζ u hx hy
  dsimp only
  unfold cornerHamiltonian
  rw [eqx,eqy,comb_lap sf scx,comb_lap sd scy]
  dsimp only [d,f,cx,cy,one_mul,subtraction,comb]
  rw [radialFactor_lap Z κ hx]
  linear_combination (dipoleFactor ζ ‖y‖ * v y)*X + radialFactor n Z κ ‖x‖*Y + S

/-- Separating equation (35) leaves a quadratic exponential remainder, one first-order
exponential remainder, two regular radial terms and the explicit correction times the poles. -/
theorem corner_source_remainder {n : ℕ} (hn : 0 < n) (Z κ ζ : ℝ) (α u : Space 3 →L[ℝ] ℝ)
    {x : Space n} {y : Space 3} (hx : x ≠ 0) (hy : y ≠ 0) :
    let r := ‖x‖
    let s := ‖y‖
    let v := α y-u y
    let e := dipoleFactor ζ s
    cornerHamiltonian Z ζ (subtraction Z κ ζ (α-u) u) x y -
      (-leading n*r^2*v + leading n*κ*r^3*v + leading n*ζ*r^2*s*(α y/2-u y)) =
      -leading n*r^2*(e-1+ζ*s/2)*v + leading n*κ*r^3*(e-1)*v -
        (Z*quintic n Z κ*r^4+ζ^2/8*radialFactor n Z κ r)*e*v -
        (Z/r+ζ/s)*(correction n ζ r s*u y) := by
  dsimp only
  rw [corner_source_identity hn Z κ ζ (α-u) u hx hy]
  simp only [sub_apply]
  ring

end ThermalCrystals.Ground.FactorizedCorner
