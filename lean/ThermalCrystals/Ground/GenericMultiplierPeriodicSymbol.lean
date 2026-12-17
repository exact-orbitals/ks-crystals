import ThermalCrystals.Ground.GenericTwoTagExteriorMask

/-! # Cartesian derivatives of periodic spectator symbols -/

noncomputable section
open Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private greenProjection_openQuotient greenProjection_add greenProjection_zero from ThermalCrystals.GreenLocalRepresentative

namespace SpectatorSymbol
variable {S : Lattice} {n : ℕ}
private def proj (S : Lattice) (x : Fin n → Phys) : Fin n → Cell := fun k => greenProjection S (x k)
private theorem quotient (S : Lattice) (n : ℕ) : IsOpenQuotientMap (proj (n:=n) S) :=
  IsOpenQuotientMap.piMap fun _ => greenProjection_openQuotient S

/-- Pull a scalar spectator symbol back to ordinary physical coordinates in every slot. -/
def lift (S : Lattice) (f : (Fin n → Cell) → ℝ) (x : Fin n → Phys) : ℝ := f (proj S x)

private def dir (i : Fin n) (j : Fin 3) : Fin n → Phys := Pi.single i (EuclideanSpace.single j 1)
private def shift (S : Lattice) (i : Fin n) (j : Fin 3) (y : Fin n → Cell) (s : ℝ) : Fin n → Cell :=
  fun k => greenProjection S (s • dir i j k) + y k
private def slope (S : Lattice) (f : (Fin n → Cell) → ℝ) (i : Fin n) (j : Fin 3) (y : Fin n → Cell) :=
  deriv (fun s => f (shift S i j y s)) 0

private theorem shift_proj (S : Lattice) (i : Fin n) (j : Fin 3) (x : Fin n → Phys) (t : ℝ) :
    shift S i j (proj S x) t = proj S (t • dir i j + x) :=
  funext fun _ => (greenProjection_add S _ _).symm

private theorem shift_deriv {f : (Fin n → Cell) → ℝ} (h : ContDiff ℝ 1 (lift S f))
    (i : Fin n) (j : Fin 3) (x : Fin n → Phys) (t : ℝ) :
    HasDerivAt (fun s => f (shift S i j (proj S x) s))
      (fderiv ℝ (lift S f) (t • dir i j + x) (dir i j)) t := by
  simp_rw [shift_proj]
  exact (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (by
    simpa using ((hasDerivAt_id t).smul_const (dir i j)).add_const x)

private theorem slope_proj {f : (Fin n → Cell) → ℝ} (h : ContDiff ℝ 1 (lift S f))
    (i : Fin n) (j : Fin 3) (x : Fin n → Phys) :
    slope S f i j (proj S x) = fderiv ℝ (lift S f) x (dir i j) := by
  simpa only [slope,zero_smul,zero_add] using (shift_deriv h i j x 0).deriv

private theorem slope_cont {f : (Fin n → Cell) → ℝ} (h : ContDiff ℝ 1 (lift S f))
    (i : Fin n) (j : Fin 3) : Continuous (slope S f i j) := by
  apply (quotient S n).isQuotientMap.continuous_iff.mpr
  change Continuous (fun x => slope S f i j (proj S x))
  simp_rw [slope_proj h]
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A spin-independent scalar on the spectator torus with a C¹ physical lift. -/
def rep (S : Lattice) (f : (Fin n → Cell) → ℝ) (h : ContDiff ℝ 1 (lift S f)) : Rep n :=
  ⟨fun q => f (fun k => (q k).1), ((quotient S n).isQuotientMap.continuous_iff.mpr h.continuous).comp
    (continuous_pi fun k => continuous_fst.comp (continuous_apply k))⟩

private theorem shift_sector (S : Lattice) (i : Fin n) (j : Fin 3) (q : SectorConfig n) (t : ℝ) :
    (fun k => (sectorDisplace S (sectorAxis i j t) q k).1) = shift S i j (fun k => (q k).1) t := by
  funext k
  by_cases e : k=i
  · subst k
    simp only [sectorDisplace,sectorAxis,dir,shift,Pi.single_eq_same]
    rfl
  · simp only [sectorDisplace,sectorAxis,dir,shift,Pi.single_eq_of_ne e,smul_zero]
    rfl

/-- The periodic first derivatives follow from the lift through every torus seam. -/
def first {f : (Fin n → Cell) → ℝ} (h : ContDiff ℝ 1 (lift S f)) : FirstDerivatives S (rep S f h) where
  d i j := ⟨fun q => slope S f i j (fun k => (q k).1), (slope_cont h i j).comp
    (continuous_pi fun k => continuous_fst.comp (continuous_apply k))⟩
  first i j q t := by
    obtain ⟨x,hx⟩ := (quotient S n).surjective (fun k => (q k).1)
    change HasDerivAt (fun s => f (fun k => (sectorDisplace S (sectorAxis i j s) q k).1))
      (slope S f i j (fun k => (sectorDisplace S (sectorAxis i j t) q k).1)) t
    simp_rw [shift_sector,←hx]
    rw [shift_proj,slope_proj h]
    exact shift_deriv h i j x t

/-- Read an actual gate derivative using the original one-particle Cartesian derivative. -/
theorem first_eq_slot {f : (Fin n → Cell) → ℝ} (h : ContDiff ℝ 1 (lift S f)) (i : Fin n) (j : Fin 3)
    (q : SectorConfig n) (x : Fin n → Phys) (hx : ∀ k, greenProjection S (x k)=(q k).1) :
    (first h).d i j q = fderiv ℝ (fun y => lift S f (Function.update x i y)) (x i)
      (EuclideanSpace.single j 1) := by
  change slope S f i j (fun k => (q k).1) = _
  rw [←show proj S x = fun k => (q k).1 from funext hx,slope_proj h]
  change _ = fderiv ℝ (lift S f ∘ Function.update x i) (x i) _
  rw [fderiv_comp _ (h.differentiable (by simp) _) (hasFDerivAt_update x (x i)).differentiableAt,
    Function.update_eq_self,fderiv_update,ContinuousLinearMap.comp_apply]
  congr 1
  funext k
  by_cases e : k=i
  · subst k; simp [dir]
  · simp [dir,Pi.single_eq_of_ne e]

/-- The sum of squares of the three native displacement derivatives in each slot
is bounded by three times the sum of the squared Cartesian operator norms. -/
theorem first_sq_le {f : (Fin n → Cell) → ℝ} (h : ContDiff ℝ 1 (lift S f))
    (q : SectorConfig n) (x : Fin n → Phys) (hx : ∀ k, greenProjection S (x k)=(q k).1) :
    (∑ i, ∑ j, ((first h).d i j q)^2) ≤
      3*∑ i, ‖fderiv ℝ (fun y => lift S f (Function.update x i y)) (x i)‖^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let A := fderiv ℝ (fun y => lift S f (Function.update x i y)) (x i)
  calc
    _ ≤ ∑ _j : Fin 3, ‖A‖^2 := Finset.sum_le_sum fun j _ => by
      rw [first_eq_slot h i j q x hx]
      have le := A.le_opNorm (EuclideanSpace.single j 1)
      simp only [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] at le
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) le 2)
    _ = _ := by simp [A,nsmul_eq_mul]

end SpectatorSymbol
end ThermalCrystals.Ground
