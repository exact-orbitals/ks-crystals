import ThermalCrystals.Uniqueness.Forms
import ThermalCrystals.ProbeFree
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness

theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Cell → ℂ)
    (hf : ∀ i ∈ s, MemH1 (f i)) (n : Fin 3 → ℤ) :
    coeff (fun θ => ∑ i ∈ s, f i θ) n = ∑ i ∈ s, coeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff]
  | @insert i s his ih =>
    have hi := hf i (Finset.mem_insert_self i s)
    have hs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have he : (fun θ => ∑ j ∈ insert i s, f j θ) = f i + fun θ => ∑ j ∈ s, f j θ := by
      funext θ
      simp only [Finset.sum_insert his, Pi.add_apply]
    rw [he, coeff_add hi.1 (memH1_finset_sum s f hs).1, ih hs, Finset.sum_insert his]

theorem memH1_fourier_sum (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) :
    MemH1 (fun θ => ∑ n ∈ s, a n * UnitAddTorus.mFourier n θ) := by
  apply memH1_finset_sum
  intro n hn
  exact memH1_smul (memH1_mFourier n) (a n)

theorem coeff_fourier_sum (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ)
    (k : Fin 3 → ℤ) :
    coeff (fun θ => ∑ n ∈ s, a n * UnitAddTorus.mFourier n θ) k = if k ∈ s then a k else 0 := by
  classical
  rw [coeff_finset_sum s (fun n θ => a n * UnitAddTorus.mFourier n θ)
    (fun n _ => memH1_smul (memH1_mFourier n) (a n)) k]
  calc
    _ = ∑ n ∈ s, a n * (if k = n then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      change coeff (a n • (fun θ => UnitAddTorus.mFourier n θ)) k = _
      rw [coeff_smul (memH1_mFourier n).1, coeff_mFourier]
    _ = _ := by simp [mul_ite]

/-- Finite Fourier Parseval with actual single-cell norm integrals. -/
theorem integral_norm_fourier_sum (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) :
    (∫ θ, ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n θ‖ ^ 2 ∂μcell) = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  have hp := parseval (memH1_fourier_sum s a).1
  calc
    _ = ∑' k, ‖coeff (fun θ => ∑ n ∈ s, a n * UnitAddTorus.mFourier n θ) k‖ ^ 2 := hp.tsum_eq.symm
    _ = ∑ k ∈ s, ‖coeff (fun θ => ∑ n ∈ s, a n * UnitAddTorus.mFourier n θ) k‖ ^ 2 :=
      tsum_eq_sum fun k hk => by rw [coeff_fourier_sum, ite_eq_right hk]; simp
    _ = _ := Finset.sum_congr rfl fun k hk => by rw [coeff_fourier_sum, ite_eq_left hk]

/-- The finite physical gradient has exactly the existing kinetic-symbol
energy. This checks the half-gradient and momentum normalizations together. -/
theorem half_gradient_fourier_sum (L : Lattice) (s : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → ℂ) :
    (1/2 : ℝ) * (∑ j : Fin 3, (∫ θ,
      ‖∑ n ∈ s, (a n * (Complex.I * (L.momentum 0 n j : ℂ))) * UnitAddTorus.mFourier n θ‖ ^ 2 ∂μcell)) =
      ∑ n ∈ s, L.kin 0 n * ‖a n‖ ^ 2 := by
  simp_rw [integral_norm_fourier_sum, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_mul, mul_pow, sq_abs]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  unfold Lattice.kin
  rw [← Finset.mul_sum]
  ring
end ThermalCrystals.Uniqueness
