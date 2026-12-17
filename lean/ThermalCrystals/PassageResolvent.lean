import ThermalCrystals.PassageShift
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! Shifted spectral resolvents of the *actual* weak fibre eigenbases.
Finite eigensums satisfy the shifted weak equations on every form-domain test.
This permits comparison across two distinct bases before passing to their L² limits. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder

namespace ThermalCrystals.Passage
open Uniqueness

local notation "H" => Lp ℂ 2 μcell

/-- A real bounded spectral multiplier in a specified complete Hilbert basis. -/
def basisMultiplier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (b : HilbertBasis ℕ ℂ V) (m : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hm : ∀ i, |m i| ≤ K) :
    V →L[ℂ] V :=
  let T (i : ℕ) : ℂ →L[ℂ] ℂ := (m i : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hb (i : ℕ) : ‖T i‖ ≤ K := by simpa [T, norm_smul, Real.norm_eq_abs] using hm i
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.mapCLM 2 T hK hb).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem basisMultiplier_coeff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (b : HilbertBasis ℕ ℂ V) (m : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hm : ∀ i, |m i| ≤ K)
    (x : V) (i : ℕ) : b.repr (basisMultiplier b m hK hm x) i = (m i : ℂ)*b.repr x i := by
  simp [basisMultiplier, smul_eq_mul]

theorem basisMultiplier_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (b : HilbertBasis ℕ ℂ V) (m : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hm : ∀ i, |m i| ≤ K)
    (j : ℕ) : basisMultiplier b m hK hm (b j) = (m j : ℂ) • b j := by
  classical
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [basisMultiplier_coeff, map_smul]
  simp only [HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst i; rfl
  · simp [lp.single_apply, Ne.symm h]

theorem basisMultiplier_norm_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (b : HilbertBasis ℕ ℂ V) (m : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hm : ∀ i, |m i| ≤ K) :
    ‖basisMultiplier b m hK hm‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  rw [← b.repr.norm_map (basisMultiplier b m hK hm x), ← b.repr.norm_map x]
  have hscale : ‖(K : ℂ) • b.repr x‖ = K * ‖b.repr x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hK]
  rw [← hscale]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  change ‖b.repr (basisMultiplier b m hK hm x) i‖ ≤ ‖(K : ℂ)*b.repr x i‖
  rw [basisMultiplier_coeff,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)

private theorem inverse_bound {x : ℝ} (hx : 1 ≤ x) : |x⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ hx

/-- Shifted resolvent in the exact eigenbasis on the physical cell's L² space. -/
def spectralResolvent {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hgap : ∀ i, 1 ≤ E.ε i + S) : H →L[ℂ] H :=
  basisMultiplier (hilbertBasis E) (fun i => (E.ε i + S)⁻¹) zero_le_one (fun i => inverse_bound (hgap i))

theorem spectralResolvent_coeff {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hgap : ∀ i, 1 ≤ E.ε i + S) (x : H) (i : ℕ) :
    (hilbertBasis E).repr (spectralResolvent E S hgap x) i =
      (((E.ε i + S)⁻¹ : ℝ) : ℂ) * (hilbertBasis E).repr x i :=
  basisMultiplier_coeff _ _ _ _ _ _

theorem spectralResolvent_basis {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hgap : ∀ i, 1 ≤ E.ε i + S) (j : ℕ) :
    spectralResolvent E S hgap (hilbertBasis E j) =
      (((E.ε j + S)⁻¹ : ℝ) : ℂ) • hilbertBasis E j :=
  basisMultiplier_basis _ _ _ _ _

/-- The common shift gives the required gap in every original eigenbasis,
with no spectral reordering and no extra gap hypothesis. -/
theorem shifted_gap {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {a S : ℝ} (ha : 0 ≤ a)
    (hcoerc : ∀ f : Cell → ℂ, MemH1 f → a * cellEnergy f + (inner2 f f).re ≤
      (form L v κ f f).re + S*(inner2 f f).re) (i : ℕ) : 1 ≤ E.ε i + S := by
  have h := hcoerc _ (E.eigen i).1.1
  rw [(E.eigen i).2 _ (E.eigen i).1,E.orthonormal i i,ite_eq_left rfl,mul_one,
    Complex.one_re,Complex.ofReal_re,mul_one] at h
  have hw : 0 ≤ cellEnergy (E.φ i) := tsum_nonneg fun _ => by positivity
  linarith [mul_nonneg ha hw]

/-- Every shifted spectral resolvent is a contraction. -/
theorem spectralResolvent_norm_le {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hgap : ∀ i, 1 ≤ E.ε i + S) :
    ‖spectralResolvent E S hgap‖ ≤ 1 :=
  basisMultiplier_norm_le _ _ _ _

theorem spectralResolvent_isSelfAdjoint {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hgap : ∀ i, 1 ≤ E.ε i + S) :
    IsSelfAdjoint (spectralResolvent E S hgap) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (spectralResolvent E S hgap x) y = inner ℂ x (spectralResolvent E S hgap y)
  rw [← (hilbertBasis E).repr.inner_map_map (spectralResolvent E S hgap x) y,
    ← (hilbertBasis E).repr.inner_map_map x (spectralResolvent E S hgap y),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [spectralResolvent_coeff, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem spectralResolvent_isPositive {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hgap : ∀ i, 1 ≤ E.ε i + S) :
    (spectralResolvent E S hgap).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨spectralResolvent_isSelfAdjoint _ _ _,fun x => ?_⟩
  rw [← (hilbertBasis E).repr.inner_map_map (spectralResolvent E S hgap x) x,
    lp.inner_eq_tsum]
  let b := hilbertBasis E
  have he (i : ℕ) : inner ℂ ((b.repr (spectralResolvent E S hgap x)) i) ((b.repr x) i) =
      (((E.ε i + S)⁻¹ * ‖b.repr x i‖^2 : ℝ) : ℂ) := by
    dsimp only [b]
    rw [spectralResolvent_coeff, RCLike.inner_apply]
    simp only [map_mul,Complex.conj_ofReal, Complex.ofReal_mul,Complex.ofReal_pow]
    rw [← Complex.conj_mul']
    ring
  change 0 ≤ ∑' i, inner ℂ ((b.repr (spectralResolvent E S hgap x)) i) ((b.repr x) i)
  simp_rw [he]
  rw [← Complex.ofReal_tsum]
  exact_mod_cast (tsum_nonneg fun i => mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (hgap i))) (sq_nonneg ‖b.repr x i‖))

end ThermalCrystals.Passage
