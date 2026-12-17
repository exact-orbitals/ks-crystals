import ThermalCrystals.ContinuumTargetFourierOccupations
import ThermalCrystals.QuotientGridMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-! The three-quarter occupation moment of a centered grid, from its actual
kinetic trace. The two indices in the Hölder estimate are the spectral orbital
and the physical Fourier mode, coupled by squared Fourier coefficients. -/
open MeasureTheory Complex
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.BottomLower

local notation "Modes" => Fin 3 → ℤ

/-- Joint grid bound for the actual unsorted occupations of every finite-kinetic grid
state, including any constrained minimizer. Jensen is applied to the true cubature
weights, so the kinetic hypothesis needed downstream is only the grid average. -/
theorem grid_matrix_occupation_three_quarters (L : Lattice) {G : ℕ} (hG : 0 < G)
    (γ : ∀ j : Fin 3 → Fin G, FibreState L (gridPoint G j)) :
    (∀ j, Summable fun i => (γ j).matrix.n i ^ (3/4 : ℝ)) ∧
    ((G:ℝ)^3)⁻¹ * (∑ j, ∑' i, (γ j).matrix.n i ^ (3/4 : ℝ)) ≤
      (((G:ℝ)^3)⁻¹ * (∑ j, (γ j).matrix.trace) +
       ((G:ℝ)^3)⁻¹ * (∑ j, (γ j).matrix.kineticEnergy L (gridPoint G j) (γ j).finite_kinetic)) ^ (3/4 : ℝ)
      * (occupationFreeTail L) ^ (1/4 : ℝ) := by
  let w := ((G:ℝ)^3)⁻¹
  let x (j : Fin 3 → Fin G) := (γ j).matrix.trace +
    (γ j).matrix.kineticEnergy L (gridPoint G j) (γ j).finite_kinetic
  let D := (occupationFreeTail L) ^ (1/4 : ℝ)
  have hD : 0 ≤ D := Real.rpow_nonneg (occupationFreeTail_nonneg L) _
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : (∑ _j : Fin 3 → Fin G, w) = 1 := by
    have hG' : (G:ℝ) ≠ 0 := by positivity
    simp [w, Nat.cast_pow,hG']
  have hx (j) : 0 ≤ x j :=
    add_nonneg (tsum_nonneg (γ j).matrix.occ_nonneg) ENNReal.toReal_nonneg
  have hf (j) := fourier_occupation_three_quarters L (gridPoint_mem_BZ hG j) (γ j).matrix (γ j).finite_kinetic
  refine ⟨fun j => (hf j).1,?_⟩
  have hfj (j) : (∑' i, (γ j).matrix.n i ^ (3/4 : ℝ)) ≤ x j ^ (3/4 : ℝ) * D := by
    apply (hf j).2.trans
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hx _) _)
    apply Real.rpow_le_rpow _ (freeTail_le L (gridPoint_mem_BZ hG j)) (by norm_num)
    exact tsum_nonneg fun m => Real.rpow_nonneg (add_nonneg zero_le_one (kin_nonneg _ _ _)) _
  have hj := (Real.concaveOn_rpow (p := (3/4 : ℝ)) (by norm_num) (by norm_num)).le_map_sum
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3 → Fin G))) => hw) hw1 (fun j _ => hx j)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  calc
    _ ≤ w * (∑ j, x j ^ (3/4 : ℝ) * D) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hfj j) hw
    _ = (w * ∑ j, x j ^ (3/4 : ℝ)) * D := by rw [← Finset.sum_mul, mul_assoc]
    _ ≤ (w * ∑ j, x j) ^ (3/4 : ℝ) * D := mul_le_mul_of_nonneg_right hj hD
    _ = _ := by simp only [w,x,D,Finset.sum_add_distrib,mul_add]

/-- Equal to the given eigenbasis occupation on a finite set, zero on the
complement; no ordering of the spectral vectors is needed. -/
def cutoffFDMatrix {L : Lattice} {κ : Fin 3 → ℝ} {v : Cell → ℝ}
    (β μ : ℝ) (E : Eigenbasis L v κ) (s : Finset ℕ) : DensityMatrix where
  φ := E.φ
  n i := if i ∈ s then fd β μ (E.ε i) else 0
  memL2 := E.memL2
  orthonormal := E.orthonormal
  occ_nonneg i := by split_ifs; exacts [(fd_pos _ _ _).le,le_rfl]
  occ_le_two i := by split_ifs; exacts [(fd_lt_two _ _ _).le,by norm_num]
  trace_summable := summable_of_ne_finset_zero (s := s) (fun i hi => ite_eq_right hi)

/-- Finite truncation of the actual FD state. The orbital tests use their
own kinetic forms, so no finite-kinetic assumption is needed here. -/
theorem truncated_fd_occupation {L : Lattice} {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) {v : Cell → ℝ}
    (β μ : ℝ) (E : Eigenbasis L v κ) (s : Finset ℕ) :
    (∑ i ∈ s, fd β μ (E.ε i) ^ (3/4 : ℝ)) ≤
      ((∑ i ∈ s, fd β μ (E.ε i)) + ∑ i ∈ s, fd β μ (E.ε i) * (kinForm L κ (E.φ i) (E.φ i)).re) ^ (3/4 : ℝ)
      * (occupationFreeTail L) ^ (1/4 : ℝ) := by
  let γ := cutoffFDMatrix β μ E s
  let T (i : ℕ) := (kinForm L κ (E.φ i) (E.φ i)).re
  have hn (i : ℕ) : γ.n i = if i ∈ s then fd β μ (E.ε i) else 0 := rfl
  have hK : HasSum (fun i => γ.n i * T i) (∑ i ∈ s, fd β μ (E.ε i) * T i) := by
    have heq : (∑ i ∈ s, γ.n i * T i) = ∑ i ∈ s, fd β μ (E.ε i) * T i :=
      Finset.sum_congr rfl fun i hi => by rw [hn,ite_eq_left hi]
    rw [← heq]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [hn,hi]
  let b (p : ℕ × Modes) := γ.n p.1 * L.kin κ p.2 * ‖coeff (E.φ p.1) p.2‖^2
  have hb (p) : 0 ≤ b p := mul_nonneg (mul_nonneg (γ.occ_nonneg _) (kin_nonneg _ _ _)) (sq_nonneg _)
  have hs : HasSum b (∑ i ∈ s, fd β μ (E.ε i) * T i) := by
    apply joint_hasSum hb _ hK
    intro i
    apply ((FDSpectralTail.kinetic_fourier_hasSum L κ (E.eigen i).1.1).mul_left (γ.n i)).congr_fun
    intro m; exact mul_assoc _ _ _
  have he : γ.kineticENN L κ = ENNReal.ofReal (∑' p, b p) :=
    (ENNReal.ofReal_tsum_of_nonneg hb hs.summable).symm
  have hT : γ.FiniteKinetic L κ := he.trans_lt ENNReal.ofReal_lt_top
  have hT' : γ.kineticEnergy L κ hT = ∑ i ∈ s, fd β μ (E.ε i) * T i := by
    unfold DensityMatrix.kineticEnergy
    rw [he,ENNReal.toReal_ofReal (tsum_nonneg hb),hs.tsum_eq]
  have hm : γ.trace = ∑ i ∈ s, fd β μ (E.ε i) := by
    rw [DensityMatrix.trace,tsum_eq_sum (s := s) fun i hi => by simp [hn,hi]]
    exact Finset.sum_congr rfl fun i hi => by rw [hn,ite_eq_left hi]
  have hq : (∑' i, γ.n i ^ (3/4 : ℝ)) = ∑ i ∈ s, fd β μ (E.ε i) ^ (3/4 : ℝ) := by
    rw [tsum_eq_sum (s := s) fun i hi => by simp [hn,hi,Real.zero_rpow (by norm_num : (3/4 : ℝ) ≠ 0)]]
    exact Finset.sum_congr rfl fun i hi => by rw [hn,ite_eq_left hi]
  have hh := (fourier_occupation_three_quarters L hκ γ hT).2
  apply (hq ▸ hh).trans
  apply mul_le_mul
  · rw [hm,hT']
  · exact Real.rpow_le_rpow (tsum_nonneg fun m => Real.rpow_nonneg
      (add_nonneg zero_le_one (kin_nonneg _ _ _)) _) (freeTail_le L hκ) (by norm_num)
  · exact Real.rpow_nonneg (tsum_nonneg fun m => Real.rpow_nonneg
      (add_nonneg zero_le_one (kin_nonneg _ _ _)) _) _
  · apply Real.rpow_nonneg
    exact add_nonneg (Finset.sum_nonneg fun _ _ => (fd_pos _ _ _).le)
      (Finset.sum_nonneg fun i _ => mul_nonneg (fd_pos _ _ _).le (kinForm_self_nonneg L κ (E.eigen i).1.1).2)

end ThermalCrystals.BottomLower
