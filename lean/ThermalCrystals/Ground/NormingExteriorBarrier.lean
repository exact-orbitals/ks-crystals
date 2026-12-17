import ThermalCrystals.Ground.NormingFrozenPropagation
import ThermalCrystals.Ground.GenericTwoTagExteriorEnergy

/-! # A smooth configuration barrier between the two physical exterior cutoffs -/

noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic

variable {n : ℕ} {S : Lattice}

/-- Turn a smooth gate, equal to one on its source and zero on its receiver, into
the barrier required by weighted resolvent propagation. -/
def normingGateBarrier (g : Rep n) (d : ℝ) : Rep n :=
  ⟨fun q => d * (1 - g q),continuous_const.mul (continuous_const.sub g.continuous)⟩

def normingGateBarrierDerivatives {g : Rep n} (G : FirstDerivatives S g) (d : ℝ) :
    FirstDerivatives S (normingGateBarrier g d) where
  d i j := ⟨fun q => -d * G.d i j q,continuous_const.mul (G.d i j).continuous⟩
  first i j q t := by
    have h := ((hasDerivAt_const t (1:ℝ)).sub (G.first i j q t)).const_mul d
    convert h using 1 <;> first | rfl | simp [zero_sub,neg_mul]

theorem normingGateBarrier_cost {g : Rep n} (G : FirstDerivatives S g) (d : ℝ) (q : SectorConfig n) :
    ∑ i, ∑ j, ((normingGateBarrierDerivatives G d).d i j q)^2 = d^2 * ∑ i, ∑ j, (G.d i j q)^2 := by
  change (∑ i, ∑ j, (-d * G.d i j q)^2) = _
  simp only [mul_pow,neg_sq,Finset.mul_sum]

/-- At physical radius a the plateau width is independent of the supercell size
and spectator number. The smooth product over spectators also works for n=0. -/
theorem norming_exterior_barrier (Λ : Lattice) (a : ℝ) (ha : 0 < a) :
    ∃ d > (0:ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (n : ℕ) (c R : Cell),
      ∃ (φ : Rep n) (D : FirstDerivatives (Λ.supercell l hl) φ),
        (∀ π : Equiv.Perm (Fin n), ∀ q, φ (q ∘ π) = φ q) ∧
        (∀ q, ∑ i, ∑ j, (D.d i j q)^2 ≤ 1) ∧
        (∀ p : ColumnIndex' n, twoHoleSymbol c R (2*(a/(l:ℝ))) n p = 1 → φ p.2.2.2 = 0) ∧
        (∀ p : ColumnIndex' n, twoHoleSymbol c R (a/(l:ℝ)) n p = 0 → φ p.2.2.2 = d) ∧
        (∀ q, 0 ≤ φ q) := by
  obtain ⟨K,hK,cost⟩ := twoHoleSmoothFirstDerivatives_bound
  let C := K * ‖toCoordCLM Λ‖^2 / a^2
  have pos : 0 ≤ C := by dsimp [C]; positivity
  let d := (1+C)⁻¹
  have hd : 0 < d := inv_pos.mpr (by linarith)
  have small : d^2*C ≤ 1 := by
    change (1+C)⁻¹^2*C ≤ 1
    rw [inv_pow,← div_eq_inv_mul]
    apply (div_le_one (by positivity)).mpr
    nlinarith only [pos,sq_nonneg C]
  refine ⟨d,hd,?_⟩
  intro l hl n c R
  have lp : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  let δ := a/(l:ℝ)
  have hδ : 0 < δ := div_pos ha lp
  let g := twoHoleSmoothRep n c R δ
  let G := twoHoleSmoothFirstDerivatives (Λ.supercell l hl) n c R δ
  refine ⟨normingGateBarrier g d,normingGateBarrierDerivatives G d,?_,?_,?_,?_,?_⟩
  · intro π q
    change d * (1 - twoHoleSmoothRep n c R δ (q ∘ π)) = d * (1 - twoHoleSmoothRep n c R δ q)
    rw [twoHoleSmoothRep_perm]
  · intro q
    have hq := cost Λ l hl n c R δ hδ q
    have eq : (l:ℝ)*δ = a := mul_div_cancel₀ _ lp.ne'
    rw [eq] at hq
    rw [normingGateBarrier_cost]
    exact (mul_le_mul_of_nonneg_left hq (sq_nonneg d)).trans small
  · intro p hp
    change d*(1-twoHoleSmooth c R δ n p) = 0
    rw [twoHoleSmooth_eq_one hδ hp,sub_self,mul_zero]
  · intro p hp
    change d*(1-twoHoleSmooth c R δ n p) = d
    rw [twoHoleSmooth_eq_zero hδ hp,sub_zero,mul_one]
  · intro q
    change 0 ≤ d*(1-twoHoleSmooth c R δ n (0,0,0,q))
    exact mul_nonneg hd.le (sub_nonneg.mpr (twoHoleSmooth_le_one _ _ _ _ _))

end ThermalCrystals.Ground
