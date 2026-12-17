import ThermalCrystals.Ground.LocalGateSupport

/-! The wave test uses the sharp 16s/ℓ mask and joint energy below 8K².
These give the plateau for the tightened cutoff with smooth scale 8s/ℓ. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace ThermalCrystals.Ground.LocalGate
open PhysicalBoundary GateKinetic
variable {S : Lattice} {n l : ℕ} {s K : ℝ} {X Y : Cell}

abbrev physical (X Y : Cell) (s : ℝ) (l : ℕ) (K : ℝ) (f : Fin 2 → Rep n) : Rep n :=
  tighten (twoHoleSmoothRep n X Y ((32*s/(l:ℝ))/4) * normingFieldGate f (3*K))

theorem test_one (hl : 1 ≤ l) (hs : 0 < s) (hK : 0 < K)
    (f : Fin 2 → Rep n) (p : ColumnIndex' n)
    (sharp : twoHoleSymbol X Y (16*s/(l:ℝ)) n p = 1)
    (joint : normingJointSquare f p.2.2.2 < 8*K^2) :
    physical X Y s l K f p.2.2.2 = 1 := by
  have lp : (0:ℝ) < l := Nat.cast_pos.mpr (by omega)
  apply one
  change twoHoleSmooth X Y ((32*s/(l:ℝ))/4) n p *
    upperCountGate ((3*K)^2) (normingJointSquare f p.2.2.2) = 1
  have mem : twoHoleSymbol X Y (2*((32*s/(l:ℝ))/4)) n p = 1 := by
    rw [show 2*((32*s/(l:ℝ))/4) = 16*s/(l:ℝ) by ring]
    exact sharp
  rw [twoHoleSmooth_eq_one (by positivity) mem,upperCountGate_one (by positivity)
    (by nlinarith only [joint,sq_nonneg K]),one_mul]

/-- The last argument is obtained directly by filtering on PhysicalNormingTest.support.
Both vectors are fixed, so every pointwise Taylor multiple of either is fixed too. -/
theorem fix_tests (hl : 1 ≤ l) (hs : 0 < s) (hK : 0 < K) (f : Fin 2 → Rep n)
    (u v : ColumnSpace' S n)
    (h : ∀ᵐ p ∂columnMeasure' S n, u p ≠ 0 ∨ v p ≠ 0 →
      twoHoleSymbol X Y (16*s/(l:ℝ)) n p = 1 ∧ normingJointSquare f p.2.2.2 < 8*K^2) :
    twoHoleColumnMult S (physical X Y s l K f) u = u ∧
    twoHoleColumnMult S (physical X Y s l K f) v = v := by
  have keep (w : ColumnSpace' S n) (hw : ∀ p, w p ≠ 0 → u p ≠ 0 ∨ v p ≠ 0) :
      twoHoleColumnMult S (physical X Y s l K f) w = w := by
    apply Lp.ext
    filter_upwards [twoHoleColumnMult_ae (physical X Y s l K f) w,h] with p hp he
    rw [hp]
    by_cases hz : w p = 0
    · rw [hz,mul_zero]
    obtain ⟨a,b⟩ := he (hw p hz)
    rw [test_one hl hs hK f p a b,Complex.ofReal_one,one_mul]
  exact ⟨keep u (fun _ => Or.inl),keep v (fun _ => Or.inr)⟩

end ThermalCrystals.Ground.LocalGate
