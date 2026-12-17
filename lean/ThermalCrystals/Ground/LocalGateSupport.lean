import ThermalCrystals.Ground.NormingFieldGate

/-! The terminal gate is a scalar tightening of the physical test cutoff.
On every test and image the original cutoff is one. On the active part
of the tightened gate the original cutoff is greater than one half. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.LocalGate
open PhysicalBoundary GateKinetic
variable {S : Lattice} {n : ℕ} {g : Rep n}

private def step (x : ℝ) := Real.smoothTransition (4*x-2)

private theorem smooth : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

def tighten (g : Rep n) : Rep n :=
  ⟨fun q => step (g q), smooth.continuous.comp g.continuous⟩

def tightenFirst (D : FirstDerivatives S g) : FirstDerivatives S (tighten g) where
  d i k := ⟨fun q => deriv step (g q) * D.d i k q,
    ((smooth.continuous_deriv (by simp)).comp g.continuous).mul (D.d i k).continuous⟩
  first i k q t := ((smooth.differentiable (by simp) _).hasDerivAt).comp t (D.first i k q t)

theorem range (g : Rep n) (q : SectorConfig n) : 0 ≤ tighten g q ∧ tighten g q ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem symm (h : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (π : Equiv.Perm (Fin n)) (q : SectorConfig n) : tighten g (q ∘ π) = tighten g q :=
  congrArg step (h π q)

theorem plateau {q : SectorConfig n} (h : 3/4 ≤ g q) : tighten g q = 1 := by
  change Real.smoothTransition (4*g q-2) = 1
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem one {q : SectorConfig n} (h : g q = 1) : tighten g q = 1 :=
  plateau (by rw [h]; norm_num)

theorem active {q : SectorConfig n} (h : tighten g q ≠ 0) : 1/2 < g q := by
  by_contra! small
  apply h
  change Real.smoothTransition (4*g q-2) = 0
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The product here is definitionally normingTestCutoff X Y (32*s/l) K f. -/
theorem support (X Y : Cell) (s : ℝ) (l : ℕ) (K : ℝ) (f : Fin 2 → Rep n)
    (q : SectorConfig n)
    (h : tighten (twoHoleSmoothRep n X Y ((32*s/(l:ℝ))/4) * normingFieldGate f (3*K)) q ≠ 0) :
    1/2 ≤ twoHoleSmoothRep n X Y (8*s/(l:ℝ)) q := by
  have ht := active h
  change 1/2 < twoHoleSmoothRep n X Y ((32*s/(l:ℝ))/4) q * normingFieldGate f (3*K) q at ht
  rw [show (32*s/(l:ℝ))/4 = 8*s/(l:ℝ) by ring] at ht
  have hJ : 0 ≤ twoHoleSmoothRep n X Y (8*s/(l:ℝ)) q :=
    twoHoleSmooth_nonneg X Y (8*s/(l:ℝ)) n (0,0,0,q)
  exact ht.le.trans (mul_le_of_le_one_right hJ (normingFieldGate_range f (3*K) q).2)

end ThermalCrystals.Ground.LocalGate
