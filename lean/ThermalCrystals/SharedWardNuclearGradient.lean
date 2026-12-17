import ThermalCrystals.QuotientDensityGradient

/-! Strong three-halves control of the part of the nuclear Ward force in
which the derivative falls on the measured primitive density. -/

noncomputable section
open MeasureTheory Complex
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary

private instance : ENNReal.HolderTriple 2 6 (ENNReal.ofReal (3/2:ℝ)) := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_inv]

/-- The same density and physical momentum derivative appear in the
sign-sensitive nuclear integration by parts. All norms use normalized Haar
measure on the primitive cell. -/
theorem nuclear_density_gradient_bound (L : Lattice) :
    ∃ A : ℝ, ∀ {V d g : Cell → ℝ} (hV : MemLp V 2 μcell) (hd : MemLp d 2 μcell)
      (hg : MemLp g 2 μcell) (lap : IsLaplacian L d g) (j : Fin 3),
      let D := Quotient.covGrad L 0 (Quotient.memH1_of_isLaplacian_L2 L lap hd hg) j
      let F (x : Cell) := (V x:ℂ)*D x
      MemLp F (ENNReal.ofReal (3/2)) μcell ∧ lpNorm F (ENNReal.ofReal (3/2)) μcell ≤
        lpNorm V 2 μcell * (A*(lpNorm d 2 μcell + lpNorm g 2 μcell)) := by
  obtain ⟨C,_,grad⟩ := Quotient.density_gradient_L6
  refine ⟨C*Real.sqrt (Quotient.densityGradFactor L),?_⟩
  intro V d g hV hd hg lap j D F
  obtain ⟨_,h6,bd⟩ := grad L d g lap hd hg j
  have h := eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=6) (r:=ENNReal.ofReal (3/2))
    hV.aestronglyMeasurable h6.aestronglyMeasurable
  have le : eLpNorm F (ENNReal.ofReal (3/2)) μcell ≤ eLpNorm V 2 μcell * eLpNorm D 6 μcell := by
    change eLpNorm (fun x => (V x) • D x) _ μcell ≤ _ at h
    simpa only [F,Complex.real_smul] using h
  have fin := ENNReal.mul_ne_top hV.ne h6.ne
  refine ⟨hV.ofReal.fun_mul (r:=ENNReal.ofReal (3/2)) h6,?_⟩
  have nr := ENNReal.toReal_mono fin le
  rw [ENNReal.toReal_mul] at nr
  exact nr.trans (mul_le_mul_of_nonneg_left bd lpNorm_nonneg)

end ThermalCrystals.PhysicalBoundary
