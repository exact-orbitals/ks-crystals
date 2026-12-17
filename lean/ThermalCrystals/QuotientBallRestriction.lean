import ThermalCrystals.InteriorLocalEnergy

/-! Localization of the physical-ball weak derivative and energy estimates. -/
noncomputable section
open MeasureTheory Filter Metric Set InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff
namespace ThermalCrystals.Interior
open CoulombSystems

theorem weak_partial_restrict {U : Phys → ℝ} {D : Phys → ℝ} {i : Fin 3}
    {s t : Set Phys} (h : HasWeakPartialOn U D t i) (hst : s ⊆ t) : HasWeakPartialOn U D s i :=
  ⟨h.1.mono_measure (Measure.restrict_mono_set _ hst),
   h.2.1.mono_measure (Measure.restrict_mono_set _ hst),
   fun φ hsm hc hs => h.2.2 φ hsm hc (hs.trans hst)⟩

/-- Both the level and the vector field can be zero-extended from a smaller ball.
Their changed values outside it do not meet the test or its gradient. -/
theorem ballLevelEnergy_restrict {c₁ c₂ : Phys} {r₁ r₂ ell Λ K : ℝ} {U : Phys → ℝ}
    {D : Fin 3 → Phys → ℝ} (h : BallLevelEnergy c₂ r₂ U D ell Λ K)
    (hs : ball c₁ r₁ ⊆ ball c₂ r₂) : BallLevelEnergy c₁ r₁ U D ell Λ K := by
  classical
  intro k q hq
  let s := ball c₁ r₁
  let t := ball c₂ r₂
  let w := fun (b : Set Phys) => b.indicator (fun x => U x-k)
  let G := fun (b : Set Phys) => derivativeField (fun i => b.indicator (D i))
  let lhs := fun (b : Set Phys) x => if 0 < w b x then q x^2*‖G b x‖^2 else 0
  let rhs := fun (b : Set Phys) x => (max (w b x) 0)^2*‖gradient q x‖^2
  let src := fun (b : Set Phys) x => q x^2*max (w b x) 0
  have eqs x : lhs s x = lhs t x ∧ rhs s x = rhs t x ∧ src s x = src t x := by
    by_cases hx : x ∈ s
    · have hx' : x ∈ t := hs hx
      have hd : G s x = G t x := by
        simp [G,derivativeField,hx,hx']
      simp [lhs,rhs,src,w,hx,hx',hd]
    · have hx' : x ∉ tsupport q := fun hy => hx (hq.2.2 hy)
      have hv := image_eq_zero_of_notMem_tsupport hx'
      have hd : gradient q x = 0 := by simp [gradient,fderiv_of_notMem_tsupport ℝ hx']
      simp [lhs,rhs,src,hv,hd]
  have H := h k q ⟨hq.1,hq.2.1,hq.2.2.trans hs⟩
  change ell*(∫ x, lhs t x) ≤ 4*Λ*(∫ x, rhs t x) + 2*K*∫ x, src t x at H
  change ell*(∫ x, lhs s x) ≤ 4*Λ*(∫ x, rhs s x) + 2*K*∫ x, src s x
  rwa [show lhs s = lhs t by funext x; exact (eqs x).1,
       show rhs s = rhs t by funext x; exact (eqs x).2.1,
       show src s = src t by funext x; exact (eqs x).2.2]

end ThermalCrystals.Interior
