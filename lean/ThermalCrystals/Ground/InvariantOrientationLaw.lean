module

public import ThermalCrystals.Ground.OrientationMean

/-! # Regular points and invariant orientation laws -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground.Transport
open Interacting

/-- A right-invariant probability measure on a group that acts transitively on each sphere is an
orientation law. -/
theorem orientationLaw_of_rightInvariant {A : Type*} [Group A] [MeasurableSpace A]
    [MeasurableMul A] (μ : Measure A) [μ.IsMulRightInvariant]
    (Ω : A → Phys ≃ₗᵢ[ℝ] Phys)
    (hm : Measurable (fun p : A × Phys => Ω p.1 p.2))
    (hmul : ∀ g h v, Ω (g * h) v = Ω g (Ω h v))
    (htrans : ∀ v w : Phys, ‖v‖ = ‖w‖ → ∃ g, Ω g v = w) :
    OrientationLaw μ Ω := by
  refine ⟨hm, fun v w h => ?_⟩
  obtain ⟨g, hg⟩ := htrans v w h
  refine ⟨MeasurableEquiv.mulRight g, measurePreserving_mul_right μ g, fun a => ?_⟩
  change Ω (a * g) v = Ω a w
  rw [hmul, hg]

private theorem ae_avoid_translates (S : Lattice) (R : Cell) (s : ℝ) :
    ∀ᵐ x ∂(volume : Measure Phys), ∀ y, reducePosition S y = reducePosition S x - R → ‖y‖ ≠ s := by
  let p := chartPoint S 0 R
  have hp : greenProjection S p = R := reducePosition_chartPoint S 0 R
  have hall : ∀ᵐ x ∂(volume : Measure Phys), ∀ m : Fin 3 → ℤ,
      x ∉ sphere (p + greenLatticeVector S m) s :=
    ae_all_iff.mpr fun m => measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere volume (p + greenLatticeVector S m) s)
  filter_upwards [hall] with x hx
  intro y hy hy'
  change greenProjection S y = greenProjection S x - R at hy
  have he : greenProjection S (x - p - y) = 0 := by
    rw [greenProjection_sub, greenProjection_sub, hp, hy, sub_self]
  obtain ⟨m, hm⟩ := (greenProjection_eq_zero_iff S _).mp he
  apply hx m
  rw [mem_sphere, dist_eq_norm, hm, show x - (p + (x - p - y)) = y by abel, hy']

/-- For a fixed radius, almost every point is regular as soon as the images of `c` are farther than
the radius. -/
theorem ae_isRegularPoint {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (c : Phys) (s : ℝ) :
    let S := Λ.supercell l hl
    ∀ᵐ x ∂(volume : Measure Phys),
      (∀ y, reducePosition S y = reducePosition S x - reducePosition S c → s < ‖y‖) →
        IsRegularPoint M l hl c x s := by
  let := M.fintypeSite
  let S := Λ.supercell l hl
  have hall (t : ℝ) : ∀ᵐ x ∂(volume : Measure Phys), ∀ j σ y,
      reducePosition S y = reducePosition S x - nucleusCell M l hl j σ → ‖y‖ ≠ t :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun σ =>
      ae_avoid_translates S (nucleusCell M l hl j σ) t
  filter_upwards [hall 0, hall s] with x h0 hs
  intro h
  refine ⟨fun j σ he => ?_, hs, h⟩
  exact h0 j σ 0 (by rw [reducePosition_zero, he, sub_self]) norm_zero

end ThermalCrystals.Ground.Transport
