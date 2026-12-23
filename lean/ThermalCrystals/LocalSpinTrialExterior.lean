module

public import ThermalCrystals.LocalSymmetricSpinTrial
public import ThermalCrystals.GibbsLocalSpinRegion

/-! Replacing the inside electrons by a normalized determinant does not change the reduced density
matrix of the outside electrons. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped ComplexConjugate
namespace ThermalCrystals.Interacting
variable {N n m : ℕ}

/-- The symmetric spin function is normalized, so the squared norm of the trial function is that
of its spatial part. -/
theorem fixedSpinTrial_mass (S : Lattice) (old : Fin n → Fin 2) (f : (Fin n → Cell) → ℝ) :
    (∫ z, (fixedSpinTrial old f z)^2 ∂fermionConfigMeasure S n) =
      ∫ x, (f x)^2 ∂Measure.pi (fun _ : Fin n => cellMeasure S) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Cell (Fin 2) (Fin n)
  let μ := Measure.pi (fun _ : Fin n => cellMeasure S)
  have count : Measure.pi (fun _ : Fin n => (Measure.count : Measure (Fin 2))) = Measure.count :=
    Measure.ext_of_singleton fun _ => by simp
  have mp : MeasurePreserving e (fermionConfigMeasure S n) (μ.prod Measure.count) := by
    rw [← count]
    exact measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  rw [← mp.symm.integral_comp' (fun z => (fixedSpinTrial old f z)^2)]
  change (∫ v : (Fin n → Cell) × (Fin n → Fin 2), (symmetricSpin old v.2 * f v.1)^2 ∂μ.prod Measure.count) = _
  simp_rw [mul_pow,mul_comm ((symmetricSpin old _)^2)]
  rw [integral_prod_mul (fun x => (f x)^2) (fun s => (symmetricSpin old s)^2),
    integral_count,symmetricSpin_normalized,mul_one]

/-- Integrating the product of the determinant and `v(y, ·)` over the inside electrons leaves the
kernel of `v(y, ·)` in the outside variables. -/
theorem fixedSpinSlater_exterior (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (v : SpaceSpinL2 S N) (y : SectorConfig n) (b b' : SectorConfig m) (u : Fin n → Cell → ℝ)
    (hu : ∀ i, MemLp (u i) 2 (cellMeasure S))
    (orth : ∀ i j, (∫ θ, u i θ * u j θ ∂cellMeasure S) = if i=j then 1 else 0) :
    let ψ := fun z => (fixedSpinTrial (fun i => (y i).2) (boxSlater u) z : ℂ)
    (∫ z, conj (ψ z * chamberColumn S e U v y b) * (ψ z * chamberColumn S e U v y b')
      ∂fermionConfigMeasure S n) = conj (chamberColumn S e U v y b) * chamberColumn S e U v y b' := by
  intro ψ
  let f := fixedSpinTrial (fun i => (y i).2) (boxSlater u)
  have mass := (fixedSpinTrial_mass S (fun i => (y i).2) (boxSlater u)).trans
    (boxSlater_normalized (cellMeasure S) u hu orth)
  have point z : conj (ψ z * chamberColumn S e U v y b) * (ψ z * chamberColumn S e U v y b') =
      ((f z ^ 2 : ℝ):ℂ) * (conj (chamberColumn S e U v y b) * chamberColumn S e U v y b') := by
    change conj ((f z:ℂ)*_) * ((f z:ℂ)*_) = _
    rw [map_mul,Complex.conj_ofReal,Complex.ofReal_pow]; ring
  simp_rw [point]
  rw [integral_mul_const,integral_complex_ofReal,mass,Complex.ofReal_one,one_mul]

end ThermalCrystals.Interacting
