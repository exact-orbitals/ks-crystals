module

public import ThermalCrystals.Ground.TwoHoleCoulombPotential
public import ThermalCrystals.Ground.SpectatorForm
public import ThermalCrystals.Ground.TwoHoleMask

/-! # The regular held two-tag form on the column space -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting

/-- Under counting measure, almost everywhere means everywhere. -/
theorem forall_of_count_ae {α : Type*} [MeasurableSpace α] {P : α → Prop}
    (h : ∀ᵐ x ∂(Measure.count : Measure α), P x) : ∀ x, P x := by
  simpa only [ae_iff, Measure.count_eq_zero_iff, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
    not_not] using h

theorem memLp_twoHoleSlice {S : Lattice} {n : ℕ} (v : ColumnSpace' S n) (k : ℕ)
    (σ τ : Fin 2) : MemLp (fun q => v (k, σ, τ, q)) 2 (fermionConfigMeasure S n) := by
  have hm : Measurable fun q : Fin n → Cell × Fin 2 => ((k,σ,τ,q) : TwoColumnIndex n) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hk := forall_of_count_ae hi.prod_right_ae k
  have hσ := forall_of_count_ae hk.prod_right_ae σ
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable v).comp_measurable hm).aestronglyMeasurable).mpr
    (forall_of_count_ae hσ.prod_right_ae τ)

/-- Spectator sector of a two-tag vector at one ensemble index and both ordered tag spins. -/
def twoHoleSlice {S : Lattice} {n : ℕ} (v : ColumnSpace' S n) (k : ℕ) (σ τ : Fin 2) :
    SpaceSpinL2 S n := (memLp_twoHoleSlice v k σ τ).toLp _

theorem twoHoleSlice_ae {S : Lattice} {n : ℕ} (v : ColumnSpace' S n) (k : ℕ) (σ τ : Fin 2) :
    ⇑(twoHoleSlice v k σ τ) =ᵐ[fermionConfigMeasure S n] fun q => v (k,σ,τ,q) :=
  (memLp_twoHoleSlice v k σ τ).coeFn_toLp

/-- Sesquilinear kinetic energy of the `n` spectators with both tags held. -/
def twoHoleKineticPair {S : Lattice} {n : ℕ} (v w : ColumnSpace' S n) : ℂ :=
  ∑' k, ∑ σ : Fin 2, ∑ τ : Fin 2, sectorKin S (twoHoleSlice v k σ τ) (twoHoleSlice w k σ τ)

/-- Diagonal spectator kinetic energy, with the factor 1/2 in the Fourier symbol. -/
def twoHoleKineticForm {S : Lattice} {n : ℕ} (v : ColumnSpace' S n) : ℝ :=
  (twoHoleKineticPair v v).re

/-- A fixed Dirichlet form domain for both held positions: the whole-torus H¹
zero extension in each antisymmetric sector, supported on the prescribed two-hole
exterior. The reduced hole radius is chosen as a fixed physical radius divided by
the supercell scale. -/
structure TwoHoleFormDomain {S : Lattice} {n : ℕ} (c R : Cell) (δ : ℝ)
    (v : ColumnSpace' S n) : Prop where
  fermion : ∀ k σ τ, twoHoleSlice v k σ τ ∈ FermionSpace S n
  memH1 : ∀ k σ τ, sectorMemH1 S (twoHoleSlice v k σ τ)
  kin_summable : Summable fun k => ∑ σ : Fin 2, ∑ τ : Fin 2,
    (sectorKin S (twoHoleSlice v k σ τ) (twoHoleSlice v k σ τ)).re
  exterior : ∀ᵐ p ∂twoTagColumnMeasure S n, p ∉ twoHoleSupport c R δ n → v p = 0

/-- Every level and both held spins inherit the common exterior support. -/
theorem TwoHoleFormDomain.slice_exterior {S : Lattice} {n : ℕ} {c R : Cell} {δ : ℝ}
    {v : ColumnSpace' S n} (hv : TwoHoleFormDomain c R δ v) (k : ℕ) (σ τ : Fin 2) :
    ∀ᵐ q ∂fermionConfigMeasure S n, (k,σ,τ,q) ∉ twoHoleSupport c R δ n →
      twoHoleSlice v k σ τ q = 0 := by
  have hk := forall_of_count_ae (Measure.ae_ae_of_ae_prod hv.exterior) k
  have hσ := forall_of_count_ae (Measure.ae_ae_of_ae_prod hk) σ
  have hτ := forall_of_count_ae (Measure.ae_ae_of_ae_prod hσ) τ
  filter_upwards [hτ, twoHoleSlice_ae v k σ τ] with q hq he hmem
  exact he.trans (hq hmem)

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- Held regular two-tag quadratic form. This expression is used on the common H¹
exterior domain, where the kinetic series and potential integral are finite. -/
def twoHoleRegularForm {n : ℕ} (hN : M.q * l^3 = n+2) (g : GreenLocalRepresentative S E.cell.green)
    (c R : Cell) (Z ζ : ℝ) (x y : Phys) (v : ColumnSpace' S n) : ℝ :=
  twoHoleKineticForm v + ∫ p : TwoColumnIndex n,
    E.twoHoleRegularPotential hN g c R Z ζ x y p.2.2.2 * ‖v p‖^2 ∂twoTagColumnMeasure S n

/-- Sesquilinear held form on the common two-hole domain. Position differentiation
of this form affects only its real multiplication potential. -/
def twoHoleRegularFormPair {n : ℕ} (hN : M.q * l^3 = n+2) (g : GreenLocalRepresentative S E.cell.green)
    (c R : Cell) (Z ζ : ℝ) (x y : Phys) (v w : ColumnSpace' S n) : ℂ :=
  twoHoleKineticPair v w + ∫ p : TwoColumnIndex n,
    (E.twoHoleRegularPotential hN g c R Z ζ x y p.2.2.2 : ℂ) * (starRingEnd ℂ (v p) * w p)
      ∂twoTagColumnMeasure S n

/-- The diagonal sesquilinear form has real part equal to the quadratic form. -/
theorem re_twoHoleRegularFormPair {n : ℕ} (hN : M.q * l^3 = n+2) (g : GreenLocalRepresentative S E.cell.green)
    (c R : Cell) (Z ζ : ℝ) (x y : Phys) (v : ColumnSpace' S n) :
    (E.twoHoleRegularFormPair hN g c R Z ζ x y v v).re = E.twoHoleRegularForm hN g c R Z ζ x y v := by
  let V (p : TwoColumnIndex n) := E.twoHoleRegularPotential hN g c R Z ζ x y p.2.2.2
  have hp (p : TwoColumnIndex n) : (V p : ℂ) * (starRingEnd ℂ (v p) * v p) =
      ((V p * ‖v p‖^2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    push_cast
    simp
  unfold twoHoleRegularFormPair twoHoleRegularForm twoHoleKineticForm
  change (twoHoleKineticPair v v + ∫ p : TwoColumnIndex n, (V p : ℂ) * (starRingEnd ℂ (v p) * v p)
    ∂twoTagColumnMeasure S n).re = _
  simp only [hp, integral_complex_ofReal, Complex.add_re, Complex.ofReal_re]
  rfl

end GroundCell
end ThermalCrystals.Ground
