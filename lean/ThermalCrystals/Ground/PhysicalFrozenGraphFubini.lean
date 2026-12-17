import ThermalCrystals.Ground.PhysicalGroundVaryingRows
import ThermalCrystals.Ground.LiftPhysicalModeTrace

/-! # The frozen graph pairing on a Cartesian product test -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity GroundCell
open private test_pair from ThermalCrystals.Ground.LiftPhysicalModeTrace

local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)
local notation "ν" => (volume : Measure Phys)

section Tensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fubini identifies a joint physical test pairing with the scalar test of
the Bochner column, for arbitrary representatives of both y functions. -/
theorem physical_tensor_pair (φ : Phys → ℝ) (cφ : Continuous φ) (kφ : HasCompactSupport φ)
    (U : Column 3 (Column 3 H)) (b : Column 3 H) (f : P → H) (g : Phys → H)
    (hU : ∀ᵐ x ∂ν, ⇑(U x) =ᵐ[ν] fun y => f (x,y)) (hb : ⇑b =ᵐ[ν] g)
    (h : Integrable (fun p : P => inner ℝ (φ p.1 • g p.2) (f p)) μ) :
    (∫ p, inner ℝ (φ p.1 • g p.2) (f p))=inner ℝ (∫ x, φ x • U x) b := by
  rw [(test_pair φ cφ kφ U (Lp.memLp U) b).2]
  change (∫ p, inner ℝ (φ p.1 • g p.2) (f p) ∂(volume : Measure Phys).prod volume)=_
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [hU] with x hx
  rw [L2.inner_def,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx,hb] with y ey eb
  rw [ey,eb,real_inner_smul_left,real_inner_comm]
end Tensor

private theorem integrated_row {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (φ : Phys → ℝ) (cφ : Continuous φ) (kφ : HasCompactSupport φ) (W : Column 3 E) :
    (∫ x, φ x • L.compLpL 2 ν W x)=L (∫ x, φ x • W x) := by
  have integ := ((Lp.memLp W).locallyIntegrable (by norm_num : (1:ℝ≥0∞)≤2)).integrable_smul_left_of_hasCompactSupport cφ kφ
  rw [←L.integral_comp_comm integ]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL W] with x hx
  rw [hx,map_smul]

section Form
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (I : Q →L[ℝ] H) (B : Lp (Q →L[ℝ] Q) ∞ ν) (G : SecondTagDomainAt I B)
local notation "proj" => ContinuousLinearMap.comp (energyTransverse (n:=3) I) G.toGraph.toContinuousLinearMap
def frozenTensorFormRow (W : Column 3 G.Carrier) : Column 3 (Column 3 Q) :=
  ((secondTagFormAction B).comp proj).compLpL 2 ν W
def frozenTensorYDerivative (i : Fin 3) (W : Column 3 G.Carrier) : Column 3 (Column 3 H) :=
  ((energyGradient I i).comp G.toGraph.toContinuousLinearMap).compLpL 2 ν W

/-- The actual frozen form and the three half-weighted physical y gradients
together give one inner product in the realized varying form Hilbert space. -/
theorem frozen_form_tensor_pair (φ : Phys → ℝ) (cφ : Continuous φ) (kφ : HasCompactSupport φ)
    (W : Column 3 G.Carrier) (θ : G.Carrier) :
    let L := fun i => (energyGradient I i).comp G.toGraph.toContinuousLinearMap
    inner ℝ (∫ x, φ x • W x) θ =
      inner ℝ (∫ x, φ x • frozenTensorFormRow I B G W x) (proj θ) +
      (1/2:ℝ)*∑ i : Fin 3, inner ℝ (∫ x, φ x • frozenTensorYDerivative I B G i W x) (L i θ) := by
  intro L
  have f := integrated_row ((secondTagFormAction B).comp proj) φ cφ kφ W
  have g (i : Fin 3) := integrated_row (L i) φ cφ kφ W
  let val := ∫ x, φ x • W x
  have first := congrArg (fun z => inner ℝ z (proj θ)) f.symm
  have second := Finset.sum_congr (s₂:=Finset.univ) rfl (fun i _ => congrArg (fun z => inner ℝ z (L i θ)) (g i).symm)
  exact (G.represents val θ).trans (congrArg₂ (·+·) first (congrArg ((1/2:ℝ)*·) second))
end Form

end ThermalCrystals.Ground
