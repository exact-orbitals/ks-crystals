module

public import ThermalCrystals.Ground.TwoTagExteriorTrace

/-! # The localization cost on the original two-tag configuration law -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open Interacting ColumnRegularity

/-- The mass and all Cartesian derivatives of the joint scalar mask at the same
configuration. The first six coordinates are the two tags. -/
def twoColumnCutoffCost {S : Lattice} {n : ℕ} (cut : FieldTagCutoffs S)
    (g : SmoothMultiplier.Rep n) (G : SmoothMultiplier.FirstDerivatives S g)
    (z : Euclid 6) (p : TwoColumnIndex n) : ℝ :=
  (jointTagCutoff cut.χ cut.η z*g p.2.2.2)^2 +
    ∑ i : Fin 6 ⊕ (Fin n × Fin 3), (Sum.elim
      (fun j => cut.delta j z*g p.2.2.2)
      (fun k => jointTagCutoff cut.χ cut.η z*G.d k.1 k.2 p.2.2.2) i)^2

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "X" => Euclid 6
local notation "P" => TwoColumnIndex (N-2)
local notation "K" => ColumnSpace' S (N-2)
local notation "μ" => (volume : Measure X)
local notation "ν" => twoTagColumnMeasure S (N-2)
local notation "V" => Lp K 2 μ

/-- The mass and unhalved localization losses of the original localized Hilbert columns. -/
def fieldChartIMSCost (Γ : GroundCell M l hl) (hn : 2 ≤ N) (c : FieldTagCutoffs S)
    (g : SmoothMultiplier.Rep (N-2)) (G : SmoothMultiplier.FirstDerivatives S g) : ℝ :=
  ‖Γ.fieldChartValue hn c (twoHoleColumnMult S g) Γ.cell.ψ‖^2 +
    ((∑ j, ‖Γ.fieldChartMaskD hn c (twoHoleColumnMult S g) j Γ.cell.ψ‖^2) +
      ∑ i, ∑ j, ‖Γ.fieldChartValue hn c (twoHoleColumnMult S (G.d i j)) Γ.cell.ψ‖^2)

private theorem sum_factor_traces {ι : Type*} [Fintype ι] (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (f : ι → X × P → ℝ) (hm : ∀ i, Measurable (f i)) (v : ι → V)
    (hv : ∀ i, ENNReal.ofReal (‖v i‖^2) = ∫⁻ w : X × P,
      ENNReal.ofReal ((f i w)^2*‖Γ.twoColumnChartEntry hn w‖^2) ∂(μ).prod ν) :
    ENNReal.ofReal (∑ i, ‖v i‖^2) =
      ∫⁻ w : X × P, ENNReal.ofReal ((∑ i, (f i w)^2)*‖Γ.twoColumnChartEntry hn w‖^2) ∂(μ).prod ν := by
  let q := fun i (w : X × P) => ENNReal.ofReal ((f i w)^2*‖Γ.twoColumnChartEntry hn w‖^2)
  have mq (i) : Measurable (q i) := ((hm i).pow_const 2 |>.mul
    ((Γ.measurable_twoColumnChartEntry hn).norm.pow_const 2)).ennreal_ofReal
  calc
    _ = ∑ i, ENNReal.ofReal (‖v i‖^2) := ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
    _ = ∑ i, ∫⁻ w, q i w ∂(μ).prod ν := Finset.sum_congr rfl fun i _ => hv i
    _ = ∫⁻ w, ∑ i, q i w ∂(μ).prod ν :=
      (lintegral_finsetSum Finset.univ (fun i _ => mq i)).symm
    _ = _ := by
      apply lintegral_congr
      intro w
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]

/-- Exact trace of both tag derivatives, all spectator derivatives, and the mass.
The integration variable retains the level, the two spins and every spectator. -/
theorem twoColumn_cutoff_cost_trace (Γ : GroundCell M l hl) (hn : 2 ≤ N) (cut : FieldTagCutoffs S)
    (g : SmoothMultiplier.Rep (N-2)) (G : SmoothMultiplier.FirstDerivatives S g) :
    ENNReal.ofReal (Γ.fieldChartIMSCost hn cut g G) = ∫⁻ w : X × P,
      ENNReal.ofReal (twoColumnCutoffCost cut g G w.1 w.2*‖Γ.twoColumnChartEntry hn w‖^2) ∂(μ).prod ν := by
  let I := Unit ⊕ (Fin 6 ⊕ (Fin (N-2) × Fin 3))
  let m := jointTagCutoff cut.χ cut.η
  let a : I → X → ℝ := Sum.elim (fun _ => m) (Sum.elim cut.delta (fun _ => m))
  let b : I → SmoothMultiplier.Rep (N-2) := Sum.elim (fun _ => g) (Sum.elim (fun _ => g) (fun k => G.d k.1 k.2))
  let v : I → V := Sum.elim (fun _ => Γ.fieldChartValue hn cut (twoHoleColumnMult S g) Γ.cell.ψ)
    (Sum.elim (fun j => Γ.fieldChartMaskD hn cut (twoHoleColumnMult S g) j Γ.cell.ψ)
      (fun k => Γ.fieldChartValue hn cut (twoHoleColumnMult S (G.d k.1 k.2)) Γ.cell.ψ))
  have mm : Measurable m :=
    ((cut.sx.continuous.comp (continuous_fst.comp jointTagCoords.continuous)).mul
      (cut.sy.continuous.comp (continuous_snd.comp jointTagCoords.continuous))).measurable
  have ma (i : I) : Measurable (a i) := by
    rcases i with u | j | k
    · exact mm
    · exact cut.measurable_delta j
    · exact mm
  let f (i : I) (w : X × P) := a i w.1*b i w.2.2.2.2
  have hf (i) : Measurable (f i) := ((ma i).comp measurable_fst).mul
    ((b i).continuous.measurable.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have h := Γ.sum_factor_traces hn f hf v (fun i => by
    rcases i with u | j | k
    · exact Γ.twoColumn_chart_mass_trace hn cut g
    · exact Γ.twoColumn_chart_tag_derivative_trace hn cut g j
    · exact Γ.twoColumn_chart_mass_trace hn cut (G.d k.1 k.2))
  simpa only [I, fieldChartIMSCost, twoColumnCutoffCost, a, b, v, f, m, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique] using h

end GroundCell
end ThermalCrystals.Ground
