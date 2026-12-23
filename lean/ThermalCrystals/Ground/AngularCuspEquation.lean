module

public import ThermalCrystals.Ground.AngularCuspDirection
public import ThermalCrystals.Ground.ConormalHardySource

/-! # The signed Coulomb kinetic operator under the exponential cusp gauge -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The first derivative of the exponentially gauged field. -/
def cuspGaugeD {n : ℕ} (ζ : ℝ) (u : Euclid n → H) (du : Fin n → Euclid n → H) (i : Fin n) (x : Euclid n) :=
  (ζ*cuspDirection i x) • (cuspGauge ζ x • u x) + cuspGauge ζ x • du i x

/-- The second derivative of the exponentially gauged field. -/
def cuspGaugeDD {n : ℕ} (ζ : ℝ) (u : Euclid n → H) (du : Fin n → Euclid n → H)
    (ddu : Fin n → Fin n → Euclid n → H) (i j : Fin n) (x : Euclid n) :=
  ζ • (cuspDirectionDerivative i j x • (cuspGauge ζ x • u x) +
    cuspDirection i x • cuspGaugeD ζ u du j x) + cuspGaugeD ζ (du i) (ddu i) j x

/-- The complete trace has the Coulomb drift, shift and charge with their exact
signs. In dimension three the removed charge is ζ. In lifted dimension 2d+3 it is (d+1)ζ. -/
theorem cuspGauge_kinetic_identity {n : ℕ} (ζ : ℝ) (u : Euclid n → H) (du : Fin n → Euclid n → H)
    (ddu : Fin n → Fin n → Euclid n → H) {x : Euclid n} (hx : x≠0) :
    (-(1/2):ℝ) • (∑ i, cuspGaugeDD ζ u du ddu i i x) +
      ζ • (∑ i, cuspDirection i x • cuspGaugeD ζ u du i x) -
      (ζ^2/2) • (cuspGauge ζ x • u x) =
    cuspGauge ζ x • ((-(1/2):ℝ) • (∑ i, ddu i i x) -
      (((n:ℝ)-1)*ζ/(2*‖x‖)) • u x) := by
  let e i := cuspDirection i x
  let d i := cuspDirectionDerivative i i x
  let c i := (ζ^2/2) * (e i)^2 - (ζ/2)*d i
  let U := cuspGauge ζ x • u x
  have term (i : Fin n) :
      (-(1/2):ℝ) • cuspGaugeDD ζ u du ddu i i x + ζ • (e i • cuspGaugeD ζ u du i x) =
      cuspGauge ζ x • ((-(1/2):ℝ) • ddu i i x) + c i • U := by
    dsimp only [cuspGaugeD,cuspGaugeDD,c,e,d,U]
    module
  have sc : ∑ i, c i = ζ^2/2-(ζ/2)*(((n:ℝ)-1)/‖x‖) := by
    simp only [c,Finset.sum_sub_distrib,←Finset.mul_sum,e,d,cuspDirection_sq_sum hx,
      cuspDirection_divergence hx,mul_one]
  calc
    _ = (∑ i, ((-(1/2):ℝ) • cuspGaugeDD ζ u du ddu i i x + ζ • (e i • cuspGaugeD ζ u du i x))) -
        (ζ^2/2) • U := by simp only [Finset.sum_add_distrib,Finset.smul_sum,e,U]
    _ = (∑ i, (cuspGauge ζ x • ((-(1/2):ℝ) • ddu i i x) + c i • U)) - (ζ^2/2) • U := by simp_rw [term]
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.smul_sum,←Finset.smul_sum,←Finset.sum_smul,sc]
      dsimp only [U]
      module

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [TopologicalSpace.SeparableSpace K]

/-- On the physical three-dimensional chart both derivative levels of the
gauged Sobolev column extend through the pole. The needed Hardy quotient is
derived from the weak first derivative of the same gauged state. -/
theorem cuspGauge_H2 (ζ b : ℝ) {u : Phys → K} {du : Fin 3 → Phys → K}
    {ddu : Fin 3 → Fin 3 → Phys → K}
    (mu : MemLp u 2 volume) (md : ∀ i, MemLp (du i) 2 volume) (mdd : ∀ i j, MemLp (ddu i j) 2 volume)
    (wu : HasHilbertWeakGradient u du) (wd : ∀ i, HasHilbertWeakGradient (du i) (ddu i))
    (cu : ∀ᵐ x ∂volume, b<‖x‖ → u x=0) (cd : ∀ i, ∀ᵐ x ∂volume, b<‖x‖ → du i x=0)
    (cdd : ∀ i j, ∀ᵐ x ∂volume, b<‖x‖ → ddu i j x=0) :
    let v := fun x => cuspGauge ζ x • u x
    let g := cuspGaugeD ζ u du
    let h := cuspGaugeDD ζ u du ddu
    MemLp v 2 volume ∧ (∀ i, MemLp (g i) 2 volume) ∧ (∀ i j, MemLp (h i j) 2 volume) ∧
    HasHilbertWeakGradient v g ∧ ∀ i, HasHilbertWeakGradient (g i) (h i) := by
  let _ := InnerProductSpace.rclikeToReal ℂ K
  intro v g h
  have mv := cuspGauge_memLp_chart ζ b mu cu
  have mdg i := cuspGauge_memLp_chart ζ b (md i) (cd i)
  have mddg i j := cuspGauge_memLp_chart ζ b (mdd i j) (cdd i j)
  have first := cuspGauge_weakGradient (by decide : 2≤3) ζ mu md wu mv mdg
  have each i := cuspGauge_weakGradient (by decide : 2≤3) ζ (md i) (mdd i) (wd i) (mdg i) (mddg i)
  have hardy := column_div_radius_memLp mv first.1 first.2
  have ew i := cuspDirection_weakGradient (by decide : 2≤3) i mv first.1 first.2 hardy
  let k := fun i j x => cuspDirectionDerivative i j x • v x + cuspDirection i x • g j x
  have mw i := (cuspDirection_memLp_top i).smul (r:=2) mv
  have wζ (i : Fin 3) : HasHilbertWeakGradientN (fun x => ζ • (cuspDirection i x • v x))
      (fun j x => ζ • k i j x) := by
    exact HasHilbertWeakGradient.real_smul (ew i).2 ζ
  have mh (i j : Fin 3) : MemLp (h i j) 2 volume := (((ew i).1 j).const_smul ζ).add ((each i).1 j)
  refine ⟨mv,first.1,mh,first.2,fun i => ?_⟩
  have a := HasHilbertWeakGradientN_add ((mw i).const_smul ζ) (mdg i) (fun j => ((ew i).1 j).const_smul ζ) ((each i).1)
    (wζ i) (each i).2
  apply chartWeakGradient_congr_ae a _ (fun _ => .rfl)
  apply Filter.Eventually.of_forall
  intro x
  change ζ • (cuspDirection i x • v x) + cuspGauge ζ x • du i x =
    (ζ*cuspDirection i x) • v x + cuspGauge ζ x • du i x
  rw [smul_smul]

end ThermalCrystals.Ground.ColumnRegularity
