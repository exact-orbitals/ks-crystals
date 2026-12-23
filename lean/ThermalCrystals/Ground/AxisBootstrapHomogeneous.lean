module

public import ThermalCrystals.Ground.AxisBootstrapNeighborhood
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! # Axial rotations and homogeneity of the reconstructed polynomial terms -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The degree-k homogeneous term of the Taylor polynomial. -/
def homogeneousTerm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ) (w : Chart d) :=
  (k.factorial:ℝ)⁻¹ • P k (fun _ => w)

theorem homogeneousTerm_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ) (w : Chart d) (a : ℝ) :
    homogeneousTerm P k (a•w)=a^k • homogeneousTerm P k w := by
  have h := (P k).map_smul_univ (fun _ => a) (fun _ => w)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  rw [homogeneousTerm,h,smul_comm,homogeneousTerm]

/-- Each homogeneous Taylor coefficient is smooth on the joint chart. -/
theorem homogeneousTerm_smooth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ) : ContDiff ℝ ∞ (homogeneousTerm P k) := by
  apply ContDiff.const_smul
  exact (P k).contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)

end ThermalCrystals.Ground.AxisBootstrap
