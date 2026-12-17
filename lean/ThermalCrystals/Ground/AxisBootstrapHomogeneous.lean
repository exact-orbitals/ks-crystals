import ThermalCrystals.Ground.AxisBootstrapReconstruction
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! # Axial rotations and homogeneity of the reconstructed polynomial terms -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

def homogeneousTerm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ) (w : Chart d) :=
  (k.factorial:ℝ)⁻¹ • P k (fun _ => w)

theorem homogeneousTerm_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ) (w : Chart d) (a : ℝ) :
    homogeneousTerm P k (a•w)=a^k • homogeneousTerm P k w := by
  have h := (P k).map_smul_univ (fun _ => a) (fun _ => w)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  rw [homogeneousTerm,h,smul_comm,homogeneousTerm]

theorem homogeneousTerm_smooth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ) : ContDiff ℝ ∞ (homogeneousTerm P k) := by
  apply ContDiff.const_smul
  exact (P k).contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)

theorem Coefficients.rotation {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Chart d → E} {L β : ℝ} {m k : ℕ} (hu : IntegrableOn u (ball 0 L))
    {P : FormalMultilinearSeries ℝ (Chart d) E} (hP : Coefficients (dyadicAverage L u) P β m)
    (hk : k≤m) (A : Dim (2*d+1) ≃ₗᵢ[ℝ] Dim (2*d+1)) (B : Dim 1 ≃ₗᵢ[ℝ] Dim 1)
    (hrot : ∀ z∈ball 0 L, u (chartRotation A B z)=u z) (v : Fin k → Chart d) :
    P k (fun i => chartRotation A B (v i))=P k v := by
  let T := chartRotation A B
  let V := dyadicAverage L u
  have hV (n : ℕ) : ContDiff ℝ ∞ (V n) := average_smooth (kernel_smooth d) (kernel_compact d) hu
    (inv_nonneg.mpr (dyadic_pos n).le)
  have hcomp (n : ℕ) : (V n) ∘ (T : Chart d →L[ℝ] Chart d) = V n := by
    funext w
    exact (average_rotation A B L 1 (fun x hx => (hrot x hx).trans (one_smul ℝ (u x)).symm) _ w).trans (one_smul ..)
  have eqn (n : ℕ) : iteratedFDeriv ℝ k (V n) 0 (fun i => T (v i))=iteratedFDeriv ℝ k (V n) 0 v := by
    have H := (T : Chart d →L[ℝ] Chart d).iteratedFDeriv_comp_right (hV n) 0 (i := k) (by simp)
    rw [hcomp,map_zero] at H
    exact (congrArg (fun f : Chart d [×k]→L[ℝ] E => f v) H).symm
  have lim (x : Fin k → Chart d) := (((ContinuousMultilinearMap.apply ℝ _ E x).continuous).tendsto (P k)).comp (hP k hk).1
  apply tendsto_nhds_unique (lim (fun i => T (v i)))
  exact (lim v).congr (fun n => (eqn n).symm)

end ThermalCrystals.Ground.AxisBootstrap
