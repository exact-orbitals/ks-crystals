import ThermalCrystals.Ground.GenericProductChartCore
import Mathlib.LinearAlgebra.Span.Basic
import ThermalCrystals.Ground.HilbertSobolevCutoff

/-! # Compact squared multiplier tests in the physical chart graph -/

noncomputable section
open MeasureTheory Set Topology
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine

variable {n : ℕ} {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- Changing representatives of the column and its Cartesian gradient preserves the weak identity. -/
theorem chartWeakGradient_congr_ae {u v : ProductChartSpace n → K} {g h : Fin n → ProductChartSpace n → K}
    (weak : HasHilbertWeakGradientN u g) (hv : u =ᵐ[volume] v) (hh : ∀ i, g i =ᵐ[volume] h i) :
    HasHilbertWeakGradientN v h := by
  intro φ hd hc z
  exact (integral_congr_ae (hv.symm.mono fun _ e => congrArg (fderiv ℝ φ _ z • ·) e)).trans
    ((weak φ hd hc z).trans (congrArg Neg.neg (integral_congr_ae ((ae_all_iff.mpr hh).mono fun x e =>
      congrArg (φ x • ·) (Finset.sum_congr rfl fun i _ => congrArg (z i • ·) (e i))))))

private theorem chartWeak_map (A : K →L[ℂ] K) {u : ProductChartSpace n → K}
    {g : Fin n → ProductChartSpace n → K} (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (weak : HasHilbertWeakGradientN u g) :
    HasHilbertWeakGradientN (fun x => A (u x)) (fun i x => A (g i x)) := by
  intro φ hd hc z
  let T := A.restrictScalars ℝ
  have iu := (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ z)
  have ig : LocallyIntegrable (fun x => ∑ i, z i • g i x) volume :=
    locallyIntegrable_finsetSum _ fun i _ => ((hg i).locallyIntegrable (by norm_num)).smul _
  have ir := ig.integrable_smul_left_of_hasCompactSupport hd.continuous hc
  have eq := congrArg T (weak φ hd hc z)
  rw [←T.integral_comp_comm iu, map_neg, ←T.integral_comp_comm ir] at eq
  simpa only [map_smul, map_sum, T, ContinuousLinearMap.coe_restrictScalars'] using eq

/-- Physical form representative and all tag derivatives of the compact squared test. The
spectator operation is represented in the form norm by `B` and in the kinetic norm by `A`. -/
theorem productChart_squared_test (E : Q →L[ℂ] K) (B : Q →L[ℂ] Q) (A : K →L[ℂ] K)
    (rep : ∀ v, E (B v) = A (E v)) {U : Set (ProductChartSpace n)} (openU : IsOpen U)
    {D : Q → Prop} (dense : Dense {v | D v}) {g : ProductChartSpace n → ℝ}
    (smooth : ContDiff ℝ ∞ g) (compact : HasCompactSupport g) (inside : tsupport g ⊆ U)
    (p : ProductChartGraph n Q K) (weak : HasHilbertWeakGradientN (fun x => E (p.1 x)) (fun j => p.2 j)) :
    ∃ w : ProductChartGraph n Q K, w ∈ productChartCore E U D ∧
      (⇑w.1 =ᵐ[volume] fun x => (g x)^2 • B (p.1 x)) ∧
      (∀ j, ⇑(w.2 j) =ᵐ[volume] fun x =>
        (2*g x*fderiv ℝ g x (EuclideanSpace.single j 1)) • A (E (p.1 x)) + (g x)^2 • A (p.2 j x)) ∧
      HasHilbertWeakGradientN (fun x => E (w.1 x)) (fun j => w.2 j) := by
  let h := fun x => (g x)^2
  have hs : ContDiff ℝ ∞ h := smooth.pow 2
  have hc : HasCompactSupport h := by
    simpa only [h,pow_two,Pi.mul_def] using compact.mul_right (f' := g)
  let dh := fun j x => fderiv ℝ h x (EuclideanSpace.single j (1:ℝ))
  have hm := hs.continuous.memLp_top_of_hasCompactSupport hc volume
  have hdm (j : Fin n) : MemLp (dh j) ∞ volume :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hc.fderiv_apply ℝ _) volume
  have hp := B.comp_memLp p.1
  have hu := E.comp_memLp p.1
  let v := fun x => A (E (p.1 x))
  let dv := fun j x => A (p.2 j x)
  have mv : MemLp v 2 volume := A.comp_memLp' hu
  have mdv (j : Fin n) : MemLp (dv j) 2 volume := A.comp_memLp (p.2 j)
  have mf : MemLp (fun x => h x • B (p.1 x)) 2 volume := hm.smul hp
  have mg (j : Fin n) : MemLp (fun x => dh j x • v x + h x • dv j x) 2 volume :=
    ((hdm j).smul (r := 2) mv).add (hm.smul (mdv j))
  let w : ProductChartGraph n Q K := ⟨mf.toLp _,fun j => (mg j).toLp _⟩
  have wf : ⇑w.1 =ᵐ[volume] fun x => h x • B (p.1 x) := mf.coeFn_toLp
  have wg (j : Fin n) : ⇑(w.2 j) =ᵐ[volume] fun x => dh j x • v x + h x • dv j x := (mg j).coeFn_toLp
  have hw := (chartWeak_map A hu (fun j => Lp.memLp (p.2 j)) weak).smooth_smul
    (mv.locallyIntegrable (by norm_num)) (fun j => (mdv j).locallyIntegrable (by norm_num)) hs
  have ew : (fun x => h x • v x) =ᵐ[volume] fun x => E (w.1 x) := by
    filter_upwards [wf] with x hx
    rw [hx,E.map_smul_of_tower,rep]
  have wr := chartWeakGradient_congr_ae hw ew (fun j => (wg j).symm)
  have ws : ∀ᵐ x ∂volume, x ∉ tsupport g → w.1 x = 0 := by
    filter_upwards [wf] with x hx nx
    simp [hx,h,image_eq_zero_of_notMem_tsupport nx]
  refine ⟨w,productChartCore_of_weakGradient E openU dense w wr compact inside ws,wf,?_,wr⟩
  intro j
  apply (wg j).trans (.of_forall fun x => ?_)
  have hd := (smooth.differentiable (by simp) x).hasFDerivAt.pow 2
  simp only [dh,h,v,dv,hd.fderiv,smul_apply,smul_eq_mul,
    Nat.reduceSub,pow_one]
  ring_nf

namespace ProductEnergyEquation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L R : V →L⋆[ℂ] ℂ}
attribute [local instance] ProductEnergyEquation.groupX ProductEnergyEquation.spaceX

end ProductEnergyEquation
end ThermalCrystals.Ground.ColumnEngine
