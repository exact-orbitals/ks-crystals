import ThermalCrystals.Ground.AxisBootstrapTaylor

/-! # Joint rotation symmetry and exact cancellation at even resonance -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

def chartRotation {d : ℕ} (A : Dim (2*d+1) ≃ₗᵢ[ℝ] Dim (2*d+1)) (B : Dim 1 ≃ₗᵢ[ℝ] Dim 1) :
    Chart d ≃L[ℝ] Chart d := A.toContinuousLinearEquiv.prodCongr B.toContinuousLinearEquiv

theorem chartRotation_norm {d : ℕ} (A : Dim (2*d+1) ≃ₗᵢ[ℝ] Dim (2*d+1))
    (B : Dim 1 ≃ₗᵢ[ℝ] Dim 1) (w : Chart d) : ‖chartRotation A B w‖=‖w‖ := by
  change max ‖A w.1‖ ‖B w.2‖ = max ‖w.1‖ ‖w.2‖
  rw [A.norm_map,B.norm_map]

theorem average_rotation {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Dim (2*d+1) ≃ₗᵢ[ℝ] Dim (2*d+1)) (B : Dim 1 ≃ₗᵢ[ℝ] Dim 1)
    {u : Chart d → E} (L c : ℝ) (hu : ∀ x∈ball 0 L, u (chartRotation A B x)=c•u x)
    (a : ℝ) (w : Chart d) : average (ball 0 L) (kernel d) a u (chartRotation A B w) =
      c • average (ball 0 L) (kernel d) a u w := by
  let T := chartRotation A B
  have hT : MeasurePreserving T volume volume := A.measurePreserving.prod B.measurePreserving
  have pres : T ⁻¹' (ball 0 L) = ball 0 L := by
    ext z
    simp only [mem_preimage,mem_ball_zero_iff,T,chartRotation_norm]
  have kin (z : Chart d) : scaledTest (kernel d) a (T w) (T z) = scaledTest (kernel d) a w z := by
    apply congrArg (a^(dimension d)*·)
    apply kernel_eq_of_energy
    have he : a•(T w-T z)=T (a•(w-z)) := by rw [map_smul,map_sub]
    rw [he]
    change ‖A _‖^2+‖B _‖^2=_
    simp only [A.norm_map,B.norm_map,energy]
    rfl
  have H := hT.setIntegral_preimage_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z => scaledTest (kernel d) a (T w) z • u z) (ball 0 L)
  rw [pres] at H
  unfold average
  rw [← H,← integral_smul]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  change scaledTest (kernel d) a (T w) (T z) • u (T z) = c • (scaledTest (kernel d) a w z • u z)
  rw [kin,hu z hz,smul_comm]

theorem average_odd {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Chart d → E} (L : ℝ) (hu : ∀ x∈ball 0 L, u (-x) = -u x) (a : ℝ) (w : Chart d) :
    average (ball 0 L) (kernel d) a u (-w) = -(average (ball 0 L) (kernel d) a u w) := by
  have negT (x : Chart d) : chartRotation (LinearIsometryEquiv.neg ℝ) (LinearIsometryEquiv.neg ℝ) x = -x := rfl
  simpa only [negT,neg_one_smul] using average_rotation (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.neg ℝ) L (-1) (fun x hx => by simpa only [negT,neg_one_smul] using hu x hx) a w

theorem odd_even_jet_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Chart d → E} (hF : ContDiff ℝ ∞ F) (hodd : ∀ w, F (-w) = -F w) {k : ℕ} (hk : Even k) :
    iteratedFDeriv ℝ k F 0=0 := by
  let J := iteratedFDeriv ℝ k F 0
  have eqn : (fun w : Chart d => F ((-1:ℝ)•w)) = fun w => (-1:ℝ)•F w := by
    funext w; simpa only [neg_one_smul] using hodd w
  have H := congrArg (fun g : Chart d → E => iteratedFDeriv ℝ k g 0) eqn
  have hfk := hF.of_le (show (k:ℕ∞ω)≤∞ by simp)
  change iteratedFDeriv ℝ k (fun x => F ((-1:ℝ)•x)) 0 = iteratedFDeriv ℝ k (fun x => (-1:ℝ)•F x) 0 at H
  rw [iteratedFDeriv_comp_const_smul (-1) hfk,iteratedFDeriv_const_smul_apply' hfk.contDiffAt] at H
  simp only [smul_zero,hk.neg_one_pow,one_smul,neg_one_smul] at H
  change J = -J at H
  have hz : (2:ℝ)•J=0 := by rw [show (2:ℝ)=1+1 by norm_num,add_smul,one_smul]; exact add_eq_zero_iff_eq_neg.mpr H
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

end ThermalCrystals.Ground.AxisBootstrap
