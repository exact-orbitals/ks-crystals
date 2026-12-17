import ThermalCrystals.Ground.G1RungTwoSlicedAssemblyStatements
import ThermalCrystals.Ground.G2TopCommonJet

/-! # Equality of the receiver rows and transfer of both weak laws -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable {k : ℕ} {R : ℝ} {V U : ℕ → List (Fin 3) → ℝ → Phys → K}

/-- A log test and its derivative both vanish outside the open chart. -/
theorem g1_common_log_law (hR : 0 < R)
    (eq : ∀ᵐ z ∂(volume : Measure (ℝ × Phys)), Real.exp z.1 ≤ 4*R →
      ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 → V j v z.1 z.2 = U j v z.1 z.2)
    (radial : ∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys),
      ∀ j < k+1, HasLogShellDerivativeOn (Iio (Real.log (2*R)))
        (fun x => U j v x y) (fun x => U (j+1) v x y)) :
    ∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys),
      ∀ j < k+1, HasLogShellDerivativeOn (Iio (Real.log (2*R)))
        (fun x => V j v x y) (fun x => V (j+1) v x y) := by
  rw [Measure.volume_eq_prod] at eq
  have swap := (Measure.measurePreserving_swap (μ := (volume : Measure Phys))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae eq
  intro v hv
  filter_upwards [radial v hv,Measure.ae_ae_of_ae_prod swap] with y hy he
  intro j hj φ hd hc hs
  have test (ψ : ℝ → ℝ) (hsψ : tsupport ψ ⊆ Iio (Real.log (2*R))) (i : ℕ) (hi : i ≤ k+1) :
      (∫ s, ψ s • V i v s y) = ∫ s, ψ s • U i v s y := by
    refine integral_congr_ae ?_
    filter_upwards [he] with s h
    by_cases hm : s ∈ tsupport ψ
    · have ht := (Real.exp_lt_exp.mpr (show s < Real.log (2*R) from hsψ hm)).trans_eq
        (Real.exp_log (by positivity : 0 < 2*R))
      exact congrArg (fun a : K => ψ s • a) (h (show Real.exp s ≤ 4*R by linarith) i hi v hv)
    · rw [image_eq_zero_of_notMem_tsupport hm,zero_smul,zero_smul]
  rw [test (deriv φ) (tsupport_deriv_subset.trans hs) j hj.le,test φ hs (j+1) hj]
  exact hy j hj φ hd hc hs

/-- A single exceptional subset of the product suffices for all receiver
tests, all derivative words and all Euler orders. -/
theorem g1_common_receiver_law (hR : 0 < R)
    (eq : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), ‖z.1‖ ≤ 4*R →
      ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 →
        V j v (Real.log ‖z.1‖) z.2 = U j v (Real.log ‖z.1‖) z.2)
    (jets : ∀ j ≤ k+1, ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 R),
      IsHilbertSobolevJet 2 (fun v y => U j v (Real.log ‖x‖) y)) :
    ∀ j ≤ k+1, ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 R),
      IsHilbertSobolevJet 2 (fun v y => V j v (Real.log ‖x‖) y) := by
  rw [Measure.volume_eq_prod] at eq
  intro j hj
  filter_upwards [jets j hj,ae_restrict_of_ae (Measure.ae_ae_of_ae_prod eq),
    ae_restrict_mem measurableSet_ball] with x hJ he hx
  have ht : ‖x‖ ≤ 4*R := by linarith [mem_ball_zero_iff.mp hx]
  refine ⟨fun v hv => (hJ.memLp v hv).ae_eq (he.mono fun y h => (h ht j hj v hv).symm),?_⟩
  intro v hv φ hd hc a
  refine Eq.trans (integral_congr_ae ?_) ((hJ.weak v hv φ hd hc a).trans ?_)
  · filter_upwards [he] with y h
    rw [h ht j hj v hv.le]
  · refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [he] with y h
    have hh (i : Fin 3) := h ht j hj (i::v) (by simp only [List.length_cons]; omega)
    simp only [hh]

end ThermalCrystals.Ground
