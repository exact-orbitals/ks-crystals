import ThermalCrystals.Ground.TwoHoleTheoremMFinalTailShell
import ThermalCrystals.Ground.TwoHoleTailReduction
import ThermalCrystals.Ground.TwoHoleTheoremMWeights
import ThermalCrystals.Ground.TwoHoleLiftBase

/-! # The 2B sphere estimate on an arbitrary smaller receiver chart -/

/-! # Theorem M: readout of the high-degree sphere bound from the conormal tail

The (T3) witness from 2B already uses the ungauged column. The rung-zero mask is
the physical `8 * δ` mask. The witness also works on a smaller first-tag ball
and with a larger uniform bound, without any new sphere trace or gauge step.
-/

noncomputable section

open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-- The body of the high-degree sphere bound for a fixed cell and pair of chart radii. -/
def TwoHoleTheoremMSphereTail {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (m₀ : ℕ)
    (ε δ r s C : ℝ) : Prop :=
  let K := ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)
  let J₀ := E.twoHolePhysicalSmoothMask c R (8 * δ)
  ∃ J : Phys → List (Fin 3) → Phys → K,
    (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
      (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
        J x [] y = J₀ (E.twoHoleAngularTail hN c R (m₀ + 1) (x, y))) ∧
      IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (J x)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 (r / 2)),
      Integrable
        (fun ω : sphere (0 : Phys) 1 => localJetNormSq (ball (0 : Phys) s)
          (J (t • (ω : Phys))) 2) sphMeasure ∧
      integral sphMeasure (fun u : sphere (0 : Phys) 1 =>
        localJetNormSq (ball (0 : Phys) s) (J (t • (u : Phys))) 2) ≤
        (C * t ^ ((m₀ : ℝ) + 1 - ε)) ^ 2)

/-- Restrict the first-tag radius and increase the nonnegative budget of the high-degree sphere bound. -/
theorem TwoHoleTheoremMSphereTail.mono_first {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {hN : 2 ≤ M.q * l ^ 3}
    {c R : Phys} {m₀ : ℕ} {ε δ r s C r' C' : ℝ}
    (h : TwoHoleTheoremMSphereTail E hN c R m₀ ε δ r s C)
    (hr : r' ≤ r) (hC : 0 ≤ C) (hCC : C ≤ C') :
    TwoHoleTheoremMSphereTail E hN c R m₀ ε δ r' s C' := by
  obtain ⟨J, hJ, hS⟩ := h
  have hs : Ioc (0 : ℝ) (r' / 2) ⊆ Ioc 0 (r / 2) :=
    fun _ hx => ⟨hx.1, hx.2.trans (div_le_div_of_nonneg_right hr (by norm_num))⟩
  refine ⟨J, ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr) hJ, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hS,
    ae_restrict_mem measurableSet_Ioc] with t ht htmem
  have hpow := Real.rpow_nonneg (le_of_lt htmem.1) ((m₀ : ℝ) + 1 - ε)
  exact ⟨ht.1, ht.2.trans (pow_le_pow_left₀ (mul_nonneg hC hpow)
    (mul_le_mul_of_nonneg_right hCC hpow) 2)⟩

/-- At the chart supplied by 2B, its (T3) conjunct is exactly the high-degree sphere bound. -/
theorem TwoHoleTailCell.theoremM_sphereTail {Λ : Lattice} {M : NeutralMotif Λ}
    {c R : Phys} {Z ζ : ℝ} {m₀ j₀ : ℕ} {q_max ε δ r s r_obs : ℝ}
    {η : NeutralSmear} {ρ C_shift C : ℝ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hN : 2 ≤ M.q * l ^ 3}
    (h : TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε δ r s r_obs η ρ C_shift C l hl E hN) :
    TwoHoleTheoremMSphereTail E hN c R m₀ ε δ r s C := by
  obtain ⟨_, _, _, hT3⟩ := h
  simpa only [TwoHoleTheoremMSphereTail, GroundCell.twoHoleDepthSmoothMask, pow_zero, div_one]
    using hT3

end ThermalCrystals.Ground
end

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
attribute [local instance] InnerProductSpace.complexToReal

set_option maxHeartbeats 1800000 in
/-- T2 on the empty conormal word gives measurable levels. The original
T3 estimate transfers by uniqueness before restriction, so neither the
exponent nor the constant changes. -/
theorem TwoHoleTailCell.theoremM_restrict {Λ : Lattice} {M : NeutralMotif Λ}
    {c R : Phys} {Z ζ : ℝ} {m : ℕ} {ε δ r s o : ℝ}
    {η : NeutralSmear} {ρ Cshift C : ℝ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hn : 2 ≤ M.q*l^3}
    (tail : TwoHoleTailCell M c R Z ζ m 0 0 ε δ r s o η ρ Cshift C l hl E hn)
    (hr : 0 < r) (hs : 0 < s) {L : ℝ} (lr : L ≤ r) (ls : L ≤ s)
    {D : ℝ} (pc : 0 ≤ C) (cap : C ≤ D) :
    TwoHoleTheoremMSphereTail E hn c R m ε δ L L D := by
  let P := E.twoHolePhysicalSmoothMask c R (8*δ)
  let f := fun z : Phys × Phys => P (E.twoHoleAngularTail hn c R (m+1) z)
  obtain ⟨J,loc,sph⟩ := tail.theoremM_sphereTail
  obtain ⟨_,_,rows,_⟩ := tail
  obtain ⟨U,_,base,_,_,jets,_,shell⟩ :=
    rows (m+1) le_rfl 0 (Nat.zero_le _) 0 0 le_rfl (by norm_num) le_rfl le_rfl
  obtain ⟨V,sm,ev⟩ := theoremM_tail_measurable hs ζ (U []) (jets [] le_rfl)
    (fun w hw t pt tr => (shell [] w le_rfl hw t pt tr).1)
  have one : E.twoHoleWeightMul η c R Z ζ (o+ρ) 0 0 = ContinuousLinearMap.id ℂ _ :=
    E.twoHoleWeightW1Mul_one η c R Z ζ (o+ρ)
  have dep : E.twoHoleDepthSmoothMask c R δ 0 = P := by
    simp only [P, GroundCell.twoHoleDepthSmoothMask, pow_zero, div_one]
  rw [Measure.volume_eq_prod] at base
  have good : ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
      (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), V x [] y = f (x,y)) ∧
      IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (V x) := by
    filter_upwards [ev, ae_restrict_of_ae (Measure.ae_ae_of_ae_prod base),
      ae_restrict_mem measurableSet_ball] with x ex bx hx
    refine ⟨?_, ex.2⟩
    filter_upwards [ex.1, ae_restrict_of_ae bx, ae_restrict_mem measurableSet_ball] with y ey by' hy
    have h := by' hx hy
    rw [one, ContinuousLinearMap.id_apply, dep] at h
    change U [] [] (x,y) = P _ at h
    rw [ey, h]
    dsimp only [f]
    rw [E.twoHoleAngularTail_eq_ungauge hn c R ζ (m+1), P.map_smul_of_tower]
    rfl
  have equal : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball (0 : Phys) r →
      localJetNormSq (ball (0 : Phys) s) (V x) 2 = localJetNormSq (ball 0 s) (J x) 2 := by
    apply (ae_restrict_iff' measurableSet_ball).mp
    filter_upwards [good, loc] with x ex jx
    refine theoremM_local_norm_eq isOpen_ball ex.2 jx.2 ?_
    filter_upwards [ex.1, jx.1] with y e f'
    exact e.trans f'.symm
  let bound := fun t : ℝ => (C * t ^ ((m:ℝ)+1-ε))^2
  have read := theoremM_sphereTail_restrict_receiver (D := bound) hr ls sm good (by
    have cast := ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0:ℝ) (r/2) ⊆ Ioi 0 from fun _ ht => ht.1) (ae_sphere_of_ae equal)
    filter_upwards [cast, sph, ae_restrict_mem measurableSet_Ioc] with t et h ht
    have e : (fun ω : sphere (0 : Phys) 1 => localJetNormSq (ball (0 : Phys) s)
        (V (t • (ω : Phys))) 2) =ᵐ[sphMeasure]
        (fun ω => localJetNormSq (ball (0 : Phys) s) (J (t • (ω : Phys))) 2) := by
      filter_upwards [et] with ω hω
      apply hω
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1,
        norm_eq_of_mem_sphere ω, mul_one]
      linarith [ht.2]
    exact ⟨h.1.congr e.symm, (integral_congr_ae e).trans_le h.2⟩)
  have smaller : TwoHoleTheoremMSphereTail E hn c R m ε δ r L C := ⟨V, read⟩
  exact smaller.mono_first lr pc cap

end ThermalCrystals.Ground
