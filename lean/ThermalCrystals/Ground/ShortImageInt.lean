import ThermalCrystals.Ground.OriginPairLocal
import ThermalCrystals.Ground.TheoremJTestedEquation
import ThermalCrystals.Ground.TheoremJInstanceVolume

/-! The weak equation on the axis carrier and the integrability of its regular part. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport AxisBootstrap

namespace CFinalGDRetained

private theorem scalar_rep {d : ℕ} {Z ζ L ρ : ℝ} {u v q b : Chart d → ℂ}
    (he : WeakPoissonOn (ball 0 ρ) u
      (physicalSource Z ζ u (fun z => ((0:ℝ):ℂ) * u z - q z - b z) 0))
    (fit : L ≤ ρ) (rep : v =ᵐ[volume.restrict (ball 0 L)] u) :
    WeakPoissonOn (ball 0 L) v (physicalSource Z ζ v (fun z => -q z - b z) 0) := by
  refine (WeakPoissonOn.congr_ae rep.symm ?_).mp
    (WeakPoissonOn.mono he (ball_subset_ball fit) measurableSet_ball)
  filter_upwards [rep] with z hz
  simp only [physicalSource,hz,Complex.ofReal_zero,zero_mul,zero_sub]

/-- Change the regular source on a null set, keeping the integrability witness. -/
theorem regular_congr {d : ℕ} {L Z ζ : ℝ} {u f g : Chart d → ℂ}
    (he : WeakPoissonOn (ball 0 L) u (physicalSource Z ζ u f 0) ∧
      IntegrableOn f (ball 0 L))
    (eq : f =ᵐ[volume.restrict (ball 0 L)] g) :
    WeakPoissonOn (ball 0 L) u (physicalSource Z ζ u g 0) ∧
      IntegrableOn g (ball 0 L) := by
  refine ⟨(WeakPoissonOn.congr_ae (EventuallyEq.refl _ _) ?_).mp he.1,
    he.2.congr_fun_ae eq⟩
  filter_upwards [eq] with z hz
  simp only [physicalSource,hz]

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- The weak equation on the axis carrier, with the regular part integrable on the
entire ball, for either detector or image. -/
theorem axisCarrier_weak :
    ∃ sMax > (0:ℝ), ∀ s > (0:ℝ), s ≤ sMax →
    ∃ ρ > (0:ℝ), ∀ᶠ j in atTop, ∀ (green : T.TestGreen) (C : ℝ) (ξ : T.TestColumn j),
      let l := T.seq.size j
      let hl := T.seq.size_pos j
      let S := Λ.supercell l hl
      let E := T.seq.ensemble j
      let N := M.q*l^3-2
      let hn : M.q*l^3 = N+2 := (Nat.sub_add_cancel (T.two j)).symm
      let X := cellPoint S c
      let Y := cellPoint S R
      ∀ (Q : E.NormingExteriorForm hn (green j) X Y (2*s/(l:ℝ)) C) (t : Q.Carrier),
      Q.evaluation t = ξ → E.twoHolePhysicalSmoothMask c R (2*s) ξ = ξ →
      ∃ A : ℝ, (∀ y ∈ ball (0:Phys) ρ, ∀ᵐ p ∂columnMeasure' S N, ξ p ≠ 0 →
        |twoHoleOneTagIncrement M l hl (green j) Y y p.2.2.2| ≤ A) ∧
      ∀ {d : ℕ} {L : ℝ}, L ≤ ρ → ∀ (a : Fin (2*d+1)) (r : JOrigin.Row d L) (n : ℕ),
        r.u n =ᵐ[volume.restrict (ball 0 L)] E.twoHoleTestedScalar (T.two j) c R d a ξ →
        let f : Chart d → ℂ := fun z =>
          -E.twoHoleRegularFormPair hn (green j) X Y Z (M.charge T.p.1) 0 z.2 ξ
            (E.twoHolePhysicalSmoothMask c R (2*s)
              (E.twoHoleHarmonicCoeff (T.two j) c R d a ‖z.1‖ z.2)) -
          E.twoHoleTestedBSource (T.two j) (green j) c R s d a ξ z
        WeakPoissonOn (ball 0 L) (r.u n) (physicalSource Z (M.charge T.p.1) (r.u n) f 0) ∧
        IntegrableOn f (ball 0 L) := by
  have ne : c ≠ R := T.pair.ne_centre.symm
  obtain ⟨s₁,h₁,inc⟩ := exists_twoHole_increment_bound M ne
  obtain ⟨s₂,h₂,cmp⟩ := exists_twoHole_compact_multiplier M ne
  refine ⟨min s₁ s₂,lt_min h₁ h₂,?_⟩
  intro s hs small
  obtain ⟨a₁,ha₁,L₁,inc⟩ := inc s hs (small.trans (min_le_left _ _))
  obtain ⟨a₂,ha₂,L₂,cmp⟩ := cmp s hs (small.trans (min_le_right _ _))
  have hd : 0 < ‖R-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr T.pair.ne_centre)
  let ρ := min (min a₁ a₂) ‖R-c‖ / 2
  have hm := lt_min (lt_min ha₁ ha₂) hd
  have hρ : 0 < ρ := half_pos hm
  have fit := half_lt_self hm
  have hρ₁ : ρ < a₁ := fit.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ₂ : ρ < a₂ := fit.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨_,_,L₃,ladder⟩ := exists_fieldTagLadder Λ 0 hρ (show ρ < 2*ρ by linarith)
  obtain ⟨L₄,sel⟩ := exists_selectedPair_bound Λ (show ρ < ‖R-c‖ from fit.trans_le (min_le_right _ _))
  obtain ⟨L₅,cen⟩ := twoHoleCentres_eventually Λ T.pair.ne_centre
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop L₁,
    T.seq.size_tendsto.eventually_ge_atTop L₂,T.seq.size_tendsto.eventually_ge_atTop L₃,
    T.seq.size_tendsto.eventually_ge_atTop L₄,T.seq.size_tendsto.eventually_ge_atTop L₅]
    with j j₁ j₂ j₃ j₄ j₅
  intro green C ξ l hl S E N hn X Y Q t eq fix
  obtain ⟨Bd,hBd⟩ := inc l hl j₁ E hn (green j) hρ₁
  obtain ⟨Fm,hFm,hFmeq,_⟩ := cmp l hl j₂ E hn (green j)
  obtain ⟨lad⟩ := ladder l j₃ hl c R
  obtain ⟨Bs,hBs⟩ := sel l hl j₄ (green j)
  obtain ⟨_,hcR⟩ := cen l hl j₅
  have hb : 0 < 2*s/(l:ℝ) := by positivity
  have le : s/(l:ℝ) ≤ 2*s/(l:ℝ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have fixed : twoHoleSmoothMask S N X Y (2*s/(l:ℝ)) ξ = ξ := fix
  refine ⟨Bd+Bs,?_,?_⟩
  · have supp := mem_twoHoleSupport_of_smoothMask_fixed hb le fixed
    intro y hy
    have hxy : ((0:Phys),y) ∈ closedBall (0:Phys × Phys) ρ := by
      simp only [mem_closedBall_zero_iff,Prod.norm_def,norm_zero]
      exact max_le hρ.le (mem_ball_zero_iff.mp hy).le
    filter_upwards [supp] with p hp nz
    rw [E.twoHoleOneTagIncrement_eq_increment hn (green j) X Y y]
    exact (abs_sub _ _).trans (add_le_add
      (hBd _ hxy _ (mem_twoHoleExteriorSet_of_mem_twoHoleSupport (hp nz)))
      (hBs y (ball_subset_closedBall hy)))
  · intro d L hL a r n rep
    have dom : TwoHoleFormDomain X Y (2*s/(l:ℝ)) ξ := (Q.mem_domain_iff _).mpr ⟨t,eq⟩
    have hρinj : ρ ≤ greenInjectivityRadius S := by
      have h := lad.fits
      linarith
    have cont := (E.continuousOn_twoHoleBMultiplier (T.two j) (green j) c R s Fm
      hFm.continuousOn hFmeq).mono (ball_subset_ball hρ₂.le)
    have he := E.testedEquation_instance_of_mask_width (T.two j) (hN' := hn) (green j)
      c R hs hb le hρ (twoHoleSiteCharge_cellPoint M l hl c)
      (twoHoleSiteCharge_cellPoint_nucleus M l hl T.p) hρinj hcR Q
      (lad.cut 0) (lad.core 0).1 (lad.core 0).2 cont hBd hBs d a fixed ⟨_,hb,dom⟩
    refine ⟨?_,he.2.mono_set (ball_subset_ball hL)⟩
    exact scalar_rep (d := d) (ζ := M.charge T.p.1)
      (u := E.twoHoleTestedScalar (T.two j) c R d a ξ)
      (q := fun z => E.twoHoleRegularFormPair hn (green j) X Y Z (M.charge T.p.1) 0 z.2 ξ
        (E.twoHolePhysicalSmoothMask c R (2*s)
          (E.twoHoleHarmonicCoeff (T.two j) c R d a ‖z.1‖ z.2)))
      (b := E.twoHoleTestedBSource (T.two j) (green j) c R s d a ξ) he.1 hL rep

end CFinalGDRetained
end ThermalCrystals.Ground
