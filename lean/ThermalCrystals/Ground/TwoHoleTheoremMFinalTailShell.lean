import ThermalCrystals.Ground.TwoHoleTheoremMFinalTailLocal

/-! # Jointly measurable receiver jets from individual annular 2B (`twoHole_conormal_tail_2B_statement`) witnesses -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology

namespace ThermalCrystals.Ground
open private cuspGaugeJet cuspGauge cuspDirection cuspDirectionDerivative
  invNorm_ball_bound cuspGaugeJet_on_ball from ThermalCrystals.Ground.TwoHoleLogShellTrace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem shell_version {r s : ℝ} (f : Phys × Phys → H)
    (shell : ∀ t : ℝ, 0 < t → t ≤ r/2 → MemLp f 2 (volume.restrict
      ({x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t} ×ˢ ball 0 s))) :
    ∃ v : Phys × Phys → H, StronglyMeasurable v ∧
      ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
        ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), f (x,y) = v (x,y) := by
  let O : Set (Phys × Phys) := (ball (0 : Phys) r \ {0}) ×ˢ ball 0 s
  have op : IsOpen O := (isOpen_ball.sdiff isClosed_singleton).prod isOpen_ball
  have lc : LocallyIntegrableOn f O volume := by
    intro z hz
    have hx : 0 < ‖z.1‖ := norm_pos_iff.mpr hz.1.2
    have xr := mem_ball_zero_iff.mp hz.1.1
    let t := min ‖z.1‖ (r/2)
    have p : 0 < t := lt_min hx (by linarith)
    have left : t/2 < ‖z.1‖ := (half_lt_self p).trans_le (min_le_left _ _)
    have right : ‖z.1‖ < 2*t := by
      have u : ‖z.1‖/2 < t := lt_min (half_lt_self hx) (by linarith)
      linarith
    let D := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t} ×ˢ ball (0 : Phys) s
    have oD : IsOpen D := ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).prod isOpen_ball
    have loc : LocallyIntegrableOn f D volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((shell t p (min_le_right _ _)).locallyIntegrable (by norm_num))
    have mem : z ∈ D := ⟨⟨left,right⟩,hz.2⟩
    have near := loc z mem
    rw [nhdsWithin_eq_nhds.mpr (oD.mem_nhds mem)] at near
    obtain ⟨A, hA, ok⟩ := near
    exact ⟨A, nhdsWithin_le_nhds hA, ok⟩
  have sm := lc.aestronglyMeasurable
  refine ⟨sm.mk f, sm.stronglyMeasurable_mk, ?_⟩
  have joint : ∀ᵐ x ∂((volume : Measure Phys).prod (volume : Measure Phys)), x ∈ O → f x = sm.mk f x :=
    (ae_restrict_iff' op.measurableSet).mp sm.ae_eq_mk
  have ne : ∀ᵐ x ∂(volume : Measure Phys), x ≠ 0 := by
    simp [ae_iff]
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [ne, Measure.ae_ae_of_ae_prod joint] with x nx ex hx
  rw [ae_restrict_iff' measurableSet_ball]
  exact ex.mono fun _ ey hy => ey ⟨⟨hx,nx⟩,hy⟩

set_option maxHeartbeats 1500000 in
/-- Select measurable representatives only after the T2 shell budget
has been supplied. Undo the gauge with the very same LogShellTrace formula on
all slices, so the receiver derivatives are jointly measurable. -/
theorem theoremM_tail_measurable {r s : ℝ} (hs : 0 < s) (ζ : ℝ)
    (U : List (Fin 3) → Phys × Phys → H)
    (jets : ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
      IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (fun w y => U w (x,y)))
    (shell : ∀ w : List (Fin 3), w.length ≤ 2 →
      ∀ t : ℝ, 0 < t → t ≤ r/2 → MemLp (U w) 2 (volume.restrict
        ({x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t} ×ˢ ball 0 s))) :
    ∃ V : Phys → List (Fin 3) → Phys → H,
      (∀ w, StronglyMeasurable (fun z : Phys × Phys => V z.1 w z.2)) ∧
      ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
        (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
          V x [] y = Real.exp (-ζ * ‖y‖) • U [] (x,y)) ∧
        IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (V x) := by
  have each (w : List (Fin 3)) : ∃ v : Phys × Phys → H, StronglyMeasurable v ∧
      ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
        w.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), U w (x,y) = v (x,y) := by
    by_cases hw : w.length ≤ 2
    · obtain ⟨v,m,e⟩ := shell_version (U w) (shell w hw)
      exact ⟨v,m,e.mono fun _ h _ => h⟩
    · exact ⟨fun _ => 0, stronglyMeasurable_const, .of_forall fun _ h => (hw h).elim⟩
  choose v sm ev using each
  let J := fun (x : Phys) w (y : Phys) => v w (x,y)
  let T := fun x => cuspGaugeJet (cuspGauge (-ζ)) cuspDirection cuspDirectionDerivative (-ζ) (J x)
  refine ⟨T, ?_, ?_⟩
  · have mg : StronglyMeasurable (fun z : Phys × Phys => cuspGauge (-ζ) z.2) :=
      (show Continuous (fun z : Phys × Phys => cuspGauge (-ζ) z.2) by
        unfold cuspGauge; fun_prop).stronglyMeasurable
    have md (i : Fin 3) : Measurable (fun z : Phys × Phys => cuspDirection i z.2) :=
      ((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).continuous.measurable.comp measurable_snd).div
        measurable_snd.norm
    have mdd (i j : Fin 3) : Measurable (fun z : Phys × Phys => cuspDirectionDerivative i j z.2) :=
      (measurable_const.sub ((md i).mul (md j))).div measurable_snd.norm
    have m (i : Fin 3) : StronglyMeasurable (fun z : Phys × Phys => -ζ * cuspDirection i z.2) :=
      (measurable_const.mul (md i)).stronglyMeasurable
    have g (w : List (Fin 3)) := mg.smul (sm w)
    intro w
    cases w with
    | nil => exact g []
    | cons i w =>
      cases w with
      | nil => exact (g [i]).add ((m i).smul (g []))
      | cons j w =>
        have h : Measurable (fun z : Phys × Phys =>
            -ζ * cuspDirectionDerivative j i z.2 + (-ζ)^2 * cuspDirection j z.2 * cuspDirection i z.2) :=
          (measurable_const.mul (mdd j i)).add ((measurable_const.mul (md j)).mul (md i))
        exact (((g [i,j]).add ((m i).smul (g [j]))).add
          ((m j).smul (g [i]))).add (h.stronglyMeasurable.smul (g []))
  · obtain ⟨_,_,hardy⟩ := invNorm_ball_bound.{u} hs
    filter_upwards [jets, ae_all_iff.mpr ev] with x j ex
    have hj : IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (J x) :=
      theoremM_local_jet_congr isOpen_ball j ex
    have hi := hardy (hj.memLp [] (by simp)) (fun i => hj.memLp [i] (by simp)) (hj.weak [] (by simp))
    refine ⟨?_, cuspGaugeJet_on_ball hs (-ζ) (J x) hj hi.1⟩
    filter_upwards [ex [] (by simp)] with y ey
    exact congrArg (fun a : H => Real.exp (-ζ * ‖y‖) • a) ey.symm

end ThermalCrystals.Ground
