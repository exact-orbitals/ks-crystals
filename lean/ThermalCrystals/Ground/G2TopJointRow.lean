import ThermalCrystals.Ground.G2TopReceiverSlice
import ThermalCrystals.Ground.TwoHoleJointRepresentative
import ThermalCrystals.Ground.TwoHoleShellRatesChartCutoff

/-! # Joint representatives of the top physical X derivatives -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open DyadicAssembly
open private localJetIntegral_word_le from ThermalCrystals.Ground.TwoHoleShellRatesChartCutoff

variable {n : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

/-- Uncurry on the restricted product and extend just this row by zero.
Its full-space cost is the exact integral on the open X ball. -/
theorem g2_top_joint_row {r s : ℝ}
    {G : Space n → Lp K 2 ((volume : Measure Phys).restrict (ball 0 s))}
    (hG : MemLp G 2 (volume.restrict (ball 0 r))) :
    ∃ f : Space n × Phys → K, MemLp f 2 volume ∧
      (∫ z, ‖f z‖^2) = (∫ X in ball (0 : Space n) r, ‖G X‖^2) ∧
      (∀ᵐ X ∂(volume : Measure (Space n)).restrict (ball 0 r),
        ⇑(G X) =ᵐ[volume.restrict (ball 0 s)] fun y => f (X,y)) ∧
      ∀ z, z ∉ ball (0 : Space n) r ×ˢ ball (0 : Phys) s → f z = 0 := by
  classical
  let μ := (volume : Measure (Space n)).restrict (ball 0 r)
  let ν := (volume : Measure Phys).restrict (ball 0 s)
  let U := ball (0 : Space n) r ×ˢ ball (0 : Phys) s
  have hU : MeasurableSet U := measurableSet_ball.prod measurableSet_ball
  have hprod : (volume : Measure (Space n × Phys)).restrict U = μ.prod ν := by
    dsimp only [U,μ,ν]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  obtain ⟨u,_,hu,hu₀⟩ := JointRepresentative.uncurry_exists (hG.toLp G)
  have he : ∀ᵐ X ∂μ, ⇑(G X) =ᵐ[ν] fun y => u (X,y) := by
    filter_upwards [hu₀,hG.coeFn_toLp] with X hx hx'
    rw [← hx']
    exact hx
  have hm : MemLp (U.indicator u) 2 volume := by
    rw [memLp_indicator_iff_restrict hU.nullMeasurableSet,hprod]
    exact hu
  refine ⟨U.indicator u,hm,?_,?_,fun _ hz => indicator_of_notMem hz _⟩
  · have hind : (fun z => ‖U.indicator u z‖^2) = U.indicator (fun z => ‖u z‖^2) := by
      funext z
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz,indicator_of_mem hz]
      · rw [indicator_of_notMem hz,indicator_of_notMem hz,norm_zero]; norm_num
    rw [hind,integral_indicator hU,hprod]
    obtain ⟨_,hcost,hread⟩ := g2_top_slice_mass hu
    refine hcost.symm.trans (integral_congr_ae ?_)
    filter_upwards [he,hread] with X hx hx'
    have hs : g2TopSlice ν (fun y => u (X,y)) = G X := Lp.ext (hx'.trans hx.symm)
    exact congrArg (fun v : Lp K 2 ν => ‖v‖^2) hs
  · filter_upwards [he,ae_restrict_mem measurableSet_ball] with X hx hX
    filter_upwards [hx,ae_restrict_mem measurableSet_ball] with y hy hY
    exact hy.trans (indicator_of_mem (show (X,y) ∈ U from ⟨hX,hY⟩) u).symm

/-- Read the cost of a specified ordered word out of the common top row.
The lower derivatives of the jet need no quantitative estimate here. -/
theorem g2_top_joint_word {p : ℕ} {r s C : ℝ}
    {G : List (Fin n) → Space n → Lp K 2 ((volume : Measure Phys).restrict (ball 0 s))}
    (hG : IsHilbertSobolevJetOn (ball 0 r) p G)
    (hC : localJetIntegral (ball 0 r) G p [] ≤ C)
    (w : List (Fin n)) (hw : w.length = p) :
    ∃ f : Space n × Phys → K, MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ C ∧
      ∀ᵐ X ∂(volume : Measure (Space n)).restrict (ball 0 r),
        ⇑(G w X) =ᵐ[volume.restrict (ball 0 s)] fun y => f (X,y) := by
  obtain ⟨f,hf,he,hread,_⟩ := g2_top_joint_row (hG.memLp w hw.le)
  have h := localJetIntegral_word_le (ball 0 r) G w []
  rw [List.append_nil,hw,localJetIntegral] at h
  exact ⟨f,hf,he.le.trans (h.trans hC),hread⟩

end ThermalCrystals.Ground
