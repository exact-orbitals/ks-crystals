import ThermalCrystals.Ground.AxisBootstrapTrace

/-! # Axial expansion for the physical two-pole distributional equation -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.AxisBootstrap

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Fixed homogeneous harmonic polynomials of the physical solution and the
consequence of an axial bound. Their actual mollified jets converge in norm. -/
structure RadialHarmonicExpansion (u : Chart d → E) (β : ℝ) (m : ℕ)
    (P : FormalMultilinearSeries ℝ (Chart d) E) : Prop where
  coefficients : ∃ L : ℝ, 0<L ∧ Coefficients (dyadicAverage L u) P β m
  radial : ∀ k≤m, TagRadialOn (homogeneousTerm P k) univ
  harmonic : ∀ k≤m, ∀ z, cartesianLaplacian (homogeneousTerm P k) z=0
  remainder : (fun z => u z-polynomial P m z) =o[𝓝 0] fun z => radius z^β
  axial : ∀ {α : ℝ}, β≤α → ((fun y : Dim 1 => u (0,y)) =O[𝓝 0] fun y => ‖y‖^α) →
    (∀ k≤m, ∀ z, homogeneousTerm P k z=0) ∧ u =o[𝓝 0] fun z => radius z^β

omit [CompleteSpace E] in
private theorem localize {u f : Chart d → E} {L R q p h a b c : ℝ} (hL : 0<L) (hR : 0<R)
    (eqn : WeakPoissonOn (ball 0 L) u f) (cont : ContinuousOn u (ball 0 L))
    (meas : AEStronglyMeasurable f (volume.restrict (ball 0 L))) (src : SourceOn f q p h a b c R)
    (hq : 0≤q) (hp : 0≤p) (hh : 0≤h) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    ∃ l : ℝ, 0<l ∧ ball (0:Chart d) l⊆ball 0 L ∧ WeakPoissonOn (ball 0 l) u f ∧
      IntegrableOn u (ball 0 l) ∧ IntegrableOn f (ball 0 l) := by
  let l := min L R/2
  have hmin := lt_min hL hR
  have hl : 0<l := half_pos hmin
  have hlL : l<L := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hlR : l≤R := (half_lt_self hmin).le.trans (min_le_right _ _)
  have hsub := ball_subset_ball (x := (0:Chart d)) hlL.le
  have hcl := closedBall_subset_ball (x := (0:Chart d)) hlL
  refine ⟨l,hl,hsub,?_,((cont.mono hcl).integrableOn_compact (isCompact_closedBall 0 l)).mono_set ball_subset_closedBall,?_⟩
  · intro φ hφ hc' hs
    have H := eqn φ hφ hc' (hs.trans hsub)
    have outside {g : Chart d → ℝ} (hg : tsupport g⊆ball 0 l) (F : Chart d→ E) (w : Chart d) (hw : w∉ball 0 l) :
        g w • F w=0 := by rw [image_eq_zero_of_notMem_tsupport (fun h => hw (hg h)),zero_smul]
    rw [setIntegral_replace hsub (outside ((laplacian_tsupport φ).trans hs) u),setIntegral_replace hsub (outside hs f)] at H
    exact H
  · exact (weighted_source_mass hl le_rfl (by simpa using hl.le : ‖(0:Chart d)‖≤l) hq hp hh ha hb hc
      (meas.mono_measure (Measure.restrict_mono_set _ hsub))
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hlR) src)).1

private theorem assemble {u f : Chart d → E} {l β : ℝ} {m : ℕ} {P : FormalMultilinearSeries ℝ (Chart d) E}
    (hl : 0<l) (hmβ : (m:ℝ)≤β) (top : (m:ℝ)<β ∨ P m=0)
    (eqn : WeakPoissonOn (ball 0 l) u f) (hu : IntegrableOn u (ball 0 l)) (hf : IntegrableOn f (ball 0 l))
    (cont : ContinuousOn u (ball 0 l)) (radial : TagRadialOn u (ball 0 l)) (src : VanishingBudget f β)
    (hP : Coefficients (dyadicAverage l u) P β m)
    (expansion : (fun z => u z-polynomial P m z) =o[𝓝 0] fun z => radius z^β) : RadialHarmonicExpansion u β m P := by
  have rad k (hk : k≤m) := hP.homogeneousTerm_tagRadial hu hk radial
  have harm k (hk : k≤m) := eqn.harmonic_coefficient hl hmβ hf cont src expansion hk
  exact ⟨⟨l,hl,hP⟩,rad,harm,expansion,fun ha ht => axis_removes_expansion ha hmβ top expansion rad harm ht⟩

omit [CompleteSpace E] in
private theorem bounded_source (Z ζ : ℝ) (u g W : Chart d → E) {q p h A B C : ℝ}
    (hu : ∀ᶠ z in 𝓝 0, ‖u z‖≤A*radius z^q) (hg : ∀ᶠ z in 𝓝 0, ‖g z‖≤B*radius z^p)
    (hw : ∀ᶠ z in 𝓝 0, ‖W z‖≤C*(radius z^h*poles z)) :
    ∃ R : ℝ, 0<R ∧ SourceOn (physicalSource Z ζ u g W) q p h ((|Z|+|ζ|)*A) B C R := by
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (hu.and (hg.and hw))
  refine ⟨R,hR,physicalSource_on Z ζ u g W ?_ ?_ ?_⟩
  · exact ae_restrict_of_forall_mem measurableSet_ball fun z hz => (hball hz).1
  · exact ae_restrict_of_forall_mem measurableSet_ball fun z hz => (hball hz).2.1
  · exact ae_restrict_of_forall_mem measurableSet_ball fun z hz => by simpa only [mul_assoc] using (hball hz).2.2

/-- Noncritical axis bootstrap. The equation is tested against arbitrary
compact smooth functions. The three input bounds are on the fields themselves. -/
theorem physical_noncritical {u g W : Chart d → E} {L β q p h : ℝ} (Z ζ : ℝ) (hL : 0<L)
    (m : ℕ) (hlo : (m:ℝ)<β) (hhi : β<(m+1:ℕ))
    (eqn : WeakPoissonOn (ball 0 L) u (physicalSource Z ζ u g W))
    (cont : ContinuousOn u (ball 0 L)) (radial : TagRadialOn u (ball 0 L))
    (meas : AEStronglyMeasurable (physicalSource Z ζ u g W) (volume.restrict (ball 0 L)))
    (hq : 0≤q) (hp : 0≤p) (hh : 0≤h) (hβq : β<q+1) (hβp : β<p+2) (hβh : β<h+1)
    (hu : u =O[𝓝 0] fun z => radius z^q) (hg : g =O[𝓝 0] fun z => radius z^p)
    (hw : W =O[𝓝 0] fun z => radius z^h*poles z) :
    ∃ P : FormalMultilinearSeries ℝ (Chart d) E, RadialHarmonicExpansion u β m P := by
  obtain ⟨A,hA,Hu⟩ := hu.exists_pos
  obtain ⟨B,hB,Hg⟩ := hg.exists_pos
  obtain ⟨C,hC,Hw⟩ := hw.exists_pos
  obtain ⟨R,hR,src⟩ := bounded_source Z ζ u g W
    (by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg _) _)] using Hu.bound)
    (by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg _) _)] using Hg.bound)
    (by simpa only [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (radius_nonneg _) _) (poles_nonneg _))] using Hw.bound)
  have hA' : 0≤(|Z|+|ζ|)*A := by positivity
  obtain ⟨l,hl,sub,eqL,ui,fi⟩ := localize hL hR eqn cont meas src hq hp hh hA' hB.le hC.le
  obtain ⟨P,hP,hexp⟩ := eqL.noncritical_expansion hl ((Nat.cast_nonneg _).trans_lt hlo) m hlo hhi
    ui fi (cont.mono sub) src hq hp hh hA' hB.le hC.le hR hβq hβp hβh
  exact ⟨P,assemble hl hlo.le (.inl hlo) eqL ui fi (cont.mono sub) (fun x x' y hxy => radial x x' y (sub hxy))
    (src.vanishingBudget hq hp hh hA' hB.le hC.le hR hβq hβp hβh) hP hexp⟩

/-- Odd critical axis bootstrap. A regular little-o source suffices at a
positive even degree, and all even homogeneous coefficients vanish. -/
theorem physical_critical {u g W : Chart d → E} {L q h : ℝ} (Z ζ : ℝ) (hL : 0<L) (m : ℕ)
    (hm : 0<m) (hev : Even m) (eqn : WeakPoissonOn (ball 0 L) u (physicalSource Z ζ u g W))
    (cont : ContinuousOn u (ball 0 L)) (radial : TagRadialOn u (ball 0 L))
    (odd : ∀ z∈ball 0 L, u (-z) = -u z)
    (meas : AEStronglyMeasurable (physicalSource Z ζ u g W) (volume.restrict (ball 0 L)))
    (hq : 0≤q) (hh : 0≤h) (hmq : (m:ℝ)<q+1) (hmh : (m:ℝ)<h+1)
    (hu : u =O[𝓝 0] fun z => radius z^q) (hg : g =o[𝓝 0] fun z => radius z^((m:ℝ)-2))
    (hw : W =O[𝓝 0] fun z => radius z^h*poles z) :
    ∃ P : FormalMultilinearSeries ℝ (Chart d) E, RadialHarmonicExpansion u m m P ∧ ∀ k≤m, Even k → P k=0 := by
  obtain ⟨A,hA,Hu⟩ := hu.exists_pos
  obtain ⟨C,hC,Hw⟩ := hw.exists_pos
  have h2 : 2≤m := by obtain ⟨j,hj⟩ := hev; omega
  have hp : 0≤(m:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast h2)
  have hA' : 0≤(|Z|+|ζ|)*A := by positivity
  have all (B : ℝ) (hB : 0<B) :
      ∃ a c R : ℝ, 0≤a ∧ 0≤c ∧ 0<R ∧ SourceOn (physicalSource Z ζ u g W) q ((m:ℝ)-2) h a B c R := by
    obtain ⟨R,hR,H⟩ := bounded_source Z ζ u g W
      (by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg _) _)] using Hu.bound)
      (by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg _) _)] using hg.bound hB)
      (by simpa only [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (radius_nonneg _) _) (poles_nonneg _))] using Hw.bound)
    exact ⟨_,_,R,hA',hC.le,hR,H⟩
  obtain ⟨a,c,R,ha,hc,hR,H⟩ := all 1 one_pos
  obtain ⟨l,hl,sub,eqL,ui,fi⟩ := localize hL hR eqn cont meas H hq hp hh ha zero_le_one hc
  obtain ⟨P,hP,even,hexp⟩ := eqL.critical_expansion hl m hm hev ui fi (cont.mono sub) (fun z hz => odd z (sub hz))
    hq hp hh hmq (by ring) hmh all
  exact ⟨P,assemble hl le_rfl (.inr (even m le_rfl hev)) eqL ui fi (cont.mono sub)
    (fun x x' y hxy => radial x x' y (sub hxy)) (vanishingBudget_critical hq hp hh hmq (by ring) hmh all) hP hexp,even⟩

end ThermalCrystals.Ground.AxisBootstrap
