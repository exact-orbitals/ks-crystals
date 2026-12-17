import ThermalCrystals.QuotientHarmonicDecayScale
import ThermalCrystals.QuotientHarmonicDecaySobolev

/-! Small-ball oscillation of a harmonic function on the unit physical ball. -/
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace Laplacian
noncomputable section
namespace ThermalCrystals.HarmonicDecay
open CoulombSystems AdjointCoulomb RealAnalysis.H1

local notation "b" => ball (0 : Phys) (3/4 : ℝ)
private def bump : ContDiffBump (0 : Phys) := ⟨1/2,5/8,by norm_num,by norm_num⟩
private theorem bump_test : (bump : Phys → ℝ) ∈ testFns b :=
  ⟨bump.contDiff, bump.hasCompactSupport,by rw [bump.tsupport_eq]; exact closedBall_subset_ball (by norm_num [bump])⟩

theorem field_norm_le {μ : Measure Phys} {D : Fin 3 → Phys → ℝ} (hd : ∀ i, MemLp (D i) 2 μ) :
    lpNorm (Interior.derivativeField D) 2 μ ≤ ∑ i, lpNorm (D i) 2 μ := by
  let Y (i : Fin 3) (x : Phys) := D i x • (EuclideanSpace.single i 1 : Phys)
  have hy i : MemLp (Y i) 2 μ := (hd i).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1:ℝ) : Phys))
  have he i : lpNorm (Y i) 2 μ = lpNorm (D i) 2 μ := by
    rw [←toReal_eLpNorm,←toReal_eLpNorm,eLpNorm_congr_norm_ae (g := D i) (hy i).aestronglyMeasurable (hd i).aestronglyMeasurable]
    filter_upwards with x
    simp [Y,norm_smul]
  have hv : Interior.derivativeField D = ∑ i, Y i := by ext x; simp [Interior.derivativeField,Y,Finset.sum_apply]
  rw [hv]
  exact (lpNorm_sum_le (fun i _ => hy i) (by norm_num)).trans_eq (Finset.sum_congr rfl fun i _ => he i)

private theorem lpNorm_ind {f : Phys → ℝ} : lpNorm ((b).indicator f) 2 volume = lpNorm f 2 (volume.restrict b) := by
  rw [←toReal_eLpNorm,←toReal_eLpNorm,eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]

private theorem localized_sobolev :
    ∃ A ≥ (0:ℝ), ∀ {u : Phys → ℝ} {D : Fin 3 → Phys → ℝ},
      (∀ i, HasWeakPartialOn u (D i) b i) →
      eLpNorm (fun x=>bump x*(b).indicator u x) 6 volume ≤
        ENNReal.ofReal (A*(lpNorm u 2 (volume.restrict b) + ∑ i, lpNorm (D i) 2 (volume.restrict b))) := by
  obtain ⟨S,hS,hs⟩ := sobolev_compact_h1
  obtain ⟨A,hA,ha⟩ := smooth_cutoff_bounds bump.contDiff bump.hasCompactSupport
  refine ⟨S*A,mul_nonneg hS hA.le,?_⟩
  intro u D h
  let v := (b).indicator u
  let G := Interior.derivativeField fun i => (b).indicator (D i)
  have hv : MemLp v 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (h 0).1
  have hi i : MemLp ((b).indicator (D i)) 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (h i).2.1
  have hg : MemLp G 2 volume := Interior.field_mem hi
  have hGb := field_norm_le hi
  simp only [lpNorm_ind] at hGb
  have hvb : lpNorm v 2 volume = _ := lpNorm_ind (f := u)
  have hχ := bump.continuous.aestronglyMeasurable (μ := volume)
  have hgrad := (LocalH1.continuous_gradient bump.contDiff).aestronglyMeasurable (μ := volume)
  obtain ⟨h₁,hb₁⟩ := l2_norm_bound hg (hχ.smul hg.aestronglyMeasurable) hA.le
    (fun x => by change ‖bump x • G x‖ ≤ _; rw [norm_smul]; exact mul_le_mul_of_nonneg_right (ha x).1 (norm_nonneg _))
  obtain ⟨h₂,hb₂⟩ := l2_norm_bound hv (hv.aestronglyMeasurable.smul hgrad) hA.le
    (fun x => by change ‖v x • gradient (bump : Phys → ℝ) x‖ ≤ _; rw [norm_smul,mul_comm]; exact mul_le_mul_of_nonneg_right (ha x).2.1 (norm_nonneg _))
  simp only [Lp.norm_toLp,toReal_eLpNorm] at hb₁ hb₂
  have hz := hs (Interior.cutoff_local_h1 isOpen_ball h bump_test) (bump.hasCompactSupport.mul_right)
  refine hz.trans (ENNReal.ofReal_le_ofReal ?_)
  have ht := lpNorm_add_le h₁ (g := fun x => v x • gradient (bump : Phys → ℝ) x) (by norm_num)
  change lpNorm (fun x => bump x • G x + v x • gradient (bump : Phys → ℝ) x) 2 volume ≤ _ at ht
  have hsum := ht.trans (add_le_add hb₁ hb₂)
  rw [hvb] at hsum
  calc
    _ ≤ S*(A*lpNorm G 2 volume + A*lpNorm u 2 (volume.restrict b)) := mul_le_mul_of_nonneg_left hsum hS
    _ ≤ _ := by dsimp [G]; nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGb hA.le) hS]

private theorem bump_local {θ : ℝ} (hθ : θ ≤ 1/4) {x : Phys} (hx : x ∈ ball 0 θ) :
    bump x = 1 ∧ gradient (bump : Phys → ℝ) x = 0 := by
  have hx' : x ∈ ball (0:Phys) (1/2 : ℝ) := ball_subset_ball (by linarith) hx
  have he : (bump : Phys → ℝ) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
    exact bump.one_of_mem_closedBall (ball_subset_closedBall hy)
  refine ⟨he.eq_of_nhds,?_⟩
  rw [gradient,he.fderiv_eq]; simp

private theorem small_volume {θ : ℝ} (hθ : 0 < θ) :
    (volume (ball (0:Phys) θ)).toReal ^ (1/3 : ℝ) =
      θ * (volume (ball (0:Phys) 1)).toReal ^ (1/3 : ℝ) := by
  rw [volume.addHaar_ball_of_pos _ hθ,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast θ 3, ← Real.rpow_mul hθ.le]
  norm_num

private theorem small_l2 {θ : ℝ} (hθ : 0 < θ) {f : Phys → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : eLpNorm f 6 volume ≤ ENNReal.ofReal K) :
    lpNorm f 2 (volume.restrict (ball 0 θ)) ≤ K*(θ*(volume (ball (0:Phys) 1)).toReal ^ (1/3:ℝ)) := by
  let μ := (volume : Measure Phys).restrict (ball 0 θ)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ) (f := f) (p := 2) (q := 6) (by norm_num) (by norm_num)
  have he : (1 / (2:ℝ≥0∞).toReal - 1 / (6:ℝ≥0∞).toReal) = (1/3:ℝ) := by norm_num
  rw [he,show μ univ = volume (ball (0:Phys) θ) by simp [μ]] at h
  have hb : eLpNorm f 6 μ ≤ ENNReal.ofReal K := (eLpNorm_mono_measure f Measure.restrict_le_self).trans hf
  have hh := h.trans (mul_le_mul_left hb _)
  have hfin : ENNReal.ofReal K * volume (ball (0:Phys) θ) ^ (1/3:ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num : 0 ≤ (1/3:ℝ)) measure_ball_lt_top.ne)
  simpa only [toReal_eLpNorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal hK,←ENNReal.toReal_rpow,small_volume hθ] using ENNReal.toReal_mono hfin hh

private theorem local_ident {θ : ℝ} (ht : θ ≤ 1/4) (u : Phys → ℝ) :
    (fun x => bump x*(b).indicator u x) =ᵐ[volume.restrict (ball 0 θ)] u := by
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hb : x ∈ b := ball_subset_ball (by linarith) hx
  simp only [(bump_local ht hx).1,indicator_of_mem hb,one_mul]

theorem lpNorm_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure Phys} {p : ℝ≥0∞}
    {f g : Phys → E} (h : f =ᵐ[μ] g) : lpNorm f p μ = lpNorm g p μ := by
  simp only [← toReal_eLpNorm,eLpNorm_congr_ae h]

private theorem local_l2_gain :
    ∃ A ≥ (0:ℝ), ∀ {u : Phys → ℝ} {D : Fin 3 → Phys → ℝ},
      (∀ i, HasWeakPartialOn u (D i) b i) → ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/4 →
      lpNorm u 2 (volume.restrict (ball 0 θ)) ≤
      A*θ*(lpNorm u 2 (volume.restrict b) + ∑ i, lpNorm (D i) 2 (volume.restrict b)) := by
  obtain ⟨A,hA,hb⟩ := localized_sobolev
  let V := (volume (ball (0:Phys) 1)).toReal ^ (1/3:ℝ)
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨A*V,mul_nonneg hA hV,?_⟩
  intro u D h θ hθ ht
  rw [←lpNorm_ae (local_ident ht u)]
  exact (small_l2 hθ (mul_nonneg hA (add_nonneg lpNorm_nonneg (Finset.sum_nonneg fun _ _ => lpNorm_nonneg))) (hb h)).trans_eq (by dsimp [V];ring)

private theorem local_poincare {u : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (h : ∀ i, HasWeakPartialOn u (D i) b i) {θ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1/4) :
    lpNorm (fun x => u x - ⨍ y in ball 0 θ, u y) 2 (volume.restrict (ball 0 θ)) ≤
    4*θ*lpNorm (Interior.derivativeField D) 2 (volume.restrict (ball 0 θ)) := by
  have hu := local_ident ht u
  have hav := average_congr hu
  have hG : (fun x => bump x • Interior.derivativeField (fun i => (b).indicator (D i)) x + (b).indicator u x • gradient (bump : Phys → ℝ) x)
      =ᵐ[volume.restrict (ball 0 θ)] Interior.derivativeField D := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hb : x ∈ b := ball_subset_ball (by linarith) hx
    simp [(bump_local ht hx).1,(bump_local ht hx).2,Interior.derivativeField,indicator_of_mem hb]
  have hlo := weak_ball_poincare (Interior.cutoff_local_h1 isOpen_ball h bump_test)
    bump.hasCompactSupport.mul_right (0:Phys) hθ.le
  rw [lpNorm_ae hG,hav] at hlo
  rw [lpNorm_ae (hu.mono (fun x hx => congrArg (fun z => z - ⨍ y in ball 0 θ, u y) hx))] at hlo
  exact hlo

private theorem unit_h2 : ∃ K > (0:ℝ), ∀ f : Phys → ℝ,
    MemLp f 2 (volume.restrict (ball 0 1)) → harmonicOnBall f 0 1 →
    ∃ d : H2Data f b, d.norm ≤ K*lpNorm f 2 (volume.restrict (ball 0 1)) := by
  let charge : Fin 0 → ℝ := fun _ => 0
  let poles : Fin 0 → Phys := fun _ => 0
  obtain ⟨K,hK,hreg⟩ := adjoint_interior_h2_real charge poles 0 0 0 (3/4) (7/8) 1
    (by norm_num) (by norm_num) (closedBall_subset_ball (by norm_num)) (closedBall_subset_ball (by norm_num))
  refine ⟨K,hK,?_⟩
  intro f hf hh
  have hzero : MemLp (fun _ : Phys => (0:ℝ)) 2 (volume.restrict (ball 0 1)) := MemLp.zero
  have hharm : HasHamiltonianOn (finiteCoulomb charge poles) f (fun _ => 0) (ball 0 1) := by
    apply HasHamiltonianOn.of_test_operator charge poles isOpen_ball hf hzero
    intro φ hφ hc hs
    simp only [hamiltonianTest,finiteCoulomb,Finset.univ_eq_empty,Finset.sum_empty,zero_mul,add_zero,
      smul_eq_mul,mul_zero,integral_zero,mul_assoc,integral_const_mul,hh φ ⟨hφ,hc,hs⟩]
  obtain ⟨d,hd⟩ := hreg f _ hf hzero hharm
  have h0 : lpNorm (fun _ : Phys => (0:ℝ)) 2 (volume.restrict (ball 0 1)) = 0 := lpNorm_zero _ _
  exact ⟨d,by simpa only [Lp.norm_toLp,toReal_eLpNorm,h0,add_zero] using hd⟩

/-- Scale gain in the unnormalized L² oscillation on concentric unit subballs. -/
theorem unit_harmonic_decay : ∃ C > (0:ℝ), ∀ {f : Phys → ℝ},
    MemLp f 2 (volume.restrict (ball 0 1)) → harmonicOnBall f 0 1 →
    ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/4 →
    lpNorm (fun x => f x - ⨍ y in ball 0 θ, f y) 2 (volume.restrict (ball 0 θ)) ≤
      C*θ^2*lpNorm f 2 (volume.restrict (ball 0 1)) := by
  obtain ⟨K,hK,hr⟩ := unit_h2
  obtain ⟨A,hA,ha⟩ := local_l2_gain
  refine ⟨12*(A+1)*K,by positivity,?_⟩
  intro f hf hh θ hθ ht
  obtain ⟨d,hd⟩ := hr f hf hh
  have he (i : Fin 3) : lpNorm (d.first i) 2 (volume.restrict b) +
      (∑ j, lpNorm (d.second i j) 2 (volume.restrict b)) ≤ d.norm := by
    unfold H2Data.norm
    simp only [Lp.norm_toLp,toReal_eLpNorm]
    have h₁ := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => lpNorm (d.first i) 2 (volume.restrict b)) (fun i _ => lpNorm_nonneg) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ∑ j, lpNorm (d.second i j) 2 (volume.restrict b))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => lpNorm_nonneg)) (Finset.mem_univ i)
    linarith [lpNorm_nonneg (f := f) (p := 2) (μ := volume.restrict b)]
  have hi (i : Fin 3) := (ha (d.weak_second i) hθ ht).trans (mul_le_mul_of_nonneg_left (he i) (mul_nonneg hA hθ.le))
  have hnorm := field_norm_le (fun i => (d.firstL2 i).mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith : θ ≤ 3/4)) le_rfl))
  have hsum := (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  have hres := (local_poincare d.weak_first hθ ht).trans (mul_le_mul_of_nonneg_left (hnorm.trans hsum) (by positivity))
  calc
    _ ≤ _ := hres
    _ = (12*A*θ^2)*d.norm := by ring
    _ ≤ (12*A*θ^2)*(K*lpNorm f 2 (volume.restrict (ball 0 1))) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg θ) hK.le) (lpNorm_nonneg (f := f) (p := 2) (μ := volume.restrict (ball 0 1)))]

end ThermalCrystals.HarmonicDecay
