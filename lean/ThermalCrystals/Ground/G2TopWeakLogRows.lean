import ThermalCrystals.Ground.G2TopCurriedDilation
import ThermalCrystals.Ground.G2TopRadialRows
import ThermalCrystals.Ground.G1RungTwoDyadicWeakGlue
import ThermalCrystals.Ground.GenericConormalPhysicalRepresentativeSlice

/-! # The receiver-valued weak log law on the whole open chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal

namespace ThermalCrystals.Ground
open ColumnEngine
open private g1_locallyIntegrableOn_cover g1_dilation_of_open_cover
  from ThermalCrystals.Ground.G1RungTwoDyadicWeakGlue

/-- Local integrability of an unscaled coefficient. Zero extension of
one shell is only used to invoke the full-space sphere profile bound. -/
private theorem g2_top_ang_loc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {R : ℝ} (hR : 0 < R)
    (e : SphIdx) (F : Phys → H)
    (hm : ∀ t : ℝ, 0 < t → t ≤ R/2 → MemLp F 2 (volume.restrict (g1RungTwoAnnulus t))) :
    LocallyIntegrableOn (fun z => angCoeff e F (Real.exp z)) (Iio (Real.log R)) := by
  intro z hz
  have hzR := (Real.exp_lt_exp.mpr (show z < Real.log R from hz)).trans_eq (Real.exp_log hR)
  obtain ⟨m,ht,htR,hlo,hhi,_⟩ := g2_top_shell_selector (Real.exp_pos z) hzR
  let t := dyadicShellRadius (R/2) m
  let I := Ioo (Real.log t - Real.log 2) (Real.log t + Real.log 2)
  have hI (q : ℝ) : q ∈ I ↔ t/2 < Real.exp q ∧ Real.exp q < 2*t := by
    change Real.log t - Real.log 2 < q ∧ q < Real.log t + Real.log 2 ↔ _
    rw [← Real.exp_lt_exp (x := Real.log t - Real.log 2) (y := q),
      ← Real.exp_lt_exp (x := q) (y := Real.log t + Real.log 2),
      Real.exp_sub, Real.exp_add, Real.exp_log (show 0 < t from ht),
      Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm t]
  have hzI : z ∈ I := (hI z).2 ⟨hlo,hhi⟩
  refine ⟨I, mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hzI), ?_⟩
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let O := g1RungTwoAnnulus t
  have hO : MeasurableSet O :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hc : MemLp (O.indicator F) 2 volume :=
    (memLp_indicator_iff_restrict hO.nullMeasurableSet).2 (hm t ht htR)
  let V := hc.toLp (O.indicator F)
  have hV : MemLp (fun x => V x) 2 volume := Lp.memLp V
  have hproj := (sphereCoefficient (H := H) e).comp_memLp'
    (physicalSphereProfile_log_memLp _ (Lp.stronglyMeasurable V) hV (Real.log t))
  refine (hproj.integrable (by norm_num)).congr ?_
  have hs := ae_memLp_sphereSlice (Lp.stronglyMeasurable V)
    ((memLp_two_iff_lintegral hV.aestronglyMeasurable).mp hV)
  have he := ae_exp_of_ae (ae_sphere_of_ae hc.coeFn_toLp)
  filter_upwards [ae_restrict_of_ae (ae_exp_of_ae hs), ae_restrict_of_ae he,
    ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with q hq hq' hqi
  refine (sphereCoefficient_physicalSphereProfile e hq).trans ?_
  unfold angCoeff
  refine integral_congr_ae (hq'.mono fun θ hθ => ?_)
  have hx : Real.exp q • (θ : Phys) ∈ O := by
    change t/2 < ‖Real.exp q • (θ : Phys)‖ ∧ ‖Real.exp q • (θ : Phys)‖ < 2*t
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,norm_eq_of_mem_sphere θ,mul_one]
    exact (hI q).mp hqi
  exact congrArg (Yk e θ • ·) (hθ.trans (indicator_of_mem hx F))

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

private theorem g2_top_legal_scale {R : ℝ} (hR : 0 < R) (m : ℕ) :
    0 < dyadicShellRadius (R/2) m ∧ dyadicShellRadius (R/2) m ≤ R/2 := by
  refine ⟨dyadicShellRadius_pos (half_pos hR) m, ?_⟩
  change R/2 * (1/2 : ℝ)^m ≤ R/2
  exact mul_le_of_le_one_right (half_pos hR).le (pow_le_one₀ (by norm_num) (by norm_num))

/-- The L²-class obtained by projecting a curried physical row equals
the chosen joint projection. Countably many scales suffice even for the
outer part of the log interval. -/
private theorem g2_top_log_read {R s : ℝ} (hR : 0 < R) (k N : ℕ) (a : Fin (2*k+1))
    (κ χ : ℝ) (u : ℕ → Phys × Phys → K)
    (hm : ∀ j ≤ N, ∀ t : ℝ, 0 < t → t ≤ R/2 →
      MemLp (u j) 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s))) :
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    let U := fun i x => g2TopSlice ν (fun y => u i (x,y))
    ∀ j ≤ N, ∀ᵐ z ∂(volume : Measure ℝ), z < Real.log R →
      g1LogLiftTower k a κ (fun _ => 1) χ U j z = g2TopLogRows ν k a κ χ u j z := by
  intro ν U j hj
  let e : SphIdx := ⟨k,a⟩
  have read (i : ℕ) (hi : i ≤ N) :
      ∀ᵐ z ∂(volume : Measure ℝ), z < Real.log R →
        ⇑(angCoeff e (U i) (Real.exp z)) =ᵐ[ν]
          fun y => angCoeff e (fun x => u i (x,y)) (Real.exp z) := by
    let P (r : ℝ) := ⇑(angCoeff e (U i) r) =ᵐ[ν] fun y => angCoeff e (fun x => u i (x,y)) r
    have h (m : ℕ) : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo (dyadicShellRadius (R/2) m / 2)
        (2 * dyadicShellRadius (R/2) m) → P r := by
      obtain ⟨ht,htR⟩ := g2_top_legal_scale hR m
      exact (ae_restrict_iff' measurableSet_Ioo).mp (g2_top_slice_angular ht (hm i hi _ ht htR) e)
    have h' : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0), r < R → P r := by
      filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr h), ae_restrict_mem measurableSet_Ioi]
        with r hr hr0 hrR
      obtain ⟨m,_,_,lo,hi,_⟩ := g2_top_shell_selector hr0 hrR
      exact hr m ⟨lo,hi⟩
    filter_upwards [ae_exp_of_ae h'] with z hz hzR
    exact hz ((Real.exp_lt_exp.mpr hzR).trans_eq (Real.exp_log hR))
  have hall : ∀ᵐ z ∂(volume : Measure ℝ), ∀ i : ℕ, i ≤ N → z < Real.log R →
      ⇑(angCoeff e (U i) (Real.exp z)) =ᵐ[ν]
        fun y => angCoeff e (fun x => u i (x,y)) (Real.exp z) := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ≤ N
    · exact (read i hi).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hi h).elim
  filter_upwards [hall] with z hz hzR
  let c (i : ℕ) := (j.choose i : ℝ) * iteratedDeriv (j-i) (g1LogScalar k κ (fun _ => 1) χ) z
  let A (i : ℕ) := angCoeff e (U i) (Real.exp z)
  let W (i : ℕ) := c i • A i
  let F (y : Phys) := g1LogLiftTower k a κ (fun _ => 1) χ (fun i x => u i (x,y)) j z
  let v := ∑ i ∈ Finset.range (j+1), W i
  have hv : ⇑v =ᵐ[ν] F := by
    have hW (i : ℕ) : ∀ᵐ y ∂ν, i ≤ N →
        W i y = c i • angCoeff e (fun x => u i (x,y)) (Real.exp z) := by
      by_cases hi : i ≤ N
      · filter_upwards [hz i hi hzR, Lp.coeFn_smul (c i) (A i)] with y hy hy' _
        exact hy'.trans (congrArg (c i • ·) hy)
      · exact .of_forall fun _ h => (hi h).elim
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (j+1)) W, ae_all_iff.mpr hW]
      with y hy hy'
    refine hy.trans (Finset.sum_congr rfl fun i hi => ?_)
    exact hy' i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)
  exact Lp.ext (hv.trans (g2TopSlice_coe ((Lp.memLp v).ae_eq hv)).symm)

/-- Transfer a single family of physical shell pairs to the actual
receiver-valued normalized log rows, with either sign. -/
theorem g2_top_weak_log_rows {R s : ℝ} (hR : 0 < R) (k N : ℕ) (a : Fin (2*k+1))
    (κ χ : ℝ) (u : ℕ → Phys × Phys → K)
    (hm : ∀ j ≤ N, ∀ t : ℝ, 0 < t → t ≤ R/2 →
      MemLp (u j) 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s)))
    (hw : ∀ j < N, ∀ t : ℝ, 0 < t → t ≤ R/2 →
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
        ConormalGenerator.dilation.WeakDerivativeOn (g1RungTwoAnnulus t)
          (fun x => u j (x,y)) (fun x => u (j+1) (x,y))) :
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    let v := g2TopLogRows ν k a κ χ u
    ∀ j < N, HasLogShellDerivativeOn (Iio (Real.log R)) (v j) (v (j+1)) := by
  intro ν v
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let U := fun i x => g2TopSlice ν (fun y => u i (x,y))
  let O (m : ℕ) := g1RungTwoAnnulus (dyadicShellRadius (R/2) m)
  let P := ball (0 : Phys) R \ {0}
  have hO (m : ℕ) : IsOpen (O m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hP : P ⊆ ⋃ m, O m := by
    intro x hx
    have hx0 : x ≠ 0 := fun hx' => hx.2 (by simp [hx'])
    obtain ⟨m,_,_,h₁,h₂,_⟩ := g2_top_shell_selector (norm_pos_iff.mpr hx0) (mem_ball_zero_iff.mp hx.1)
    exact mem_iUnion.mpr ⟨m,h₁,h₂⟩
  have hs (i : ℕ) (hi : i ≤ N) (t : ℝ) (ht : 0 < t) (htR : t ≤ R/2) :
      MemLp (U i) 2 (volume.restrict (g1RungTwoAnnulus t)) := by
    have h := hm i hi t ht htR
    rw [Measure.volume_eq_prod Phys Phys, ← Measure.prod_restrict] at h
    exact (g2_top_slice_mass h).1
  have hl (i : ℕ) (hi : i ≤ N) (m : ℕ) : LocallyIntegrableOn (U i) (O m) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hs i hi _ (g2_top_legal_scale hR m).1 (g2_top_legal_scale hR m).2).locallyIntegrable
        (by norm_num))
  have hder := g1_log_lift_tower_holds k N a κ R hR (fun _ => 1) contDiff_const χ U
    (fun i hi => g1_locallyIntegrableOn_cover hO hP (hl i hi))
    (fun i hi => g2_top_ang_loc hR ⟨k,a⟩ (U i) (hs i hi)) (by
      intro i hi
      refine g1_dilation_of_open_cover hO hP (hl i hi.le) (hl (i+1) hi) ?_
      intro m
      obtain ⟨ht,htR⟩ := g2_top_legal_scale hR m
      exact g2_top_slice_dilation (hm i hi.le _ ht htR) (hm (i+1) hi _ ht htR)
        (hw i hi _ ht htR))
  have he := g2_top_log_read hR k N a κ χ u hm
  intro j hj φ hφ hc hsub
  have eq (i : ℕ) (hi : i ≤ N) (ψ : ℝ → ℝ) (hψ : tsupport ψ ⊆ Iio (Real.log R)) :
      (∫ z, ψ z • g1LogLiftTower k a κ (fun _ => 1) χ U i z) = ∫ z, ψ z • v i z := by
    apply integral_congr_ae
    filter_upwards [he i hi] with z hz
    by_cases h : z ∈ tsupport ψ
    · exact congrArg (ψ z • ·) (hz (hψ h))
    · simp only [image_eq_zero_of_notMem_tsupport h, zero_smul]
  rw [← eq j hj.le (deriv φ) (tsupport_deriv_subset.trans hsub), ← eq (j+1) hj φ hsub]
  exact hder j hj φ hφ hc hsub

omit [CompleteSpace K] [TopologicalSpace.SeparableSpace K] in
/-- Every receiver word uses the same physical shell and the same smaller
ball. Restrict both the membership and the quantitative mass estimate. -/
theorem G1RungTwoRawRows.dilationMass {f : Phys × Phys → K} {j₀ d N : ℕ}
    {rB sB ε C r s : ℝ} (U : G1RungTwoRawRows f j₀ d rB sB ε C)
    (hrB : r ≤ rB) (hsB : s ≤ sB) (hr1 : r ≤ 1) (hN : N ≤ j₀)
    (w : List (Fin 3)) (hw : w.length ≤ 2) (j : ℕ) (hj : j ≤ N)
    (t : ℝ) (ht : 0 < t) (htr : t ≤ r/2) :
    let A := g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s
    let v := U.row (List.replicate j .dilation) w
    MemLp v 2 (volume.restrict A) ∧
      t ^ (-(3:ℝ)) * (∫ z in A, ‖v z‖ ^ 2) ≤ (2*C * t ^ ((d:ℝ) + -ε)) ^ 2 := by
  intro A v
  obtain ⟨hm,hc⟩ := U.mass (List.replicate j .dilation) w (by simpa using hj.trans hN)
    hw t ht (by linarith) (by linarith)
  have sub : A ⊆ g1RungTwoAnnulus t ×ˢ ball (0 : Phys) sB :=
    fun _ h => ⟨h.1,ball_subset_ball hsB h.2⟩
  have hμ := Measure.restrict_mono_set (volume : Measure (Phys × Phys)) sub
  rw [← sub_eq_add_neg (d:ℝ) ε]
  exact ⟨hm.mono_measure hμ, le_trans (mul_le_mul_of_nonneg_left
    (integral_mono_measure hμ (.of_forall fun _ => sq_nonneg _)
      (hm.integrable_norm_pow (by norm_num))) (Real.rpow_nonneg ht.le _)) hc⟩

/-- The conormal derivative acts on the dilation word and leaves the
receiver word fixed. Restrict its almost-everywhere law to the same ball
as the mass bound before applying the weak log transfer. -/
theorem G1RungTwoRawRows.logSuccessor {f : Phys × Phys → K} {j₀ d N : ℕ} {rB sB ε C r s : ℝ}
    (U : G1RungTwoRawRows f j₀ d rB sB ε C)
    (hr : 0 < r) (hrB : r ≤ rB) (hsB : s ≤ sB) (hr1 : r ≤ 1)
    (hN : N ≤ j₀) (w : List (Fin 3)) (hw : w.length ≤ 2) (a : Fin (2*d+1)) (κ χ : ℝ) :
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    let u := fun i => U.row (List.replicate i .dilation) w
    let v := g2TopLogRows ν d a κ χ u
    ∀ j < N, HasLogShellDerivativeOn (Iio (Real.log r)) (v j) (v (j+1)) := by
  intro ν u v
  refine g2_top_weak_log_rows (s := s) hr d N a κ χ u
    (fun j hj t ht htr => (U.dilationMass hrB hsB hr1 hN w hw j hj t ht htr).1) ?_
  intro j hj t ht htr
  have h := U.conormal (List.replicate j .dilation) w .dilation
    (by simpa using lt_of_lt_of_le hj hN) hw t ht (by linarith)
  apply ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hsB)
  simpa only [u, List.replicate_succ] using h

end ThermalCrystals.Ground
