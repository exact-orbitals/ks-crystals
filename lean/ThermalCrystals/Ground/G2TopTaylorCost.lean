import ThermalCrystals.Ground.G2TopTaylorSigned
import ThermalCrystals.Ground.G2TopLowerFirstLift
import ThermalCrystals.Ground.G2TopShellRatesBudget
import ThermalCrystals.Ground.G2TopLogProjection
import Mathlib.MeasureTheory.Function.Holder
import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-! # Finite receiver coupling on the entire logarithmic chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
universe u

namespace ThermalCrystals.Ground
open ShellRates

/-- A bounded receiver matrix is constant with respect to log radius.
Apply it to the entire measured tower before taking a finite sum. -/
theorem g2_top_shell_sum {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type} [Fintype ι] {d N : ℕ} {r B α : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (v : ι → ℕ → ℝ → H) (hv : ∀ i, G2TopShellRows d N r B α (v i))
    (P : ι → H →L[ℝ] H) (D : ι → ℝ) (hP : ∀ i, ‖P i‖ ≤ D i) :
    G2TopShellRows d N r (Real.sqrt ((Fintype.card ι : ℝ) * ∑ i, (D i * B)^2)) α
      (fun j q => ∑ i, P i (v i j q)) := by
  obtain ⟨S,_,shell⟩ := shell_rate.{u} (2*d+3) (by omega)
  have rate (i : ι) (j : ℕ) (hj : j ≤ N) : WinRate (v i j) (r/2) (Real.sqrt S * B) α := by
    refine shell H (v i j) (r/2) B α hB ?_
    intro t ht htr
    obtain ⟨hm,hc⟩ := (hv i).2 j hj t ht htr
    refine ⟨hm,?_⟩
    rw [show ((2*d+3 : ℕ):ℝ) = 2*(d:ℝ)+3 by push_cast; ring]
    exact hc
  have loc {f : ℝ → H} {C : ℝ} (h : WinRate f (r/2) C α) :
      LocallyIntegrableOn f (Iio (Real.log r)) := by
    simpa only [show 2*(r/2) = r by ring] using h.locallyIntegrableOn (half_pos hr)
  constructor
  · intro j hj
    exact HasLogShellDerivativeOn.finset_sum Finset.univ
      (f := fun i q => P i (v i j q)) (df := fun i q => P i (v i (j+1) q))
      (fun i _ => loc ((rate i j hj.le).clm (P i)))
      (fun i _ => loc ((rate i (j+1) hj).clm (P i)))
      (fun i _ => HasLogShellDerivativeOn.clm (P i) (loc (rate i j hj.le))
        (loc (rate i (j+1) hj)) ((hv i).1 j hj))
  · intro j hj t ht htr A
    let g (i : ι) (X : PartialWaveSpace d) := P i (v i j (Real.log ‖X‖))
    have ha := Real.rpow_nonneg ht.le (-(2*(d:ℝ)+3))
    have cost (i : ι) : MemLp (g i) 2 (volume.restrict A) ∧
        t ^ (-(2*(d:ℝ)+3)) * (∫ X in A, ‖g i X‖^2) ≤ (D i * B * t^α)^2 := by
      obtain ⟨hm,hc⟩ := (hv i).2 j hj t ht htr
      rw [mul_assoc (D i)]
      refine g2_top_map_cost ha hm hc ((P i).comp_memLp' hm).aestronglyMeasurable ?_
      exact .of_forall fun X => ((P i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hP i) (norm_nonneg _))
    exact g2_top_sum_cost Finset.univ g (fun i => D i * B) (b := t^α) ha
      (fun i _ => (cost i).1) (fun i _ => (cost i).2)

end ThermalCrystals.Ground
end

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground
open private lower_receiver_action lower_sum_local from ThermalCrystals.Ground.G2TopLowerFirstLift

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def g2TaylorCost {k : ℕ} (e : Fin k) (D C : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card (G2TaylorIndex e × Fin 4) : ℝ) *
    ∑ _ : G2TaylorIndex e × Fin 4, (D * C)^2)

/-- Every harmonic keeps its own T2 base. The signed operators act
only in y, so the same finite matrix acts at all log levels. -/
theorem g2_top_taylor_log {k : ℕ} (e : Fin k) {r s C D ε : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hD : 0 ≤ D) (v : List (Fin 3)) (hv : v.length ≤ 2)
    (O : G2TaylorIndex e × Fin 4 → Phys → K →L[ℝ] K)
    (J : Fin (2*e.val+1) → List (Fin 3) → ℝ → Phys → K)
    (hO : ∀ j, AEStronglyMeasurable (O j) (volume.restrict (ball 0 s)) ∧
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), ‖O j y‖ ≤ D)
    (rows : ∀ β, ∀ w : List (Fin 3), w.length ≤ 2 →
      ∃ u : ℕ → ℝ → Lp K 2 ((volume : Measure Phys).restrict (ball 0 s)),
        G2TopShellRows e.val (2*k+1) r C (-ε) u ∧
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r →
          ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), u 0 (Real.log t) y = J β w t y) :
    ∃ u : ℕ → ℝ → Lp K 2 ((volume : Measure Phys).restrict (ball 0 s)),
      G2TopShellRows e.val (2*k+1) r (g2TaylorCost e D C) (-ε) u ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r →
        ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
          u 0 (Real.log t) y = ∑ j, O j y (J j.1.2 (g2LowerInputs v j.2) t y) := by
  let ν := (volume : Measure Phys).restrict (ball 0 s)
  let I := G2TaylorIndex e × Fin 4
  choose u hu base using fun j : I =>
    rows j.1.2 (g2LowerInputs v j.2) (g2_lower_inputs_length v hv j.2)
  have hm (j : I) : MemLp (O j) ∞ ν := memLp_top_of_bound (hO j).1 D (hO j).2
  let ev : (K →L[ℝ] K) →L[ℝ] K →L[ℝ] K := ContinuousLinearMap.id ℝ _
  let T (j : I) := ev.holderL ν ∞ 2 2 ((hm j).toLp (O j))
  have read (j : I) (x : Lp K 2 ν) : ∀ᵐ y ∂ν, T j x y = O j y (x y) := by
    have he : ⇑(T j x) =ᵐ[ν] fun y => ev ((hm j).toLp (O j) y) (x y) :=
      ev.coeFn_holder (r := 2) ((hm j).toLp (O j)) x
    filter_upwards [he,(hm j).coeFn_toLp] with y hy ha
    exact hy.trans (congrArg (fun L : K →L[ℝ] K => L (x y)) ha)
  have hT (j : I) : ‖T j‖ ≤ D := by
    refine ContinuousLinearMap.opNorm_le_bound _ hD ?_
    intro x
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [read j x,(hO j).2] with y hy ha
    change ‖T j x y‖ ≤ D * ‖x y‖
    rw [hy]
    exact ((O j y).le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  refine ⟨_,g2_top_shell_sum hr hC u hu T (fun _ => D) hT,?_⟩
  filter_upwards [ae_all_iff.mpr base] with t ht htr
  let V (j : I) := T j (u j 0 (Real.log t))
  have term (j : I) : ∀ᵐ y ∂ν, V j y = O j y (J j.1.2 (g2LowerInputs v j.2) t y) := by
    filter_upwards [read j (u j 0 (Real.log t)),ht j htr] with y hy hb
    exact hy.trans (congrArg (O j y) hb)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ V,ae_all_iff.mpr term] with y hy he
  exact hy.trans (Finset.sum_congr rfl fun j _ => he j)

private theorem taylor_slice_cost {n p : ℕ}
    (J : List (Fin n) → List (Fin 3) → EuclideanSpace ℝ (Fin n) × Phys → K)
    (hj : IsMixedSobolevJet p 2 J) (v : List (Fin 3)) (hv : v.length ≤ 2) :
    hilbertJetNormSq (fun w => mixedSlice (J w v)) p ≤ mixedJetNormSq J p 2 := by
  letI : InnerProductSpace ℝ K := InnerProductSpace.complexToReal
  rw [hilbertJetNormSq_mixedSlice J hj v hv,mixedJetNormSq]
  refine Finset.sum_le_sum fun k _ => ?_
  have step (a : Fin 3) (u : List (Fin 3)) (m : ℕ) :
      mixedJetIntegral J k m [] (a::u) ≤ mixedJetIntegral J k (m+1) [] u := by
    rw [mixedJetIntegral_succ_right]
    exact Finset.single_le_sum (f := fun j => mixedJetIntegral J k m [] (j::u))
      (fun j _ => mixedJetIntegral_nonneg J k m [] (j::u)) (Finset.mem_univ a)
  refine le_trans (b := mixedJetIntegral J k v.length [] []) ?_
    (Finset.single_le_sum (f := fun m => mixedJetIntegral J k m [] [])
      (fun m _ => mixedJetIntegral_nonneg J k m [] []) (Finset.mem_range.mpr (Nat.lt_succ_of_le hv)))
  rcases v with _ | ⟨i, _ | ⟨j, _ | ⟨k',w⟩⟩⟩
  · exact le_rfl
  · exact step i [] 0
  · exact (step i [j] 0).trans (step j [] 1)
  · simp only [List.length_cons] at hv
    omega

/-- Curry each supplied mixed jet in its own dimension without
identifying different harmonic representatives. -/
theorem g2_top_taylor_cartesian {k : ℕ} (e : Fin k) {r s B D : ℝ}
    (hD : 0 ≤ D) (v : List (Fin 3)) (hv : v.length ≤ 2)
    (O : G2TaylorIndex e × Fin 4 → Phys → K →L[ℝ] K)
    (hO : ∀ j, AEStronglyMeasurable (O j) (volume.restrict (ball 0 s)) ∧
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), ‖O j y‖ ≤ D)
    (J : Fin (2*e.val+1) → List (Fin (2*e.val+3)) → List (Fin 3) → PartialWaveSpace e.val × Phys → K)
    (hj : ∀ β, IsMixedSobolevJet (e.val+3) 2 (J β))
    (cost : ∀ β, mixedJetNormSq (J β) (e.val+3) 2 ≤ B^2) :
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    let P := fun β w X => ⇑(mixedTrace (J β) w X)
    (∀ β X, IsHilbertSobolevJetOn (ball 0 s) 2 (fun w => P β w X)) ∧
    (∀ β, ∀ᵐ X ∂(volume : Measure (PartialWaveSpace e.val)).restrict (ball 0 r),
      ∀ᵐ y ∂ν, P β [] X y = J β [] [] (X,y)) ∧
    ∃ G : List (Fin (2*e.val+3)) → PartialWaveSpace e.val → Lp K 2 ν,
      IsHilbertSobolevJetOn (ball 0 r) (e.val+3) G ∧
      localJetNormSq (ball 0 r) G (e.val+3) ≤ (g2TaylorCost e D B)^2 ∧
      ∀ᵐ X ∂(volume : Measure (PartialWaveSpace e.val)).restrict (ball 0 r),
        ∀ᵐ y ∂ν, G [] X y = ∑ j, O j y (P j.1.2 (g2LowerInputs v j.2) X y) := by
  letI : InnerProductSpace ℝ K := InnerProductSpace.complexToReal
  intro ν P
  let I := G2TaylorIndex e × Fin 4
  let w := fun j : I => g2LowerInputs v j.2
  have len (j : I) : (w j).length ≤ 2 := g2_lower_inputs_length v hv j.2
  have hn : 2*e.val+3 < 2*(e.val+3) := by omega
  have trace (β : Fin (2*e.val+1)) (u : List (Fin 3)) (hu : u.length ≤ 2) :
      ∀ᵐ X ∂(volume : Measure (PartialWaveSpace e.val)).restrict (ball 0 r),
        mixedTrace (J β) u X = mixedSlice (J β [] u) X :=
    ae_restrict_of_ae (mixedTrace_ae_eq_mixedSlice hn (hj β) hu)
  refine ⟨?_,?_,?_⟩
  · intro β X
    have hx := mixedTrace_isHilbertSobolevJet hn (hj β) X
    exact ⟨fun u hu => (hx.memLp u hu).mono_measure Measure.restrict_le_self,
      fun u hu φ hd hc _ x => hx.weak u hu φ hd hc x⟩
  · intro β
    filter_upwards [trace β [] (by simp),
      ae_restrict_of_ae (ae_memLp_mixedSlice ((hj β).memLp [] [] (by simp) (by simp)))]
      with X hx hm
    change ∀ᵐ y ∂ν, mixedTrace (J β) [] X y = J β [] [] (X,y)
    rw [hx]
    exact ae_restrict_of_ae (coeFn_mixedSlice hm)
  choose T hT read using fun j => lower_receiver_action (ball 0 s) (O j) hD (hO j).1 (hO j).2
  let V := fun (j : I) u => mixedSlice (J j.1.2 u (w j))
  have hV (j : I) : IsHilbertSobolevJet (e.val+3) (V j) :=
    (mixed_curry (J j.1.2) (hj j.1.2) (w j) (len j)).1
  let U := fun j u X => T j (V j u X)
  have hU (j : I) : IsHilbertSobolevJet (e.val+3) (U j) := (hV j).map_clm (T j)
  have bound (j : I) : hilbertJetNormSq (U j) (e.val+3) ≤ (D * B)^2 := by
    have h := taylor_slice_cost (J j.1.2) (hj j.1.2) (w j) (len j)
    rw [mul_pow]
    exact (hilbertJetNormSq_map_clm_le (hV j) (T j)).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hT j) 2)
        (h.trans (cost j.1.2)) (hilbertJetNormSq_nonneg _ _) (sq_nonneg _))
  obtain ⟨jet,budget⟩ := lower_sum_local Finset.univ (ball 0 r) U hU
  refine ⟨_,jet,?_,?_⟩
  · unfold g2TaylorCost
    rw [Real.sq_sqrt]
    · exact budget.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => bound j) (Nat.cast_nonneg _))
    · positivity
  filter_upwards [ae_all_iff.mpr (fun j : I => trace j.1.2 (w j) (len j))] with X hx
  have term (j : I) : ∀ᵐ y ∂ν, U j [] X y = O j y (P j.1.2 (w j) X y) := by
    change ∀ᵐ y ∂ν, T j (V j [] X) y = O j y (mixedTrace (J j.1.2) (w j) X y)
    rw [hx j]
    exact read j (V j [] X)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => U j [] X),
    ae_all_iff.mpr term] with y hy he
  exact hy.trans (Finset.sum_congr rfl fun j _ => he j)

end ThermalCrystals.Ground
