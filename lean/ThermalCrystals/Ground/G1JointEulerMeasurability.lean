import ThermalCrystals.Ground.G1JointEulerMeasurabilityStatements

/-! # Differentiate jointly, then evaluate on exactly the supplied shell -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

private theorem g1_jointFirstEuler_contDiffOn
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V : Set (Phys × Phys)} (hV : IsOpen V) {F : Phys × Phys → B}
    (hF : ContDiffOn ℝ ∞ F V) : ∀ j, ContDiffOn ℝ ∞ (g1JointFirstEuler j F) V := by
  intro j
  induction j with
  | zero => exact hF
  | succ j ih =>
      exact (ih.fderiv_of_isOpen hV (m := ∞) (by simp)).clm_apply
        (contDiff_fst.prodMk contDiff_const).contDiffOn

private theorem g1_jointFirstEuler_fibre
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {X Y : Set Phys} (hX : IsOpen X) (hY : IsOpen Y)
    {F : Phys × Phys → B} (hF : ContDiffOn ℝ ∞ F (X ×ˢ Y))
    (L : B →L[ℝ] ℝ) (y : Phys) (hy : y ∈ Y) :
    ∀ j, EqOn (g1EulerSymbol j (fun x => L (F (x,y))))
      (fun x => L (g1JointFirstEuler j F (x,y))) X := by
  intro j
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
      intro x hx
      have hV : IsOpen (X ×ˢ Y) := hX.prod hY
      have hD := ((g1_jointFirstEuler_contDiffOn hV hF j).contDiffAt
        (hV.mem_nhds (show (x,y) ∈ X ×ˢ Y from ⟨hx,hy⟩))).differentiableAt (by simp)
      let J : Phys × Phys → B := g1JointFirstEuler j F
      let I : Phys →L[ℝ] Phys × Phys := ContinuousLinearMap.inl ℝ Phys Phys
      have hslice : HasFDerivAt (fun u : Phys => J (u,y)) ((fderiv ℝ J (x,y)).comp I) x :=
        hD.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
      have htested : HasFDerivAt (fun u : Phys => L (J (u,y)))
          (L.comp ((fderiv ℝ J (x,y)).comp I)) x := L.hasFDerivAt.comp x hslice
      have he : g1EulerSymbol j (fun u => L (F (u,y))) =ᶠ[𝓝 x]
          (fun u => L (g1JointFirstEuler j F (u,y))) := by
        filter_upwards [hX.eventually_mem hx] with u hu
        exact ih hu
      change fderiv ℝ (g1EulerSymbol j (fun u => L (F (u,y)))) x x =
        L (fderiv ℝ (g1JointFirstEuler j F) (x,y) (x,0))
      calc
        _ = fderiv ℝ (fun u : Phys => L (J (u,y))) x x :=
          congrArg (fun A : Phys →L[ℝ] ℝ => A x) (Filter.EventuallyEq.fderiv_eq he)
        _ = (L.comp ((fderiv ℝ J (x,y)).comp I)) x :=
          congrArg (fun A : Phys →L[ℝ] ℝ => A x) htested.fderiv
        _ = _ := rfl

theorem g1_joint_euler_measurability_holds : g1_joint_euler_measurability_statement := by
  classical
  intro n D _ _ _ _ _ X Y hX hY q hq a ha F hF b
  refine ⟨?_, ?_⟩
  · intro j p y hy x hx
    let L : C(D, ℝ) →L[ℝ] ℝ := a p • ContinuousMap.evalCLM ℝ (q p)
    simpa only [L, b, g1JointFirstEuler, ContinuousLinearMap.smul_apply,
      ContinuousMap.evalCLM_apply, smul_eq_mul] using
      g1_jointFirstEuler_fibre hX hY hF L y hy j hx
  · intro j A hA hAV
    let V : Set (Phys × Phys) := X ×ˢ Y
    let J : Phys × Phys → C(D, ℝ) := g1JointFirstEuler j F
    have hV : IsOpen V := hX.prod hY
    have hJ : ContinuousOn J V := (g1_jointFirstEuler_contDiffOn hV hF j).continuousOn
    let H (z : V) (p : ColumnIndex' n) : ℝ := a p * J z.val (q p)
    have hcont (p : ColumnIndex' n) : Continuous (fun z : V => H z p) :=
      continuous_const.mul ((ContinuousMap.evalCLM ℝ (q p)).continuous.comp hJ.domRestrict)
    have hmeas (z : V) : Measurable (H z) := ha.mul ((J z.val).continuous.measurable.comp hq)
    have hH : Measurable (Function.uncurry H) :=
      measurable_uncurry_of_continuous_of_measurable hcont hmeas
    let B : Set ((Phys × Phys) × ColumnIndex' n) := Prod.fst ⁻¹' A
    let H₀ (e : B) : ℝ := H ⟨e.val.1, hAV e.property⟩ e.val.2
    have hmV : Measurable (fun e : B => (⟨e.val.1, hAV e.property⟩ : V)) :=
      (measurable_fst.comp measurable_subtype_coe).subtype_mk
    have hm₀ : Measurable H₀ := hH.comp (hmV.prodMk (measurable_snd.comp measurable_subtype_coe))
    have hh : (fun e : (Phys × Phys) × ColumnIndex' n =>
        A.indicator (fun z => b j z e.2) e.1) = fun e =>
          if h : e ∈ B then H₀ ⟨e,h⟩ else 0 := by
      funext e
      by_cases he : e ∈ B
      · have he' : e.1 ∈ A := he
        simp only [dif_pos he, indicator_of_mem he', H₀, H, b, J]
      · have he' : e.1 ∉ A := he
        simp only [dif_neg he, indicator_of_notMem he']
    rw [hh]
    exact hm₀.dite measurable_const (measurable_fst hA)

end ThermalCrystals.Ground
