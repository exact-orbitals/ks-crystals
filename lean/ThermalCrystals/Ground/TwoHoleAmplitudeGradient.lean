module

public import ThermalCrystals.Ground.TwoHoleAmplitudeField
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Spectator gradient of the regular-field amplitude

The square-root amplitude uses the physical observation integral of the field
energy. Differentiation under the integral and Cauchy–Schwarz bound its squared
gradient by the observation integral of the squared spectator derivatives.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open scoped BigOperators ContDiff

namespace ThermalCrystals.Ground

/-- The field energy integrated over the observation patch. -/
private def fieldEnergy (O : Set Phys) (F : Phys → Phys → Phys) (x : Phys) : ℝ :=
  ∫ t in O, ‖F x t‖^2

private theorem coordinate_deriv_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Phys → Phys → E} {U O : Set Phys} {x : Phys} (hU : IsOpen U) (hx : x ∈ U)
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ O)) :
    ContinuousOn (fun t => fderiv ℝ (fun y => F y t) x) O :=
  (hF.fderiv_left hU (n := 0)).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx, ht⟩)

private theorem fieldEnergy_deriv_bound {O U : Set Phys} (hO : IsCompact O) (hU : IsOpen U)
    {x : Phys} (hx : x ∈ U) {F : Phys → Phys → Phys}
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ O)) :
    DifferentiableAt ℝ (fieldEnergy O F) x ∧
      ‖fderiv ℝ (fieldEnergy O F) x‖ ≤ 2 * (√(fieldEnergy O F x) *
        √(∫ t in O, ‖fderiv ℝ (fun y => F y t) x‖^2)) := by
  let d (t : Phys) := fderiv ℝ (fun y => F y t) x
  let L (t : Phys) := fderiv ℝ (fun y => ‖F y t‖^2) x
  let A := fieldEnergy O F x
  let B := ∫ t in O, ‖d t‖^2
  have hf : ContinuousOn (F x) O := hF.continuousOn.uncurry_left _ hx
  have hd : ContinuousOn d O := coordinate_deriv_continuous hU hx hF
  let e (y t : Phys) := ‖F y t‖^2
  have he : ContDiffOn ℝ 1 e.uncurry (U ×ˢ O) := hF.norm_sq ℝ
  have hL : ContinuousOn L O := coordinate_deriv_continuous (F := e) hU hx he
  have hE : HasFDerivAt (fieldEnergy O F) (∫ t in O, L t) x :=
    hasFDerivAt_integral_of_contDiffOn (f := e) (hU.mem_nhds hx) hO (μ := volume) hO.measure_lt_top.ne Subset.rfl he
  have hb (t : Phys) (ht : t ∈ O) : ‖L t‖ ≤ 2 * (‖F x t‖ * ‖d t‖) := by
    have hy : DifferentiableAt ℝ (fun y => F y t) x :=
      ((hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun y hy => ⟨hy, ht⟩)).differentiableOn_one
        x hx).differentiableAt (hU.mem_nhds hx)
    change ‖fderiv ℝ (fun y => ‖F y t‖^2) x‖ ≤ _
    rw [hy.hasFDerivAt.norm_sq.fderiv]
    calc
      _ ≤ 2 * ‖(innerSL ℝ (F x t)).comp (d t)‖ := by
        rw [two_smul]; exact (norm_add_le _ _).trans_eq (by ring)
      _ ≤ _ := by gcongr; simpa only [innerSL_apply_norm] using (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ (F x t)) (d t))
  have est : ‖∫ t in O, L t‖ ≤ 2 * (√A * √B) := by
    have Hf : MemLp (fun t => ‖F x t‖) 2 (volume.restrict O) :=
      (memLp_two_iff_integrable_sq (hf.norm.integrableOn_compact hO).aestronglyMeasurable).2 ((hf.norm.pow 2).integrableOn_compact hO)
    have Hd : MemLp (fun t => ‖d t‖) 2 (volume.restrict O) :=
      (memLp_two_iff_integrable_sq (hd.norm.integrableOn_compact hO).aestronglyMeasurable).2 ((hd.norm.pow 2).integrableOn_compact hO)
    have hcs : (∫ t in O, ‖F x t‖*‖d t‖) ≤ √A*√B := by
      simpa only [A, B, fieldEnergy, ENNReal.ofReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] using
        (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (Filter.Eventually.of_forall fun t => norm_nonneg (F x t)) (Filter.Eventually.of_forall fun t => norm_nonneg (d t))
          (by simpa using Hf) (by simpa using Hd))
    calc
      _ ≤ ∫ t in O, ‖L t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in O, 2 * (‖F x t‖*‖d t‖) := by
        apply integral_mono_ae (hL.norm.integrableOn_compact hO) ((hf.norm.mul hd.norm).integrableOn_compact hO |>.const_mul 2)
        filter_upwards [ae_restrict_mem hO.measurableSet] with t ht using hb t ht
      _ = 2 * ∫ t in O, ‖F x t‖*‖d t‖ := integral_const_mul _ _
      _ ≤ _ := by gcongr
  exact ⟨hE.differentiableAt, hE.fderiv.symm ▸ est⟩

/-- Square-root field amplitude on two independently prescribed observation patches.
The two fields may have different regular ionic terms or components. -/
def twoHoleFieldAmplitude {n : ℕ} (O₁ O₂ : Set Phys)
    (F₁ F₂ : (Fin n → Phys) → Phys → Phys) (q : Fin n → Phys) : ℝ :=
  √(1 + ((∫ t in O₁, ‖F₁ q t‖^2) + ∫ t in O₂, ‖F₂ q t‖^2))

private theorem two_patch_deriv {O V U : Set Phys} (hO : IsCompact O) (hV : IsCompact V)
    (hU : IsOpen U) {x : Phys} (hx : x ∈ U) {F G : Phys → Phys → Phys}
    (hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ O)) (hG : ContDiffOn ℝ 1 G.uncurry (U ×ˢ V)) :
    let K (y : Phys) := √(1 + (fieldEnergy O F y + fieldEnergy V G y))
    DifferentiableAt ℝ K x ∧ ‖fderiv ℝ K x‖^2 ≤
      2 * ((∫ t in O, ‖fderiv ℝ (fun y => F y t) x‖^2) +
            ∫ t in V, ‖fderiv ℝ (fun y => G y t) x‖^2) := by
  let A := fieldEnergy O F x
  let B := fieldEnergy V G x
  let C := ∫ t in O, ‖fderiv ℝ (fun y => F y t) x‖^2
  let D := ∫ t in V, ‖fderiv ℝ (fun y => G y t) x‖^2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hD : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨f, hf⟩ := fieldEnergy_deriv_bound hO hU hx hF
  obtain ⟨g, hg⟩ := fieldEnergy_deriv_bound hV hU hx hG
  let T := √(1+(A+B))
  have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
  have ha : √A ≤ T := Real.sqrt_le_sqrt (by linarith)
  have hb : √B ≤ T := Real.sqrt_le_sqrt (by linarith)
  have h := (((f.hasFDerivAt.add g.hasFDerivAt).const_add 1).sqrt (by change 1 + (A+B) ≠ 0; positivity))
  refine ⟨h.differentiableAt, ?_⟩
  let df := fderiv ℝ (fieldEnergy O F) x
  let dg := fderiv ℝ (fieldEnergy V G) x
  have hsum : ‖df+dg‖ ≤ 2*T*(√C+√D) := by
    change ‖df‖ ≤ 2*(√A*√C) at hf
    change ‖dg‖ ≤ 2*(√B*√D) at hg
    calc
      _ ≤ ‖df‖+‖dg‖ := norm_add_le _ _
      _ ≤ 2*(√A*√C)+2*(√B*√D) := add_le_add hf hg
      _ ≤ 2*(T*√C)+2*(T*√D) := by gcongr
      _ = _ := by ring
  change ‖fderiv ℝ (fun y => √(1+(fieldEnergy O F y + fieldEnergy V G y))) x‖^2 ≤ _
  simp only [Pi.add_apply] at h
  rw [h.fderiv, norm_smul, Real.norm_eq_abs]
  change (|1/(2*T)| * ‖df+dg‖)^2 ≤ 2*(C+D)
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (1/(2*T)*(2*T*(√C+√D)))^2 := by gcongr
    _ = (√C+√D)^2 := by field_simp
    _ ≤ 2*((√C)^2+(√D)^2) := add_sq_le
    _ = _ := by rw [Real.sq_sqrt hC, Real.sq_sqrt hD]

private theorem integrated_coordinates {n : ℕ} (q : Fin n → Phys) (F : (Fin n → Phys) → Phys → Phys)
    {O : Set Phys} (hO : IsCompact O) (U : Fin n → Set Phys) (hu : ∀ i, IsOpen (U i))
    (hq : ∀ i, q i ∈ U i) (hF : ∀ i, ContDiffOn ℝ 1
      (fun yt : Phys × Phys => F (Function.update q i yt.1) yt.2) (U i ×ˢ O))
    {B : ℝ} (hb : ∀ t ∈ O, ∑ i, ‖fderiv ℝ (fun z => F (Function.update q i z) t) (q i)‖^2 ≤ B) :
    ∑ i, (∫ t in O, ‖fderiv ℝ (fun z => F (Function.update q i z) t) (q i)‖^2) ≤
      (volume O).toReal * B := by
  let d (i : Fin n) (t : Phys) := ‖fderiv ℝ (fun z => F (Function.update q i z) t) (q i)‖^2
  have hi (i) : IntegrableOn (d i) O :=
    (((coordinate_deriv_continuous (F := fun z t => F (Function.update q i z) t)
      (hu i) (hq i) (hF i)).norm).pow 2).integrableOn_compact hO
  change ∑ i, (∫ t in O, d i t) ≤ _
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ ≤ ∫ _t in O, B := by
      apply integral_mono_ae (integrable_finsetSum _ fun i _ => hi i) (integrableOn_const hO.measure_lt_top.ne)
      filter_upwards [ae_restrict_mem hO.measurableSet] with t ht using hb t ht
    _ = _ := by simp [Measure.real_def]

/-- On the physical observation patches, a uniform bound for the squared spectator gradient
of the observation field gives one for the gradient of the amplitude, without a factor of
the number of spectators. All differentiability is local in the spectator positions. -/
theorem twoHoleFieldAmplitude_gradient {n : ℕ} (q : Fin n → Phys)
    (F G : (Fin n → Phys) → Phys → Phys) {O V : Set Phys} (hO : IsCompact O) (hV : IsCompact V)
    (U : Fin n → Set Phys) (hU : ∀ i, IsOpen (U i)) (hq : ∀ i, q i ∈ U i)
    (hF : ∀ i, ContDiffOn ℝ 1 (fun yt : Phys × Phys => F (Function.update q i yt.1) yt.2) (U i ×ˢ O))
    (hG : ∀ i, ContDiffOn ℝ 1 (fun yt : Phys × Phys => G (Function.update q i yt.1) yt.2) (U i ×ˢ V))
    {B : ℝ} (hf : ∀ t ∈ O, ∑ i, ‖fderiv ℝ (fun z => F (Function.update q i z) t) (q i)‖^2 ≤ B)
    (hg : ∀ t ∈ V, ∑ i, ‖fderiv ℝ (fun z => G (Function.update q i z) t) (q i)‖^2 ≤ B) :
    (∀ i, DifferentiableAt ℝ (fun z => twoHoleFieldAmplitude O V F G (Function.update q i z)) (q i)) ∧
      (∑ i, ‖fderiv ℝ (fun z => twoHoleFieldAmplitude O V F G (Function.update q i z)) (q i)‖^2) ≤
        2*((volume O).toReal + (volume V).toReal) * B := by
  have H (i : Fin n) := two_patch_deriv hO hV (hU i) (hq i)
    (F := fun z t => F (Function.update q i z) t) (G := fun z t => G (Function.update q i z) t) (hF i) (hG i)
  refine ⟨fun i => (H i).1, ?_⟩
  calc
    _ ≤ _ := Finset.sum_le_sum (fun i _ => (H i).2)
    _ = 2 * ((∑ i, ∫ t in O, ‖fderiv ℝ (fun z => F (Function.update q i z) t) (q i)‖^2) +
        ∑ i, ∫ t in V, ‖fderiv ℝ (fun z => G (Function.update q i z) t) (q i)‖^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * ((volume O).toReal * B + (volume V).toReal * B) :=
      mul_le_mul_of_nonneg_left (add_le_add (integrated_coordinates q F hO U hU hq hF hf)
        (integrated_coordinates q G hV U hU hq hG hg)) (by norm_num)
    _ = _ := by ring

open Interacting

/-- For the smeared conducting-Ewald field, only its one-electron derivative
bound remains. Both regular ionic terms are retained, and the two observation patches
may have different centres, shapes and measures. -/
theorem twoHoleSpectatorFieldAmplitude_gradient (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (η : NeutralSmear)
    {O V : Set Phys} (hO : IsCompact O) (hV : IsCompact V) {I J : Phys → Phys}
    (hI : ContDiffOn ℝ 1 I O) (hJ : ContDiffOn ℝ 1 J V)
    (c R : Phys) {n : ℕ} (q : Fin n → Phys) {C : ℝ} (hC : 0 ≤ C)
    (kernel : ∀ t ∈ O ∪ V, ∀ i, ‖fderiv ℝ (twoHoleElectronKernel (Λ.supercell l hl) G η) (t-q i)‖^2 ≤
      C * (twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) (q i)) +
        twoHoleCountKernel l (greenProjection (Λ.supercell l hl) R) (greenProjection (Λ.supercell l hl) (q i)))) :
    let S := Λ.supercell l hl
    let amplitude := twoHoleFieldAmplitude O V (twoHoleSpectatorField S G η I (n := n)) (twoHoleSpectatorField S G η J)
    (∀ i, DifferentiableAt ℝ (fun z => amplitude (Function.update q i z)) (q i)) ∧
      (∑ i, ‖fderiv ℝ (fun z => amplitude (Function.update q i z)) (q i)‖^2) ≤
      2 * ((volume O).toReal + (volume V).toReal) *
        (C * twoHoleCountMajorant l (greenProjection S c) (greenProjection S R) (fun i => greenProjection S (q i))) := by
  let S := Λ.supercell l hl
  apply twoHoleFieldAmplitude_gradient q _ _ hO hV (fun _ => Set.univ) (fun _ => isOpen_univ) (fun _ => Set.mem_univ _)
  · exact fun i => twoHoleSpectatorField_coordinate_contDiffOn S hG η hI q i _
  · exact fun i => twoHoleSpectatorField_coordinate_contDiffOn S hG η hJ q i _
  · exact fun t ht => twoHoleSpectatorField_gradient_le_count Λ l hl hG η I c R t q hC (kernel t (Or.inl ht))
  · exact fun t ht => twoHoleSpectatorField_gradient_le_count Λ l hl hG η J c R t q hC (kernel t (Or.inr ht))

end ThermalCrystals.Ground
