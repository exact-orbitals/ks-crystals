import ThermalCrystals.ClampedCoulombEnergy
import ThermalCrystals.GibbsFieldProfile

/-! # Clamped subtraction in the full interacting Gibbs expectation -/
noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalBoundary

/-- Translate every electronic position in the reduced supercell and keep
all spin labels fixed. -/
def translateConfig {N : ℕ} (t : Cell) (x : SectorConfig N) : SectorConfig N :=
  fun i => ((x i).1+t, (x i).2)

private def periods (l : ℕ) : AddSubgroup Cell where
  carrier := {t | l • t = 0}
  zero_mem' := nsmul_zero _
  add_mem' {a b} ha hb := by change l • (a+b) = 0; rw [nsmul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by change l • -a = 0; rw [smul_neg, ha, neg_zero]

private def copyPoint (l : ℕ) (j : Fin 3 → Fin l) : Cell :=
  toCell (fun i => ((j i : ℕ) : ℝ) / l)

private theorem copy_mem (l : ℕ) (hl : 1 ≤ l) (j : Fin 3 → Fin l) : copyPoint l j ∈ periods l := by
  change l • copyPoint l j = 0
  funext i
  apply (AddCircle.nsmul_eq_zero_iff (show 0 < l by omega)).2
  exact ⟨j i, (j i).isLt, by simp [copyPoint,toCell]⟩

private def periodEquiv (l : ℕ) (hl : 1 ≤ l) : (Fin 3 → Fin l) ≃ periods l :=
  Equiv.ofBijective (fun j => ⟨copyPoint l j,copy_mem l hl j⟩) (by
    constructor
    · intro a b hab
      funext i
      apply Fin.ext
      have he := congrArg (fun u : periods l => (u : Cell) i) hab
      have hc (j : Fin 3 → Fin l) : copyPoint l j i =
          (j i : ℕ) • (((1:ℝ)/l : ℝ) : UnitAddCircle) := by
        simpa [copyPoint,toCell] using
          (AddCircle.natCast_div_mul_eq_nsmul (p := (1:ℝ)) (q := (l:ℝ)) (1:ℝ) (j i : ℕ))
      change copyPoint l a i = copyPoint l b i at he
      rw [hc,hc] at he
      refine nsmul_injOn_Iio_addOrderOf ?_ ?_ he <;>
        rw [AddCircle.addOrderOf_period_div (show 0 < l by omega)]
      exacts [(a i).isLt, (b i).isLt]
    · intro t
      have h (i) : l • (t : Cell) i = 0 := congrFun t.property i
      choose m hm he using fun i => (AddCircle.nsmul_eq_zero_iff (show 0 < l by omega)).1 (h i)
      refine ⟨fun i => ⟨m i,hm i⟩, Subtype.ext (funext fun i => ?_)⟩
      simpa [copyPoint,toCell] using he i)

private theorem nuclear_copy_point {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (j : Fin 3 → Fin l) (a : M.Site) :
    let S := Λ.supercell l hl
    toCell (toCoord S (M.nuclearPosition l j a)) = toCell (toCoord S (M.site a)) + copyPoint l j := by
  intro S
  let r := fun i => ((j i : ℕ) : ℝ) / l
  have sc : fromCoord S r = fromCoord Λ (fun i => ((j i : ℕ) : ℝ)) := by
    rw [← fromCoord_toCoord Λ (fromCoord S r), toCoord_supercell_fromCoord]
    congr 1
    funext i
    change (l : ℝ)*(((j i : ℕ) : ℝ)/l) = _
    field_simp [show (l : ℝ) ≠ 0 by exact_mod_cast (show l ≠ 0 by omega)]
  change toCell (toCoord S (M.site a + fromCoord Λ (fun i => ((j i : ℕ) : ℝ)))) = _
  rw [← sc, show toCoord S (M.site a + fromCoord S r) = toCoord S (M.site a) + toCoord S (fromCoord S r)
    from Matrix.mulVec_add _ _ _, toCoord_fromCoord]
  rfl

/-- The actual unsmeared electron Hamiltonian has all primitive periods
pointwise for every choice of the Green kernel's representative. -/
theorem coulomb_primitive_translation {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (t : Cell) (ht : l • t = 0) (x : SectorConfig (M.q*l^3)) :
    coulomb M l hl G (translateConfig t x) = coulomb M l hl G x := by
  classical
  let _ := M.fintypeSite
  let E := periodEquiv l hl
  let _ : Fintype (periods l) := Fintype.ofEquiv _ E
  let s : periods l := ⟨t,ht⟩
  have h (z p : Cell) : (∑ j : Fin 3 → Fin l, G (z+t-(p+copyPoint l j))) =
      ∑ j : Fin 3 → Fin l, G (z-(p+copyPoint l j)) := by
    let f := fun u : periods l => G (z-(p+(u : Cell)))
    have eqn (u : periods l) : G (z+t-(p+(u : Cell))) = f (u + -s) := by
      apply congrArg G; change z+t-(p+(u : Cell)) = z-(p+((u : Cell)+ -t)); abel
    change (∑ j, G (z+t-(p+(E j : Cell)))) = ∑ j, f (E j)
    simp_rw [eqn]
    rw [E.sum_comp (fun u => f (u + -s)), E.sum_comp f]
    exact Equiv.sum_comp (Equiv.addRight (-s)) f
  unfold coulomb
  simp only [translateConfig, add_sub_add_right_eq_sub, nuclear_copy_point]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin 3 → Fin l)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, ← Finset.mul_sum, h]

private theorem continuous_translateConfig {N : ℕ} (t : Cell) :
    Continuous (translateConfig (N := N) t) :=
  continuous_pi fun i => ((continuous_fst.comp (continuous_apply i)).add continuous_const).prodMk
    (continuous_snd.comp (continuous_apply i))

/-- Simultaneously displacing the configuration and its observation point
by a primitive period fixes the full vector field for each configuration. -/
theorem GibbsCell.configurationField_translate {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (t : Cell) (ht : l • t = 0) (x : SectorConfig (M.q*l^3)) (θ : Cell) :
    let S := Λ.supercell l hl
    neutralField S B.green η (chargeList M hl (translateConfig t x)) (θ+t) =
      neutralField S B.green η (chargeList M hl x) θ := by
  intro S
  let n := clampedCharges M l hl
  let e (z : SectorConfig (M.q*l^3)) := List.ofFn fun i => ((-1 : ℝ), (z i).1)
  have split (z) : chargeList M hl z = n ++ e z := rfl
  have rho (q : Cell) : smearedCharge S η (chargeList M hl (translateConfig t x)) q =
      smearedCharge S η (chargeList M hl x) (q-t) := by
    have hn : smearedCharge S η n = fun q => smearedCharge Λ η (motifCharges M) (l • q) :=
      clamped_charge_fold M η l hl
    simp only [split, smearedCharge_append, Pi.add_apply, hn, nsmul_sub, ht, sub_zero]
    apply congrArg (_ + ·)
    simp only [smearedCharge, e, List.map_ofFn, translateConfig]
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext i
    change _ * periodizedSmear S η.profile (q - ((x i).1+t)) =
      _ * periodizedSmear S η.profile (q-t-(x i).1)
    rw [sub_add_eq_sub_sub_swap]
  have hp (q : Cell) : smearedPotential S B.green η (chargeList M hl (translateConfig t x)) q =
      smearedPotential S B.green η (chargeList M hl x) (q-t) := by
    unfold smearedPotential
    simp_rw [rho, sub_right_comm q _ t]
  simpa only [add_sub_cancel_right] using field_translate_of_potential S B.green η _ _ t hp (θ+t)

/-- The remaining symmetry input for pointwise descent is solely the
primitive-translation invariance of the actual joint Gibbs law. -/
theorem GibbsCell.expectedFieldSquare_translate {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (t : Cell) (ht : l • t = 0)
    (hm : Measure.map (translateConfig t) B.configurationLaw = B.configurationLaw) (θ : Cell) :
    B.expectedFieldSquare η (θ+t) = B.expectedFieldSquare η θ := by
  let S := Λ.supercell l hl
  let f (q : Cell) (x : SectorConfig (M.q*l^3)) := ‖neutralField S B.green η (chargeList M hl x) q‖^2
  have hc (q) : Continuous (f q) :=
    ((B.continuous_configurationField η).comp (continuous_const.prodMk continuous_id)).norm.pow 2
  calc
    _ = ∫ x, f (θ+t) x ∂Measure.map (translateConfig t) B.configurationLaw := by rw [hm]; rfl
    _ = ∫ x, f (θ+t) (translateConfig t x) ∂B.configurationLaw :=
      integral_map (continuous_translateConfig t).aemeasurable (hc _).aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ fun x => congrArg (fun E : Phys => ‖E‖^2)
      (B.configurationField_translate η t ht x θ))

private theorem descend_cell (l : ℕ) (hl : 1 ≤ l) {f : Cell → ℝ} (hc : Continuous f)
    (periodic : ∀ t : Cell, l • t = 0 → ∀ θ, f (θ+t) = f θ) :
    ∃ F : C(Cell, ℝ), ∀ θ, F (l • θ) = f θ := by
  let q := fun θ : Cell => l • θ
  have surj : Function.Surjective q := by
    simpa only [q, natCast_zsmul] using DivisibleBy.surjective_smul Cell ℤ
      (show (l : ℤ) ≠ 0 by omega)
  let inv := Function.surjInv surj
  let F := f ∘ inv
  have eqn : F ∘ q = f := by
    funext θ
    have h := Function.rightInverse_surjInv surj (q θ)
    have ht : l • (inv (q θ)-θ) = 0 := by
      rw [nsmul_sub]; exact sub_eq_zero.mpr h
    simpa only [F, Function.comp_apply, add_sub_cancel] using periodic _ ht θ
  have hq : Topology.IsQuotientMap q := .of_surjective_continuous surj (continuous_id.const_smul l)
  exact ⟨⟨F, hq.continuous_iff.mpr (eqn ▸ hc)⟩, fun θ => congrFun eqn θ⟩

/-- Averaging the actual full intensity over the primitive translates
always gives a continuous primitive profile. Its physical mass is the
full Dirichlet mass divided by the number of primitive cells. This
statement makes no symmetry assumption on the probability law. -/
theorem GibbsCell.averaged_primitive_expectedFieldSquare {Λ : Lattice} {M : NeutralMotif Λ}
    {β : ℝ} {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear) :
    ∃ F : C(Cell, ℝ), (∀ θ, 0 ≤ F θ) ∧
      (∀ θ : Cell, F (l • θ) = (∑ j : Fin 3 → Fin l,
        B.expectedFieldSquare η (θ + toCell (fun i => ((j i : ℕ) : ℝ)/l))) / (l : ℝ)^3) ∧
      (∫ θ, F θ ∂cellMeasure Λ) =
        (∫ θ, B.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) / (l : ℝ)^3 := by
  classical
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let f := B.expectedFieldSquare η
  let E := periodEquiv l hl
  let _ : Fintype (periods l) := Fintype.ofEquiv _ E
  let g (θ : Cell) := (∑ j : Fin 3 → Fin l, f (θ + copyPoint l j)) / (l : ℝ)^3
  have hf : Continuous f := B.continuous_expectedFieldSquare η
  have hp (j : Fin 3 → Fin l) : Continuous (fun θ => f (θ + copyPoint l j)) :=
    hf.comp (continuous_id.add continuous_const)
  have hg : Continuous g := (continuous_finsetSum _ fun j _ => hp j).div_const _
  have hper (t : Cell) (ht : l • t = 0) (θ : Cell) : g (θ+t) = g θ := by
    let s : periods l := ⟨t,ht⟩
    let a := fun u : periods l => f (θ+u)
    apply congrArg (· / (l : ℝ)^3)
    change (∑ j, f (θ+t+(E j : Cell))) = ∑ j, a (E j)
    have eqn (v : periods l) : f (θ+t+(v : Cell)) = a (v+s) := by
      change f (θ+t+v) = f (θ+(v+t)); congr 1; abel
    simp_rw [eqn]
    rw [E.sum_comp (fun v => a (v+s)), E.sum_comp a]
    exact Equiv.sum_comp (Equiv.addRight s) a
  obtain ⟨F,hF⟩ := descend_cell l hl hg hper
  have hz : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  have mass : (∫ θ, g θ ∂μcell) = ∫ θ, f θ ∂μcell := by
    change (∫ θ, (∑ j, f (θ+copyPoint l j)) / (l : ℝ)^3 ∂μcell) = _
    simp only [div_eq_mul_inv, integral_mul_const, integral_finsetSum _ fun j _ =>
      (hp j).integrable_of_hasCompactSupport (.of_compactSpace _), integral_add_right_eq_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    field_simp
  refine ⟨F, fun θ => ?_, hF, ?_⟩
  · obtain ⟨p,hp⟩ := DivisibleBy.surjective_smul Cell ℤ (show (l : ℤ) ≠ 0 by omega) θ
    have hk : l • p = θ := by simpa only [natCast_zsmul] using hp
    rw [← hk, hF]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · have hm : (∫ θ, F θ ∂μcell) = ∫ θ, f θ ∂μcell := by
      rw [← integral_fold l hl F.continuous]
      simpa only [hF] using mass
    simp only [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le,
      ENNReal.toReal_ofReal (vol_pos (Λ.supercell l hl)).le, smul_eq_mul, hm]
    rw [supercell_volume]
    change Λ.vol * (∫ θ, f θ ∂μcell) = _ * (∫ θ, f θ ∂μcell) / (l : ℝ)^3
    field_simp

end ThermalCrystals.PhysicalBoundary
