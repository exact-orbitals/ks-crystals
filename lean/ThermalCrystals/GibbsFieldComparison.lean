module

public import ThermalCrystals.ClampedCoulombEnergy
public import ThermalCrystals.GibbsFieldProfile
public import ThermalCrystals.ClampedCopies

/-! Primitive translations of the Coulomb energy, of the field of a configuration, and of the
expected squared field. -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Interacting

/-- The configuration with every electron translated by `t` and the spins unchanged. -/
def translateConfig {N : ℕ} (t : Cell) (x : SectorConfig N) : SectorConfig N :=
  fun i => ((x i).1+t, (x i).2)

/-- The Coulomb energy is invariant under translation of all electrons by a primitive period. -/
theorem coulomb_primitive_translation {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (t : Cell) (ht : l • t = 0) (x : SectorConfig (M.q*l^3)) :
    coulomb M l hl G (translateConfig t x) = coulomb M l hl G x := by
  classical
  let _ := M.fintypeSite
  unfold coulomb
  simp only [translateConfig, add_sub_add_right_eq_sub, ClampedCopies.nuclear_copy_point]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin 3 → Fin l)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, ← Finset.mul_sum, ClampedCopies.sum_translate l hl _ t ht]

private theorem continuous_translateConfig {N : ℕ} (t : Cell) :
    Continuous (translateConfig (N := N) t) :=
  continuous_pi fun i => ((continuous_fst.comp (continuous_apply i)).add continuous_const).prodMk
    (continuous_snd.comp (continuous_apply i))

/-- Translating the electrons and the observation point by a primitive period leaves the field
unchanged. -/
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

/-- The law of the configuration is invariant under translation of all electrons by a primitive
period. -/
def StateMixture.Invariant {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : StateMixture M β l hl) : Prop :=
  ∀ t : Cell, l • t = 0 → Measure.map (translateConfig t) B.configurationLaw = B.configurationLaw

/-- The expected squared field of an invariant mixture has every primitive period. -/
theorem StateMixture.expectedFieldSquare_translate {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : StateMixture M β l hl) (inv : B.Invariant) (η : NeutralSmear)
    (t : Cell) (ht : l • t = 0) (θ : Cell) :
    B.expectedFieldSquare η (θ+t) = B.expectedFieldSquare η θ := by
  let S := Λ.supercell l hl
  let f (q : Cell) (x : SectorConfig (M.q*l^3)) := ‖neutralField S B.green η (chargeList M hl x) q‖^2
  have hc (q) : Continuous (f q) :=
    ((B.continuous_configurationField η).comp (continuous_const.prodMk continuous_id)).norm.pow 2
  calc
    _ = ∫ x, f (θ+t) x ∂Measure.map (translateConfig t) B.configurationLaw := by rw [inv t ht]; rfl
    _ = ∫ x, f (θ+t) (translateConfig t x) ∂B.configurationLaw :=
      integral_map (continuous_translateConfig t).aemeasurable (hc _).aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ fun x => congrArg (fun E : Phys => ‖E‖^2)
      (B.configurationField_translate η t ht x θ))

/-- A continuous function with every period `j / l` is a continuous function of `l θ`. -/
theorem descend_period (l : ℕ) (hl : 1 ≤ l) {f : Cell → ℝ} (hc : Continuous f)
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

end ThermalCrystals.Interacting
