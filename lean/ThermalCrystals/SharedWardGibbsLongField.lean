import ThermalCrystals.GibbsFieldProfile
import ThermalCrystals.SharedWardFoldedForce

/-! The long-field mark uses the full interacting charge list. The restoring
smear is tested at the actual tag with either spin in physical coordinates. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

private theorem continuous_red (S : Lattice) : Continuous (fun v => toCell (toCoord S v)) :=
  (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp
    ((Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)

/-- The full neutral electric field smeared a second time at a tagged position. -/
def GibbsCell.restoredFieldMark (B : GibbsCell M β l hl) (η : NeutralSmear)
    (i : Fin N) (x : SectorConfig N) : Phys :=
  let S := Λ.supercell l hl
  ∫ r : Phys, η.profile r • neutralField S B.green η (chargeList M hl x) ((x i).1-toCell (toCoord S r))

private theorem continuous_smear_mark {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] (S : Lattice) (η : NeutralSmear)
    {q : X → Cell} (hq : Continuous q) {G : Cell × X → Phys} (hG : Continuous G) :
    Continuous (fun x => ∫ r : Phys, η.profile r • G (q x - toCell (toCoord S r), x)) := by
  let f (x : X) (r : Phys) := η.profile r • G (q x-toCell (toCoord S r),x)
  have m : Continuous (fun z : X × Phys => (q z.1 - toCell (toCoord S z.2), z.1)) :=
    ((hq.comp continuous_fst).sub ((continuous_red S).comp continuous_snd)).prodMk continuous_fst
  have h : Continuous f.uncurry := (η.smooth.continuous.comp continuous_snd).smul (hG.comp m)
  have int (x : X) : (∫ r in tsupport η.profile, f x r) = ∫ r, f x r := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    change η.profile r • _ = 0
    rw [image_eq_zero_of_notMem_tsupport hr,zero_smul]
  exact (continuous_parametric_integral_of_continuous (f:=f) h η.compact).congr int

theorem GibbsCell.continuous_restoredFieldMark (B : GibbsCell M β l hl) (η : NeutralSmear) (i : Fin N) :
    Continuous (B.restoredFieldMark η i) :=
  continuous_smear_mark (X:=SectorConfig N) (Λ.supercell l hl) η
    (G:=fun t : Cell × SectorConfig N => neutralField (Λ.supercell l hl) B.green η (chargeList M hl t.2) t.1)
    (q:=fun x : SectorConfig N => (x i).1)
    (continuous_fst.comp (continuous_apply i)) (B.continuous_configurationField η)

/-- The signed full-field mark costs the unweighted field energy on one padded
physical patch. The estimate is independent of the tag, spin, and volume. -/
theorem GibbsCell.restoredFieldMark_patch_bound (B : GibbsCell M β l hl) (η : NeutralSmear)
    (i : Fin N) (x : SectorConfig N) (a : Fin 3 → ℝ) (v : Phys) {O : Set Phys}
    (hO : IsCompact O) (hc : ∀ r ∈ tsupport η.profile, v-r ∈ O)
    (tag : (x i).1=toCell (a+toCoord (Λ.supercell l hl) v)) :
    ‖B.restoredFieldMark η i x‖ ≤ Real.sqrt (∫ r, ‖η.profile r‖^2) *
      Real.sqrt (WardShell.fieldEnergy O (fullSmearChart B η x a)) := by
  let S := Λ.supercell l hl
  let E (y : Phys) := neutralField S B.green η (chargeList M hl x) (toCell (a+toCoord S y))
  let w (y : Phys) := η.profile (v-y)
  have cE : Continuous E := (neutralField_continuous S B.green_eq η _).comp
    (show Continuous (fun y => toCell a + toCell (toCoord S y)) from continuous_const.add (continuous_red S))
  have wzero (y : Phys) (hy : y ∉ O) : w y = 0 := by
    by_contra h
    have hh := hc (v-y) (subset_tsupport η.profile h)
    exact hy (by simpa only [sub_sub_cancel] using hh)
  have pos (r : Phys) : (x i).1-toCell (toCoord S r) = toCell (a+toCoord S (v-r)) := by
    rw [tag,show toCoord S (v-r) = toCoord S v - toCoord S r from Matrix.mulVec_sub _ _ _]
    simp only [← add_sub_assoc]
    rfl
  have int : B.restoredFieldMark η i x = ∫ y in O, w y • E y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [wzero y hy,zero_smul])]
    rw [← integral_sub_left_eq_self (fun y : Phys => w y • E y) volume v]
    change (∫ r, η.profile r • neutralField S B.green η (chargeList M hl x) ((x i).1-toCell (toCoord S r))) = _
    simp only [w,sub_sub_cancel,pos,E]
  have hmE : MemLp E 2 (volume.restrict O) :=
    (memLp_two_iff_integrable_sq_norm cE.aestronglyMeasurable).mpr ((cE.norm.pow 2).continuousOn.integrableOn_compact hO)
  have hmW : MemLp w 2 volume := (η.smooth.continuous.memLp_of_hasCompactSupport η.compact).comp_measurePreserving
    (volume.measurePreserving_sub_left v)
  have cs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp w (ENNReal.ofReal 2) (volume.restrict O) by simpa using hmW.mono_measure (Measure.restrict_le_self (s:=O)))
    (show MemLp (fun y => ‖E y‖) (ENNReal.ofReal 2) (volume.restrict O) by simpa using hmE.norm)
  have normW : (∫ y in O, ‖w y‖^2) = ∫ r, ‖η.profile r‖^2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [wzero y hy])]
    exact integral_sub_left_eq_self (fun r => ‖η.profile r‖^2) volume v
  rw [int,fullSmearChart_energy]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul]
  simpa only [Real.rpow_two,Real.norm_of_nonneg (norm_nonneg _),← Real.sqrt_eq_rpow,normW,E] using cs

/-- Spatial disintegration of the restored field in the actual canonical law. -/
theorem GibbsCell.restoredField_spatial (B : GibbsCell M β l hl) (η : NeutralSmear)
    {H : ℝ≥0} (cap : ∀ᵐ x ∂cellMeasure Λ, B.primitiveDensity x ≤ (H:ℝ)) :
    ∃ F : Cell → Phys, MemLp F (ENNReal.ofReal (3/2)) (cellMeasure Λ) ∧
      (∀ U, MeasurableSet U → (∫ x in U, F x ∂cellMeasure Λ) =
        ∫ z in U ×ˢ univ, z.2 ∂B.foldedMarkLaw (B.restoredFieldMark η)) ∧
      (∫ x, ‖F x‖^(3/2:ℝ) ∂cellMeasure Λ) ≤ Real.sqrt H *
        (((l:ℝ)^3)⁻¹ * ∑ i : Fin N, ∫ x, ‖B.restoredFieldMark η i x‖^(3/2:ℝ) ∂B.configurationLaw) := by
  have c := B.continuous_restoredFieldMark η
  apply B.folded_mark_force_three_halves (fun i => (c i).measurable)
    (fun i => (c i).integrable_of_hasCompactSupport (.of_compactSpace _)) _ cap
  intro i
  exact ((c i).norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport (.of_compactSpace _)

end ThermalCrystals.PhysicalBoundary
