module

public import ThermalCrystals.TaggedHessianCoulombTerm
public import ThermalCrystals.Ground.EmptyShellPartition
public import ThermalCrystals.Ground.AnnulusOrbital

/-! # The form bound from an electron placed in an empty shell

The number of spectators near the tag determines the width of an empty shell about the tag. The
kinetic energy of a normalized radial orbital in that shell and the localization error of the
cutoffs are both at most a constant times the squared local count. The constant does not depend on
the lattice, the position of the tag, the number of spectators or the radius. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Spectator SmoothMultiplier ShellExcision ShellSelection

/-- **Empty shells.** About every point there is a `ShellFamily` whose orbitals are radial and
supported in the ball of radius `b`. Its error is at most a constant times the squared count of the
spectators in the ball of radius `2 * b`, divided by `b ^ 2`. -/
theorem exists_radialShellFamily :
    ∃ C ≥ (0 : ℝ), ∀ (S : Lattice) (y : Phys) {b : ℝ}, 0 < b →
      2*b < greenInjectivityRadius S → ∀ n : ℕ,
      ∃ F : ShellFamily S n (fun q => (1+electronCount (torusBall S y (2*b)) q)^2) (C/b^2),
        ∃ ρ : F.ι → Phys → ℝ, ∀ α, IsRadialOrbital S (greenProjection S y) b (ρ α) (F.f α) := by
  classical
  obtain ⟨A,hA,gates⟩ := emptyShellPartition
  obtain ⟨B,hB,packet⟩ := exists_annulusOrbital
  let C := max A (65536*B)
  refine ⟨C, hA.trans (le_max_left ..), ?_⟩
  intro S y b hb fit n
  obtain ⟨χ,D,part,symm,core,active,ims⟩ := gates S y hb fit n
  let J (α : Index n) := shellCount α.1.val
  let shell (α : Index n) := annulusOrbitalCell S (greenProjection S y) 0
    {v : Phys | |‖v‖ - radius b α.2| ≤ width b (J α)/2}
  have each (α : Index n) := by
    have hw := width_pos hb (shellCount_pos α.1.val)
    obtain ⟨lo,hi⟩ := radius_bounds hb α.2
    exact packet hw lo.le (by linarith : radius b α.2 + width b (J α)/2 < b)
      S (by linarith) (greenProjection S y) 0
  choose ρ f H hrad hnorm hf hK kin using each
  let F : ShellFamily S n (fun q => (1+electronCount (torusBall S y (2*b)) q)^2) (C/b^2) :=
    { ι := Index n
      χ := χ
      D := D
      sum_sq := part
      symm := symm
      ims_bound := fun q => by
        apply (ims q).trans
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)) (sq_nonneg _)
      f := f
      f_graph := H
      f_norm := hnorm
      core := shell
      f_core := hf
      Kf_core := hK
      cutoff_core := fun α q => core α 0 q
      kin_bound := fun α q hχ => by
        let N := electronCount (torusBall S y (2*b)) q
        have hN : 0 ≤ N := (electronCount_le _ q).1
        have area : (J α : ℝ)^2 ≤ (16*(1+N))^2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (active α q hχ) 2
        have jpos : 0 < (J α : ℝ) := by exact_mod_cast shellCount_pos α.1.val
        calc
          _ ≤ B/(width b (J α))^2 := kin α
          _ = (256*B)*(J α : ℝ)^2/b^2 := by unfold width; field_simp; ring
          _ ≤ (256*B)*(16*(1+N))^2/b^2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left area (by positivity)) (sq_nonneg _)
          _ = (65536*B)/b^2*(1+N)^2 := by ring
          _ ≤ C/b^2*(1+N)^2 := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg _)) (sq_nonneg _) }
  exact ⟨F, ρ, hrad⟩

/-- The squared local count is integrable against the density of every `L²` vector. -/
theorem integrable_shell_count {S : Lattice} {n : ℕ} (y : Phys) (b : ℝ) (w : SpaceSpinL2 S n) :
    Integrable (fun q => (1+electronCount (torusBall S y (2*b)) q)^2 * ‖w q‖^2)
      (fermionConfigMeasure S n) := by
  let U := torusBall S y (2*b)
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  apply h.bdd_mul (c := (1+(n:ℝ))^2)
  · exact (((measurable_electronCount (N := n) (measurableSet_radialCoreBall S y (2*b))).const_add 1).pow_const 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun q => ?_
    have bounds := electronCount_le U q
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by linarith [bounds.1]) (by linarith [bounds.2]) 2

/-- **The form bound away from the nuclei.** For almost every position of the tag with no nucleus in
the ball of radius `b`, the form of the other electrons is at least minus a constant times the
squared count in the ball of radius `2 * b`, divided by `b ^ 2`. -/
theorem GroundCell.ae_radialShell_form_lower :
    ∃ C ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl), let S := Λ.supercell l hl
      ∀ᵐ z ∂cellMeasure S, ∀ (y : Phys), greenProjection S y = z →
      ∀ {b : ℝ}, 0 < b → 2*b < greenInjectivityRadius S → AwayFromNuclei M l hl b z →
      ∀ (w : SpaceSpinL2 S (spectators M l)), w ∈ FermionSpace S (spectators M l) →
      ∀ (hw : sectorMemH2 S w),
        -(2*(C/b^2)) * ∫ q, (1+electronCount (torusBall S y (2*b)) q)^2 * ‖w q‖^2
          ∂fermionConfigMeasure S (spectators M l) ≤
        (inner ℂ w (sectorKinOp S w hw)).re +
          (∫ q, taggedCoulomb M l hl E.cell.green z q * ‖w q‖^2 ∂fermionConfigMeasure S (spectators M l)) -
          E.groundEnergy * ‖w‖^2 := by
  obtain ⟨C,hC,build⟩ := exists_radialShellFamily
  refine ⟨C,hC,?_⟩
  intro Λ M l hl E S
  filter_upwards [E.ae_shell_form_lower] with z hz
  intro y hproj b hb fit clear w hwF hw
  obtain ⟨F,ρ,rad⟩ := build S y hb fit (spectators M l)
  exact hz clear F (r := fun _ => b) (ρ := ρ) (hproj ▸ rad) (fun _ => le_rfl)
    w hwF hw (integrable_shell_count y b w)

end ThermalCrystals.Ground
