import ThermalCrystals.SharedTaggedHessianCoulombTerm
import ThermalCrystals.Ground.ShellFamilyGates
import ThermalCrystals.Ground.ShellRadialPacket

/-! # An empty-shell family on the physical spectator sector

At a receiver inside an embedded ball, the local particle count chooses the
shell scale. The kinetic price of reinserting a radial unit packet and the IMS
cost of the gates are both controlled by the squared local count. The constant
is independent of the lattice, receiver, spin, number of spectators and radius. -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator GateKinetic ShellExcision ShellSelection

/-- A concrete `ShellFamily` with the spin-summed radial packet at every gate.
The receiver is the projection of the physical centre, and all smear radii
are exactly `b`. The cost uses both spins in the local ball of radius `2*b`. -/
theorem exists_radialShellFamily :
    ∃ C ≥ (0 : ℝ), ∀ (S : Lattice) (y : Phys) {b : ℝ}, 0 < b →
      2*b < greenInjectivityRadius S → ∀ (n : ℕ) (spin : Fin 2),
      ∃ F : ShellFamily S n (fun q => (1+taggedCount (radialCoreBall S y (2*b)) q)^2) (C/b^2),
        ∃ ρ : F.ι → Phys → ℝ, (∀ α, IsRadialPacket S (greenProjection S y) b (ρ α) (F.f α)) ∧
        ∀ α, ∀ᵐ p ∂spaceSpinMeasure S, p.2 ≠ spin → F.f α p = 0 := by
  classical
  obtain ⟨A,hA,gates⟩ := physicalGates
  obtain ⟨B,hB,packet⟩ := exists_shellRadialPacket
  let C := max A (65536*B)
  refine ⟨C, hA.trans (le_max_left ..), ?_⟩
  intro S y b hb fit n spin
  obtain ⟨χ,D,part,symm,core,active,ims⟩ := gates S y hb fit n
  let J (α : Index n) := shellCount α.1.val
  let shell (α : Index n) := shellPacketCore S (greenProjection S y) spin
    {v : Phys | |‖v‖ - radius b α.2| ≤ width b (J α)/2}
  have each (α : Index n) := by
    have hw := width_pos hb (shellCount_pos α.1.val)
    obtain ⟨lo,hi⟩ := radius_bounds hb α.2
    exact packet hw lo.le (by linarith : radius b α.2 + width b (J α)/2 < b)
      S (by linarith) (greenProjection S y) spin
  choose ρ f H hrad hnorm hf hK kin using each
  let F : ShellFamily S n (fun q => (1+taggedCount (radialCoreBall S y (2*b)) q)^2) (C/b^2) :=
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
      gate_core := fun α q => core α spin q
      kin_bound := fun α q hχ => by
        let N := taggedCount (radialCoreBall S y (2*b)) q
        have hN : 0 ≤ N := (taggedCount_le _ q).1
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
  refine ⟨F,ρ,hrad,?_⟩
  intro α
  filter_upwards [hf α] with p hp hs
  exact hp (fun mem => hs mem.1)

/-- The squared count weight is integrable against every physical L² column. -/
theorem integrable_shell_count {S : Lattice} {n : ℕ} (y : Phys) (b : ℝ) (w : SpaceSpinL2 S n) :
    Integrable (fun q => (1+taggedCount (radialCoreBall S y (2*b)) q)^2 * ‖w q‖^2)
      (fermionConfigMeasure S n) := by
  let U := radialCoreBall S y (2*b)
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  apply h.bdd_mul (c := (1+(n:ℝ))^2)
  · exact (((measurable_taggedCount (N := n) (measurableSet_radialCoreBall S y (2*b))).const_add 1).pow_const 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun q => ?_
    have bounds := taggedCount_le U q
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by linarith [bounds.1]) (by linarith [bounds.2]) 2

/-- The sector form bound after instantiating the constructed family. One
full-measure set works for every lift, radius and physical graph vector. -/
theorem GroundCell.ae_radialShell_form_lower :
    ∃ C ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl), let S := Λ.supercell l hl
      ∀ᵐ z ∂cellMeasure S, ∀ (y : Phys), greenProjection S y = z →
      ∀ {b : ℝ}, 0 < b → 2*b < greenInjectivityRadius S → NucleusFreeReceiver M l hl b z →
      ∀ (w : SpaceSpinL2 S (spectators M l)), w ∈ FermionSpace S (spectators M l) →
      ∀ (hw : sectorMemH2 S w),
        -(2*(C/b^2)) * ∫ q, (1+taggedCount (radialCoreBall S y (2*b)) q)^2 * ‖w q‖^2
          ∂fermionConfigMeasure S (spectators M l) ≤
        (inner ℂ w (sectorKinOp S w hw)).re +
          (∫ q, taggedCoulomb M l hl E.cell.green z q * ‖w q‖^2 ∂fermionConfigMeasure S (spectators M l)) -
          E.groundEnergy * ‖w‖^2 := by
  obtain ⟨C,hC,build⟩ := exists_radialShellFamily
  refine ⟨C,hC,?_⟩
  intro Λ M l hl E S
  filter_upwards [E.ae_shell_form_lower'] with z hz
  intro y hproj b hb fit clear w hwF hw
  obtain ⟨F,ρ,rad,_⟩ := build S y hb fit (spectators M l) 0
  exact hz clear F (r := fun _ => b) (ρ := ρ) (hproj ▸ rad) (fun _ => le_rfl)
    w hwF hw (integrable_shell_count y b w)

end ThermalCrystals.Ground
