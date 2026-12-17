import ThermalCrystals.Ground.LocalGateCollar
import ThermalCrystals.Ground.NormingExteriorForm

/-! Test in the exact 2s/ℓ hole while retaining the original shift and graph. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private column_diag from ThermalCrystals.Ground.TwoHoleFormPolarization

private theorem same_pair_inclusion {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D D' : Set H} {b : H → H → ℂ}
    (Q : NormingFormRealization.{0,0} H D b) (R : NormingFormRealization.{0,0} H D' b)
    (sub : D' ⊆ D) :
    ∃ i : R.Carrier →ₗᵢ[ℂ] Q.Carrier, (∀ z, Q.evaluation (i z) = R.evaluation z) ∧
      ∀ z, Q.evaluation z ∈ D' → ∃ y, i y = z := by
  have inj : Function.Injective Q.evaluation := by
    intro x y e
    apply ext_inner_right ℂ
    intro z
    rw [Q.represents,Q.represents,e]
  choose f hf using fun z : R.Carrier =>
    (Q.mem_domain_iff _).mp (sub ((R.mem_domain_iff _).mpr ⟨z,rfl⟩))
  let i : R.Carrier →ₗᵢ[ℂ] Q.Carrier := {
    toFun := f
    map_add' := by
      intro x y
      apply inj
      rw [hf,map_add,map_add,hf,hf]
    map_smul' := by
      intro a x
      apply inj
      rw [RingHom.id_apply,hf,map_smul,map_smul,hf]
    norm_map' := by
      intro x
      have pair : inner ℂ (f x) (f x) = inner ℂ x x := by
        rw [Q.represents,hf,R.represents]
      have h := congrArg Complex.re pair
      rw [show (inner ℂ (f x) (f x)).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) (f x),
        show (inner ℂ x x).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) x] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }
  refine ⟨i,hf,?_⟩
  intro z hz
  obtain ⟨y,hy⟩ := (R.mem_domain_iff _).mp hz
  exact ⟨y,inj ((hf y).trans hy)⟩

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- Every retained form vector on the open gate is an actual vector of the
tested-equation realization. No second shift or change of Green function. -/
theorem retained_test_hole {hn : M.q*l^3 = n+2} {gr : GreenLocalRepresentative S E.cell.green}
    {X Y : Cell} {s β C : ℝ} (hs : 0 < s) (hb : β ≤ s/2)
    (Q : E.NormingExteriorForm hn gr X Y (β/(l:ℝ)) C) :
    let σ := 2*s/(l:ℝ)
    ∃ R : E.NormingExteriorForm hn gr X Y σ C, ∃ i : R.Carrier →ₗᵢ[ℂ] Q.Carrier,
      (∀ z, Q.evaluation (i z) = R.evaluation z) ∧
      ∀ (K : ℝ) (f : Fin 2 → Rep n) (z : Q.Carrier),
        (∀ᵐ p ∂columnMeasure' S n, Q.evaluation z p ≠ 0 → 0 < LocalGate.physical X Y s l K f p.2.2.2) →
        twoHoleSmoothMask S n X Y σ (Q.evaluation z) = Q.evaluation z ∧
        TwoHoleFormDomain X Y σ (Q.evaluation z) ∧ ∃ y, i y = z := by
  intro σ
  have lp : (0:ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hp : 0 < σ := div_pos (by positivity) lp
  have le : β/(l:ℝ) ≤ σ := div_le_div_of_nonneg_right (by linarith) lp.le
  have sub (v : ColumnSpace' S n) (hv : TwoHoleFormDomain X Y σ v) :
      TwoHoleFormDomain X Y (β/(l:ℝ)) v := by
    refine ⟨hv.fermion,hv.memH1,hv.kin_summable,?_⟩
    filter_upwards [hv.exterior] with p h
    intro outside
    exact h fun mem => outside fun k =>
      ⟨(mul_le_mul_of_nonneg_left le (by norm_num)).trans (mem k).1,
       (mul_le_mul_of_nonneg_left le (by norm_num)).trans (mem k).2⟩
  have mass (v : ColumnSpace' S n) (hv : TwoHoleFormDomain X Y σ v) :
      ‖v‖^2 ≤ E.twoHoleRegularForm hn gr X Y (twoHoleSiteCharge M l hl X)
        (twoHoleSiteCharge M l hl Y) 0 0 v + C*‖v‖^2 := by
    obtain ⟨z,hz⟩ := (Q.mem_domain_iff v).mp (sub v hv)
    have diag := congrArg Complex.re (Q.represents z z)
    rw [show (inner ℂ z z).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) z,hz,column_diag] at diag
    have norm := (Q.evaluation.le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
    rw [hz] at norm
    exact (pow_le_pow_left₀ (norm_nonneg _) norm 2).trans_eq diag
  obtain ⟨R⟩ := E.exists_normingExteriorForm hn gr X Y hp C mass
  obtain ⟨i,ev,onto⟩ := same_pair_inclusion Q R (fun {v} hv => sub v hv)
  refine ⟨R,i,ev,?_⟩
  intro K f z inside
  have dom : TwoHoleFormDomain X Y (β/(l:ℝ)) (Q.evaluation z) := (Q.mem_domain_iff _).mpr ⟨z,rfl⟩
  have small : 2*σ ≤ 8*s/(l:ℝ) := by unfold σ; field_simp; linarith
  obtain ⟨fixed,mem⟩ := LocalGate.admissible hl hs hp small dom inside
  exact ⟨fixed,mem,onto z mem⟩

end GroundCell
end ThermalCrystals.Ground
