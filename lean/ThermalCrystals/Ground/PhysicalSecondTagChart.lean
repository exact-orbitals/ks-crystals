import ThermalCrystals.Ground.NormingExteriorForm
import ThermalCrystals.Ground.TwoHoleFormChart

/-! # The varying second-tag form on its common physical Hilbert carrier -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private column_diag from ThermalCrystals.Ground.TwoHoleFormPolarization

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ}

def referenceChartPair (Q : Γ.NormingExteriorForm hN gr X Y δ C)
    (u v : Q.Carrier) (z : Phys × Phys) : ℂ :=
  Γ.twoHoleShiftedFormPair hN gr X Y C z.1 z.2 (Q.evaluation u) (Q.evaluation v)

def secondTagFormPair (Q : Γ.NormingExteriorForm hN gr X Y δ C)
    (u v : Q.Carrier) (y : Phys) : ℝ := (referenceChartPair Q u v (0,y)).re

/-- One physical form space and one shift realize the complete chart. All
comparison and matrix-derivative constants are chosen before the ensemble. -/
structure PhysicalSecondTagChart (Q : Γ.NormingExteriorForm hN gr X Y δ C) (a D : ℝ) (K : ℕ → ℝ) : Prop where
  comparison : ∀ y∈closedBall (0:Phys) a, ∀ v : Q.Carrier,
    (1/D)*‖v‖^2≤ secondTagFormPair Q v v y ∧ secondTagFormPair Q v v y≤D*‖v‖^2
  regular : ∀ u v z, ‖z‖≤a → ContDiffAt ℝ ∞ (referenceChartPair Q u v) z
  jets : ∀ d u v z, ‖z‖≤a → ‖iteratedFDeriv ℝ d (referenceChartPair Q u v) z‖ ≤ K d*(‖u‖*‖v‖)
end GroundCell

/-- The reference norm is the physical shifted form itself. The inequalities at
`(0,y)` have factors `D` and `1/D` on that same carrier. -/
theorem exists_physical_secondTagChart {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (ne : c≠R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ D ≥ (1:ℝ),
    ∃ K : ℕ → ℝ, (∀ d, 0≤K d) ∧ ∃ l₀ : ℕ,
    ∀ l (hl : 1≤l), l₀≤l → ∀ (Γ : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
      (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    ∃ Q : Γ.NormingExteriorForm hN gr X Y (δ/(l:ℝ)) C, GroundCell.PhysicalSecondTagChart Q a D K := by
  obtain ⟨δ₀,h₀,pick⟩ := GroundCell.exists_twoHole_common_form_bounds M ne
  refine ⟨δ₀,h₀,?_⟩
  intro δ hδ small
  obtain ⟨a,ha,C,hC,D,hD,l₀,all⟩ := pick δ hδ small
  choose K hK controls using all
  refine ⟨a,ha,C,hC,D,hD,K,hK,l₀,?_⟩
  intro l hl large Γ n hN gr S X Y
  let V := fun (u : ColumnSpace' S n) (z : Phys × Phys) => Γ.twoHoleRegularForm hN gr X Y
    (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) z.1 z.2 u+C*‖u‖^2
  let Dom := TwoHoleFormDomain X Y (δ/(l:ℝ)) (S:=S) (n:=n)
  have cmp (u : ColumnSpace' S n) (hu : Dom u) (z z' : Phys × Phys) (hz : ‖z‖≤a) (hz' : ‖z'‖≤a) :
      ‖u‖^2≤V u z ∧ V u z≤D*V u z' := (controls 0 l hl large Γ hN gr).1 u hu z z' hz hz'
  have zero : ‖(0:Phys × Phys)‖≤a := by simpa using ha.le
  have lp : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
  obtain ⟨Q⟩ := Γ.exists_normingExteriorForm hN gr X Y (div_pos hδ lp) C
    (fun u hu => (cmp u hu 0 0 zero zero).1)
  have dom (v : Q.Carrier) : Dom (Q.evaluation v) := (Q.mem_domain_iff _).2 ⟨v,rfl⟩
  have normRef (v : Q.Carrier) : V (Q.evaluation v) 0=‖v‖^2 :=
    (column_diag Γ hN gr X Y C 0 0 (Q.evaluation v)).symm.trans
      ((congrArg Complex.re (Q.represents v v)).symm.trans (inner_self_eq_norm_sq (𝕜:=ℂ) v))
  refine ⟨Q,⟨?_,?_,?_⟩⟩
  · intro y hy v
    have yy : ‖((0:Phys),y)‖≤a := by simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp hy
    have hi := (cmp _ (dom v) (0,y) 0 yy zero).2
    have lo := (cmp _ (dom v) 0 (0,y) zero yy).2
    rw [normRef v] at hi lo
    rw [show GroundCell.secondTagFormPair Q v v y = V (Q.evaluation v) (0,y) from column_diag Γ hN gr X Y C 0 y _]
    refine ⟨?_,hi⟩
    rw [one_div,←div_eq_inv_mul]
    exact (div_le_iff₀ (zero_lt_one.trans_le hD)).mpr (by linarith only [lo])
  · intro u v z hz
    exact ((controls 0 l hl large Γ hN gr).2 _ _ (dom u) (dom v) z hz).1
  · intro d u v z hz
    have h := ((controls d l hl large Γ hN gr).2 _ _ (dom u) (dom v) z hz).2
    change ‖iteratedFDeriv ℝ d (GroundCell.referenceChartPair Q u v) z‖≤K d*(Real.sqrt (V (Q.evaluation u) 0)*Real.sqrt (V (Q.evaluation v) 0)) at h
    simpa only [normRef,Real.sqrt_sq (norm_nonneg _)] using h
end ThermalCrystals.Ground
