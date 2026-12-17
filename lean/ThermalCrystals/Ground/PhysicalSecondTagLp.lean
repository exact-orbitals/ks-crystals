import ThermalCrystals.Ground.PhysicalSecondTagLine

/-! # Physical coefficients for the lifted second-tag energy -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K)

theorem PhysicalSecondTagFields.symmetric (ha : 0<a) (d : ℕ) (dir : Fin d → Phys) (y : Phys) :
    (F.op d dir y).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (F.op d dir y u) v=inner ℝ u (F.op d dir y v)
  rw [real_inner_comm (F.op d dir y v),F.clip_pair,F.clip_pair]
  have hy := mem_closedBall_zero_iff.mp (chartClip_mem ha y)
  cases d with
  | zero =>
    change secondTagFormPair Q u v _=secondTagFormPair Q v u _
    rw [F.matrix.value _ hy,F.matrix.value _ hy,realMultiplierPair_symm _ _ u v]
    congr 1
    exact inner_re_symm (𝕜:=ℂ) u v
  | succ d =>
    rw [F.matrix.derivative _ (Nat.succ_pos _) dir _ hy,F.matrix.derivative _ (Nat.succ_pos _) dir _ hy]
    exact realMultiplierPair_symm ..

private theorem fieldMemLp (d : ℕ) (dir : Fin d → Phys) :
    MemLp (F.op d dir) ∞ (volume : Measure Phys) :=
  memLp_top_of_bound (F.continuous d dir).aestronglyMeasurable _ (Eventually.of_forall (F.bound d dir))

/-- The true form coefficient as the essentially bounded field used by the
mixed energy and its flux. -/
def PhysicalSecondTagFields.lp (d : ℕ) (dir : Fin d → Phys) :
    Lp (Q.Carrier →L[ℝ] Q.Carrier) ∞ (volume : Measure Phys) := (fieldMemLp F d dir).toLp _

theorem PhysicalSecondTagFields.lp_ae (d : ℕ) (dir : Fin d → Phys) :
    ⇑(F.lp d dir) =ᵐ[volume] F.op d dir := (fieldMemLp F d dir).coeFn_toLp

theorem PhysicalSecondTagFields.lp_bound (d : ℕ) (dir : Fin d → Phys) :
    ∀ᵐ y ∂volume, ‖F.lp d dir y‖≤K d*(∏ i, ‖dir i‖) := by
  filter_upwards [F.lp_ae d dir] with y hy using hy ▸ F.bound d dir y

theorem PhysicalSecondTagFields.lp_symmetric (ha : 0<a) (d : ℕ) (dir : Fin d → Phys) :
    ∀ᵐ y ∂volume, (F.lp d dir y).toLinearMap.IsSymmetric := by
  filter_upwards [F.lp_ae d dir] with y hy using hy ▸ F.symmetric ha d dir y

theorem PhysicalSecondTagFields.lp_comparison (ha : 0<a) :
    ∀ᵐ y ∂volume, ∀ v : Q.Carrier, (1/D)*‖v‖^2 ≤ inner ℝ (F.lp 0 Fin.elim0 y v) v ∧
    inner ℝ (F.lp 0 Fin.elim0 y v) v ≤ D*‖v‖^2 := by
  filter_upwards [F.lp_ae 0 Fin.elim0] with y hy using hy ▸ F.comparison ha y

theorem PhysicalSecondTagFields.lp_mask (ha : 0<a) (d : ℕ) (hd : 0<d) (dir : Fin d → Phys)
    (g : ColumnIndex' n → ℝ) (A : Q.Carrier →L[ℝ] Q.Carrier)
    (acts : ∀ v, ⇑(Q.evaluation (A v)) =ᵐ[columnMeasure' (Λ.supercell l hl) n] fun p => (g p:ℂ)*Q.evaluation v p) :
    ∀ᵐ y ∂volume, ∀ u v : Q.Carrier, inner ℝ (F.lp d dir y u) (A v)=inner ℝ (F.lp d dir y (A u)) v := by
  filter_upwards [F.lp_ae d dir] with y hy using hy ▸ F.derivative_mask ha d hd dir y g A acts

end ThermalCrystals.Ground.GroundCell
