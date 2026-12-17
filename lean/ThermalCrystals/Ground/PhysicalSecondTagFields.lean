import ThermalCrystals.Ground.PhysicalSecondTagOperator

/-! # Physical field package for all second-tag derivatives -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

/-- All degrees use the same physical reference shift and carrier. The clip
only affects the extension beyond the closed ball. -/
structure PhysicalSecondTagFields (Q : Γ.NormingExteriorForm hN gr X Y δ C) (a D : ℝ) (K : ℕ → ℝ) where
  chart : PhysicalSecondTagChart Q a D K
  matrix : PhysicalSecondTagMatrix Q a
  op : (d : ℕ) → (Fin d → Phys) → Phys → Q.Carrier →L[ℝ] Q.Carrier
  continuous : ∀ d dir, Continuous (op d dir)
  bound : ∀ d dir y, ‖op d dir y‖ ≤ K d*(∏ i, ‖dir i‖)
  clip_pair : ∀ d dir y u v, inner ℝ (op d dir y u) v=secondTagMatrixJet Q d dir (chartClip a y) u v
  patch_pair : ∀ d dir y, y∈closedBall (0:Phys) a → ∀ u v,
    inner ℝ (op d dir y u) v=secondTagMatrixJet Q d dir y u v

variable (F : PhysicalSecondTagFields Q a D K)

theorem PhysicalSecondTagFields.comparison (ha : 0<a) (y : Phys) (v : Q.Carrier) :
    (1/D)*‖v‖^2 ≤ inner ℝ (F.op 0 Fin.elim0 y v) v ∧
    inner ℝ (F.op 0 Fin.elim0 y v) v ≤ D*‖v‖^2 := by
  rw [F.clip_pair]
  exact F.chart.comparison _ (chartClip_mem ha y) v

/-- A positive-order field is the genuine physical potential multiplier,
so a real spectator mask may be moved between its two arguments. -/
theorem PhysicalSecondTagFields.derivative_mask (ha : 0<a) (d : ℕ) (hd : 0<d)
    (dir : Fin d → Phys) (y : Phys) (g : ColumnIndex' n → ℝ) (A : Q.Carrier →L[ℝ] Q.Carrier)
    (acts : ∀ v, ⇑(Q.evaluation (A v)) =ᵐ[columnMeasure' (Λ.supercell l hl) n] fun p => (g p:ℂ)*Q.evaluation v p)
    (u v : Q.Carrier) : inner ℝ (F.op d dir y u) (A v)=inner ℝ (F.op d dir y (A u)) v := by
  simp only [F.clip_pair,F.matrix.derivative d hd dir _ (mem_closedBall_zero_iff.mp (chartClip_mem ha y))]
  exact realMultiplierPair_mask _ _ g A acts u v

/-- The scalar matrix derivative on the open chart prepends its direction to
the physical derivative tensor. -/
theorem PhysicalSecondTagFields.matrix_line (d : ℕ) (dir : Fin d → Phys) (e : Phys)
    {y : Phys} (hy : y∈ball (0:Phys) a) (u v : Q.Carrier) :
    HasLineDerivAt ℝ (fun z => inner ℝ (F.op d dir z u) v)
      (inner ℝ (F.op (d+1) (Fin.cons e dir) y u) v) y e := by
  let P := ContinuousLinearMap.inr ℝ Phys Phys
  let T := iteratedFDeriv ℝ d (referenceChartPair Q u v)
  let L := Complex.reCLM.comp (ContinuousMultilinearMap.apply ℝ _ ℂ (fun i => P (dir i)))
  have gy : ‖P y‖≤a := by
    simpa [P,Prod.norm_def] using (mem_closedBall_zero_iff.mp (ball_subset_closedBall hy))
  have ht : DifferentiableAt ℝ T (P y) :=
    ((F.chart.regular u v _ gy).iteratedFDeriv_right (m:=1) (by simp)).differentiableAt (by simp)
  have hd : HasFDerivAt (fun z => secondTagMatrixJet Q d dir z u v)
      ((L.comp (fderiv ℝ T (P y))).comp P) y :=
    (L.hasFDerivAt.comp (P y) ht.hasFDerivAt).comp y P.hasFDerivAt
  rw [F.patch_pair _ _ _ (ball_subset_closedBall hy)]
  have eq : ((L.comp (fderiv ℝ T (P y))).comp P) e=secondTagMatrixJet Q (d+1) (Fin.cons e dir) y u v := by
    simp only [secondTagMatrixJet,iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_def,Fin.cons_succ]
    rfl
  rw [←eq]
  apply (hd.hasLineDerivAt e).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz using F.patch_pair d dir z (ball_subset_closedBall hz) u v

end GroundCell

/-- Uniform closed-chart realization of the physical operator field and all
its second-tag derivatives. The comparison and operator bounds are chosen
before the volume and ensemble. -/
theorem exists_physical_secondTagFields {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (ne : c≠R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ D ≥ (1:ℝ),
    ∃ K : ℕ → ℝ, (∀ d, 0≤K d) ∧ ∃ l₀ : ℕ,
    ∀ l (hl : 1≤l), l₀≤l → ∀ (Γ : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
      (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    ∃ Q : Γ.NormingExteriorForm hN gr X Y (δ/(l:ℝ)) C, Nonempty (GroundCell.PhysicalSecondTagFields Q a D K) := by
  obtain ⟨δ₀,h₀,pick⟩ := exists_physical_secondTagMatrix M ne
  refine ⟨δ₀,h₀,?_⟩
  intro δ hδ small
  obtain ⟨a,ha,C,hC,D,hD,K,hK,L,base⟩ := pick δ hδ small
  refine ⟨a,ha,C,hC,D,hD,K,hK,L,?_⟩
  intro l hl large Γ n hN gr S X Y
  obtain ⟨Q,cert,mat⟩ := base l hl large Γ hN gr
  choose B cont bound clip patch using cert.exists_jet_operator mat ha hK
  exact ⟨Q,⟨⟨cert,mat,B,cont,bound,clip,patch⟩⟩⟩
end ThermalCrystals.Ground
