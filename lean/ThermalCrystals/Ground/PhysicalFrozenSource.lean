import ThermalCrystals.Ground.PhysicalFrozenDerivative

/-! # The position-dependent spectator term as an actual L² form source -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)

private theorem field_mul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : P → E →L[ℝ] E}
    (c : Continuous A) (r : ℝ) (bound : ∀ p, ‖A p‖≤r) {u : P → E} (hu : MemLp u 2 μ) :
    MemLp (fun p => A p (u p)) 2 μ := by
  let L := ContinuousLinearMap.id ℝ (E →L[ℝ] E)
  exact L.memLp_of_bilin 2 (memLp_top_of_bound c.aestronglyMeasurable r (Eventually.of_forall bound)) hu

theorem FullSpectatorFields.remainder_memLp (d : ℕ) (t : Fin d → P) {u : P → Q.Carrier} (hu : MemLp u 2 μ) :
    MemLp (fun z => G.remainder d t z (u z)) 2 μ := by
  refine field_mul_mem (G.remainder_continuous d t) (K d*(∏ i,‖t i‖)+K d*(∏ i,‖((0:Phys),(t i).2)‖)) ?_ hu
  intro z
  exact (norm_sub_le _ _).trans (add_le_add (G.norm_le d t z) (G.norm_le d (fun i => (0,(t i).2)) (0,z.2)))

theorem PhysicalSecondTagFields.frozen_memLp {u : P → Q.Carrier} (hu : MemLp u 2 μ) :
    MemLp (fun z => F.op 0 Fin.elim0 z.2 (u z)) 2 μ :=
  field_mul_mem ((F.continuous 0 Fin.elim0).comp continuous_snd) _ (fun z => F.bound 0 Fin.elim0 z.2) hu

private theorem integrable_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : P → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun p => inner ℝ (f p) (g p)) μ :=
  (L2.integrable_inner (𝕜:=ℝ) (hf.toLp _) (hg.toLp _)).congr (by
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with p h k;rw [h,k])

/-- With a test supported in the physical patch, the complete regular form
splits into the frozen operator and the actual x-dependent source. All three
right-hand integrals converge absolutely in their own Hilbert norms. -/
theorem FullSpectatorFields.integral_rest_split (small : b≤a) (u v : P → Q.Carrier) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (inside : ∀ᵐ z ∂μ, b≤‖z‖ → v z=0) :
    let rest := fun z : P => (Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
      z.1 z.2 (Q.evaluation (u z)) (Q.evaluation (v z))).re
    let frozen := fun z : P => inner ℝ (F.op 0 Fin.elim0 z.2 (u z)) (v z)
    let remainder := fun z : P => inner ℝ (G.remainder 0 Fin.elim0 z (u z)) (v z)
    let mass := fun z : P => (inner ℂ (Q.evaluation (u z)) (Q.evaluation (v z))).re
    Integrable rest μ ∧ Integrable frozen μ ∧ Integrable remainder μ ∧ Integrable mass μ ∧
    (∫ z, rest z)=(∫ z, frozen z)+(∫ z, remainder z)-C*(∫ z, mass z) := by
  intro rest frozen remainder mass
  have ff : Integrable frozen μ := integrable_pair (F.frozen_memLp hu) hv
  have rr : Integrable remainder μ := integrable_pair (G.remainder_memLp 0 Fin.elim0 hu) hv
  have mm : Integrable mass μ :=
    integrable_pair (Q.evaluation.restrictScalars ℝ |>.comp_memLp' hu) (Q.evaluation.restrictScalars ℝ |>.comp_memLp' hv)
  have eqn : rest =ᵐ[μ] fun z => frozen z+remainder z-C*mass z := by
    filter_upwards [inside] with z h
    by_cases sz : ‖z‖<b
    · exact G.regular_graph_split F z sz small (u z) (v z)
    · have zero := h (le_of_not_gt sz)
      have zeroForm := Γ.twoHoleShiftedFormPair_smul hN gr X Y 0 z.1 z.2 (Q.evaluation (u z)) (Q.evaluation (v z)) 1 0
      simp only [one_smul,zero_smul,mul_zero,zero_mul,twoHoleShiftedFormPair,Complex.ofReal_zero,add_zero] at zeroForm
      simp only [rest,frozen,remainder,mass,zero,map_zero,zeroForm,Complex.zero_re,inner_zero_right,mul_zero,sub_zero,add_zero]
  refine ⟨((ff.add rr).sub (mm.const_mul C)).congr eqn.symm,ff,rr,mm,?_⟩
  have sum : Integrable (fun z => frozen z+remainder z) μ := ff.add rr
  rw [integral_congr_ae eqn,integral_sub sum (mm.const_mul C),integral_add ff rr,integral_const_mul]

end ThermalCrystals.Ground.GroundCell
