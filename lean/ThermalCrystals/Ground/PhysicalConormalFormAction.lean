import ThermalCrystals.Ground.PhysicalConormalIntegratedForm

/-! # Bounded complex action of the physical two-hole form on transverse columns -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity ColumnEngine
open private referenceChartPair_I from ThermalCrystals.Ground.PhysicalConormalJointJets
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "P" => Phys × Phys
local notation "volY" => (volume : Measure Phys)
local notation "V" => Lp Q.Carrier 2 volY
attribute [local instance] InnerProductSpace.complexToReal

private theorem reference_pair_smul (u v : Q.Carrier) (z : P) (s t : ℂ) :
    referenceChartPair Q (s • u) (t • v) z = conj s*t*referenceChartPair Q u v z := by
  unfold referenceChartPair
  simp only [map_smul]
  exact Γ.twoHoleShiftedFormPair_smul ..

private theorem reference_pair_add (G : FullSpectatorFields Q b K) {z : P} (hz : ‖z‖≤b) :
    (∀ u w v, referenceChartPair Q (u+w) v z = referenceChartPair Q u v z+referenceChartPair Q w v z) ∧
    (∀ u v w, referenceChartPair Q u (v+w) z = referenceChartPair Q u v z+referenceChartPair Q u w z) := by
  let T := G.op 0 Fin.elim0 z
  have re (u v : Q.Carrier) : (referenceChartPair Q u v z).re = inner ℝ (T u) v :=
    (G.patch 0 Fin.elim0 z hz u v).symm
  have im (u v : Q.Carrier) : (referenceChartPair Q u v z).im = inner ℝ (T (Complex.I • u)) v := by
    rw [←re,referenceChartPair_I]
    simp [neg_mul]
  constructor
  · intro u w v
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,re,im,smul_add,map_add,inner_add_left]
  · intro u v w
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,re,im,inner_add_right]

theorem PhysicalSecondTagFields.reference_pair_integrable (F : PhysicalSecondTagFields Q a D K)
    (G : FullSpectatorFields Q b K) (ba : b≤a) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (cap : Y₀ ⊆ ball 0 b) {x : Phys} (hx : ‖x‖<b) (u v : V) :
    IntegrableOn (fun y => referenceChartPair Q (u y) (v y) (x,y)) Y₀ volY := by
  let P₀ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => P) ℂ Fin.elim0
  have m := P₀.continuous.comp_aestronglyMeasurable (F.jointJets_measurable G ba 0 hx.le mY
    (fun y hy => (mem_ball_zero_iff.mp (cap hy)).le) u v)
  have i := ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).const_mul (K 0)
  have m' : AEStronglyMeasurable (fun y => referenceChartPair Q (u y) (v y) (x,y)) ((volY).restrict Y₀) := by
    change AEStronglyMeasurable (fun y => (iteratedFDeriv ℝ 0 (referenceChartPair Q (u y) (v y)) (x,y)) Fin.elim0) _ at m
    simpa only [iteratedFDeriv_zero_apply] using m
  apply i.restrict.mono' m'
  apply ae_restrict_of_forall_mem mY
  intro y hy
  have hz : ‖(x,y)‖≤a := by
    apply le_trans _ ba
    simpa only [Prod.norm_def,max_le_iff] using And.intro hx.le (mem_ball_zero_iff.mp (cap hy)).le
  simpa only [norm_iteratedFDeriv_zero,Pi.mul_apply] using F.chart.jets 0 (u y) (v y) (x,y) hz

set_option maxHeartbeats 1000000 in
/-- A single bounded complex sesquilinear action is realized by the physical integral
for every pair of arbitrary transverse columns, with the complete native Taylor bounds. -/
theorem PhysicalSecondTagFields.exists_integrated_action (F : PhysicalSecondTagFields Q a D K)
    (G : FullSpectatorFields Q b K) (ba : b≤a) (nn : ∀ i, 0≤K i)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : Y₀ ⊆ ball 0 b) :
    ∃ A : Phys → V →L⋆[ℂ] V →L[ℂ] ℂ,
      (∀ x, ‖x‖<b → ∀ u v, A x u v=∫ y in Y₀, referenceChartPair Q (u y) (v y) (x,y)) ∧
      (∀ u v, ContDiffOn ℝ ∞ (fun x => A x u v) (ball 0 b)) ∧
      ∀ i x, ‖x‖<b → ∀ u v, ‖iteratedFDeriv ℝ i (fun y => A y u v) x‖≤K i*(‖u‖*‖v‖) := by
  classical
  let f (x : Phys) (u v : V) := ∫ y in Y₀, referenceChartPair Q (u y) (v y) (x,y)
  have chooseAt (x : Phys) (hx : ‖x‖<b) : ∃ A : V →L⋆[ℂ] V →L[ℂ] ℂ, ∀ u v, A u v=f x u v := by
    have hi := F.reference_pair_integrable G ba mY cap hx
    have hz (y : Phys) (hy : y∈Y₀) : ‖(x,y)‖≤b := by
      simpa only [Prod.norm_def,max_le_iff] using And.intro hx.le (mem_ball_zero_iff.mp (cap hy)).le
    let l : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (f x)
      (fun u w v => by
        change (∫ y in Y₀, _) = _+_
        rw [show f x u v+f x w v=∫ y in Y₀, referenceChartPair Q (u y) (v y) (x,y)+referenceChartPair Q (w y) (v y) (x,y)
          from (integral_add (hi u v) (hi w v)).symm]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem mY,ae_restrict_of_ae (Lp.coeFn_add u w)] with y hy eq
        rw [eq,Pi.add_apply,(reference_pair_add G (hz y hy)).1])
      (fun c u v => by
        change (∫ y in Y₀, _) = conj c • ∫ y in Y₀, _
        rw [←integral_smul]
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c u)] with y eq
        simpa only [eq,Pi.smul_apply,one_smul,mul_one,smul_eq_mul] using reference_pair_smul (Q:=Q) (u y) (v y) (x,y) c 1)
      (fun u v w => by
        change (∫ y in Y₀, _) = _+_
        rw [show f x u v+f x u w=∫ y in Y₀, referenceChartPair Q (u y) (v y) (x,y)+referenceChartPair Q (u y) (w y) (x,y)
          from (integral_add (hi u v) (hi u w)).symm]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem mY,ae_restrict_of_ae (Lp.coeFn_add v w)] with y hy eq
        rw [eq,Pi.add_apply,(reference_pair_add G (hz y hy)).2])
      (fun c u v => by
        change (∫ y in Y₀, _) = c • ∫ y in Y₀, _
        rw [←integral_smul]
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c v)] with y eq
        simpa only [eq,Pi.smul_apply,one_smul,map_one,one_mul,smul_eq_mul] using reference_pair_smul (Q:=Q) (u y) (v y) (x,y) 1 c)
    have hb (u v : V) : ‖l u v‖≤K 0*‖u‖*‖v‖ := by
      change ‖∫ y in Y₀, referenceChartPair Q (u y) (v y) (x,y)‖ ≤ _
      simpa only [norm_iteratedFDeriv_zero,mul_assoc] using (F.integrated_form_jets G ba nn mY cap u v).2 0 x hx
    exact ⟨l.mkContinuous₂ _ hb,fun _ _ => rfl⟩
  let A x := if hx : ‖x‖<b then (chooseAt x hx).choose else 0
  have eq (x : Phys) (hx : ‖x‖<b) (u v : V) : A x u v=f x u v := by simpa [A,hx] using (chooseAt x hx).choose_spec u v
  refine ⟨A,eq,fun u v => (F.integrated_form_jets G ba nn mY cap u v).1.congr (fun x hx => eq x (mem_ball_zero_iff.mp hx) u v),?_⟩
  intro i x hx u v
  have near : (fun t => A t u v) =ᶠ[𝓝 x] (fun t => f t u v) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact eq y (mem_ball_zero_iff.mp hy) u v
  rw [(near.iteratedFDeriv ℝ i).eq_of_nhds]
  exact (F.integrated_form_jets G ba nn mY cap u v).2 i x hx

end ThermalCrystals.Ground.GroundCell
