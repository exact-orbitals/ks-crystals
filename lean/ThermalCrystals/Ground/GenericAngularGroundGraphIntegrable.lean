import ThermalCrystals.Ground.GenericAngularGroundGaugeSlice
import ThermalCrystals.Ground.GenericAngularGroundGaugeGraph
import ThermalCrystals.Ground.GenericMultiplierGroundChartJet

/-! # Absolute convergence of the original physical product equation -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine
open private tagCoords_symm_preserving from ThermalCrystals.Ground.GenericAngularGroundColumn
open private greenProjection_sub from ThermalCrystals.GreenLocalRepresentative
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
local notation "volP" => (volume : Measure (Phys × Phys))

private theorem pole_mem_of_estimate {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {f : Phys × Phys → K} (mf : MemLp f 2 volP) {r : Phys × Phys → ℝ} (mr : Measurable r)
    {g : Fin 3 → Phys × Phys → K} (mg : ∀ i, MemLp (g i) 2 volP)
    (h : (∫⁻ z, ENNReal.ofReal (‖f z‖^2/r z^2)) ≤ 4*∫⁻ z, ∑ i, ‖g i z‖ₑ^2) :
    MemLp (fun z => (r z)⁻¹ • f z) 2 volP := by
  have s := mr.inv.aestronglyMeasurable.smul mf.aestronglyMeasurable
  apply (memLp_two_iff_lintegral s).mpr
  have fin : (∫⁻ z, ∑ i, ‖g i z‖ₑ^2) < (⊤:ℝ≥0∞) := by
    rw [lintegral_finsetSum' _ (fun i _ => (mg i).aestronglyMeasurable.eNorm.pow_const 2)]
    exact ENNReal.sum_lt_top.mpr fun i _ => (memLp_two_iff_lintegral (mg i).aestronglyMeasurable).mp (mg i)
  have eqn (z) : ‖(r z)⁻¹ • f z‖ₑ^2 = ENNReal.ofReal (‖f z‖^2/r z^2) := by
    rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_inv,mul_pow,inv_pow,sq_abs]
    congr 1
    ring
  change (∫⁻ z, ‖(r z)⁻¹ • f z‖ₑ^2) < ⊤
  simp_rw [eqn]
  exact h.trans_lt (ENNReal.mul_lt_top (by norm_num) fin)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)

private theorem twoColumn_original_pole_L2 (Γ : GroundCell M l hl) (hN : 2≤N)
    (cut : FieldTagCutoffs S) (c R : Phys) :
    let f := twoTagChartLift S cut.χ cut.η (Γ.twoColumn hN)
    MemLp (fun z => ‖z.1-c‖⁻¹ • f z) 2 volP ∧ MemLp (fun z => ‖z.2-R‖⁻¹ • f z) 2 volP := by
  intro f
  let dx := fun (i : Fin 3) z => twoTagChartLift S (fun x => gradient cut.χ x i) cut.η (Γ.twoColumn hN) z +
    twoTagChartLift S cut.χ cut.η (Γ.twoColumnGradFirst hN i) z
  let dy := fun (i : Fin 3) z => twoTagChartLift S cut.χ (fun y => gradient cut.η y i) (Γ.twoColumn hN) z +
    twoTagChartLift S cut.χ cut.η (Γ.twoColumnGradSecond hN i) z
  have mf := twoTagChartLift_memLp S cut.b cut.d cut.sx.continuous cut.sy.continuous cut.cx cut.cy cut.ix cut.iy
    (Γ.twoColumn_memLp hN)
  have m := (Γ.twoColumn_jointChart_H1 hN cut.b cut.d cut.sx cut.sy cut.cx cut.cy cut.ix cut.iy).2.1
  have mx (i : Fin 3) : MemLp (dx i) 2 volP := by
    simpa only [dx,Function.comp_def,jointTagCoords.apply_symm_apply,Fin.addCases_left] using
      (m (Fin.castAdd 3 i)).comp_measurePreserving tagCoords_symm_preserving
  have my (i : Fin 3) : MemLp (dy i) 2 volP := by
    simpa only [dy,Function.comp_def,jointTagCoords.apply_symm_apply,Fin.addCases_right] using
      (m (Fin.natAdd 3 i)).comp_measurePreserving tagCoords_symm_preserving
  have hardy := joint_tag_hardyAt c R mf mx my
    (Γ.twoColumn_productChart_weakGradient_first hN cut.b cut.d cut.χ cut.η cut.sx cut.cx cut.ix cut.iy)
    (Γ.twoColumn_productChart_weakGradient_second hN cut.b cut.d cut.χ cut.η cut.sy cut.cy cut.ix cut.iy)
  exact ⟨pole_mem_of_estimate mf (measurable_fst.sub measurable_const).norm mx hardy.1,
    pole_mem_of_estimate mf (measurable_snd.sub measurable_const).norm my hardy.2⟩

/-- After either chart cutoff both bare Coulomb terms, both tagged kinetic
operators and the full regular spectator graph are separately L². Consequently
the original weak product identity can be tested by any joint L² vector. -/
theorem twoColumn_original_product_integrable (Γ : GroundCell M l hl) (hN : 2≤N)
    (cut : FieldTagCutoffs S) (c R : Phys) (Z ζ : ℝ) (w : Phys × Phys → K) (mw : MemLp w 2 volP) :
    let xy := fun z : Phys × Phys => (greenProjection S z.1,greenProjection S z.2)
    let m := fun z : Phys × Phys => cut.χ z.1*cut.η z.2
    let F := fun z => m z • Γ.twoColumn hN (xy z)
    let kx := fun z => m z • Γ.twoTagKinFirst hN (xy z)
    let ky := fun z => m z • Γ.twoTagKinSecond hN (xy z)
    let vx := fun z : Phys × Phys => (Z/‖z.1-c‖) • F z
    let vy := fun z : Phys × Phys => (ζ/‖z.2-R‖) • F z
    let rest := fun z : Phys × Phys => m z • Γ.twoHoleRestGraph hN (greenProjection S c) (greenProjection S R)
      Z ζ (z.1-c,z.2-R)
    (∀ a ∈ ({kx,ky,vx,vy,rest} : Set (Phys × Phys → K)), MemLp a 2 volP ∧
      Integrable (fun z => inner ℂ (w z) (a z)) volP) ∧
    (∫ z, inner ℂ (w z) (kx z)) + (∫ z, inner ℂ (w z) (ky z)) -
      (∫ z, inner ℂ (w z) (vx z)) - (∫ z, inner ℂ (w z) (vy z)) +
      (∫ z, inner ℂ (w z) (rest z)) = 0 := by
  classical
  intro xy m F kx ky vx vy rest
  have lift (u : ℕ → SpaceSpinL2 S N) :
      MemLp (fun z => m z • Γ.twoLevelColumn hN u (xy z)) 2 volP :=
    twoTagChartLift_memLp S cut.b cut.d cut.sx.continuous cut.sy.continuous cut.cx cut.cy cut.ix cut.iy
      (Γ.twoLevelColumn_memLp hN u)
  have mx : MemLp kx 2 volP := lift _
  have my : MemLp ky 2 volP := lift _
  obtain ⟨hx,hy⟩ := Γ.twoColumn_original_pole_L2 hN cut c R
  have px : MemLp vx 2 volP := by
    have h := hx.const_smul Z
    change MemLp (fun z => Z • (‖z.1-c‖⁻¹ • F z)) 2 volP at h
    simpa only [vx,div_eq_mul_inv,smul_smul] using h
  have py : MemLp vy 2 volP := by
    have h := hy.const_smul ζ
    change MemLp (fun z => ζ • (‖z.2-R‖⁻¹ • F z)) 2 volP at h
    simpa only [vy,div_eq_mul_inv,smul_smul] using h
  have shift := (measurePreserving_add_right (volume : Measure Phys) (-c)).prod (measurePreserving_add_right (volume : Measure Phys) (-R))
  have ae := shift.quasiMeasurePreserving.ae
    (Γ.ae_twoHoleGraph hN (greenProjection S c) (greenProjection S R))
  have eqn : ∀ᵐ z ∂volP, rest z = -((kx z+ky z-vx z)-vy z) := by
    filter_upwards [ae] with z hz
    have r := hz Z ζ
    have loc (a t : Phys) : greenProjection S a+greenProjection S (t-a)=greenProjection S t := by
      rw [greenProjection_sub]; abel
    change (Γ.twoTagKinFirst hN _ - _ • Γ.twoColumn hN _) + (Γ.twoTagKinSecond hN _ - _ • Γ.twoColumn hN _) =
      -Γ.twoHoleRestGraph hN _ _ Z ζ (z.1-c,z.2-R) at r
    simp only [Prod.map_fst,Prod.map_snd,←sub_eq_add_neg,loc,Complex.coe_smul] at r
    change m z • Γ.twoHoleRestGraph hN _ _ Z ζ _ = _
    have rr := congrArg Neg.neg r
    rw [neg_neg] at rr
    rw [←rr]
    dsimp only [kx,ky,vx,vy,F,xy]
    module
  have mr : MemLp rest 2 volP := (((mx.add my).sub px).sub py).neg.ae_eq (eqn.mono fun z e => e.symm)
  have I (a : Phys × Phys → K) (ha : MemLp a 2 volP) : Integrable (fun z => inner ℂ (w z) (a z)) volP := by
    apply (L2.integrable_inner (𝕜:=ℂ) (mw.toLp w) (ha.toLp a)).congr
    filter_upwards [mw.coeFn_toLp,ha.coeFn_toLp] with z e f
    rw [e,f]
  refine ⟨fun a h => ?_,?_⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with h|h|h|h|h
    · exact h ▸ ⟨mx,I kx mx⟩
    · exact h ▸ ⟨my,I ky my⟩
    · exact h ▸ ⟨px,I vx px⟩
    · exact h ▸ ⟨py,I vy py⟩
    · exact h ▸ ⟨mr,I rest mr⟩
  · let p (f : Phys × Phys → K) (z : Phys × Phys) := inner ℂ (w z) (f z)
    have a : Integrable (fun z => p kx z+p ky z) volP := (I _ mx).add (I _ my)
    have b : Integrable (fun z => p kx z+p ky z-p vx z) volP := a.sub (I _ px)
    have t : Integrable (fun z => p kx z+p ky z-p vx z-p vy z) volP := b.sub (I _ py)
    have h0 : (∫ z, (p kx z+p ky z-p vx z-p vy z)+p rest z)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [eqn] with z h
      dsimp only [p]
      rw [h,inner_neg_right,inner_sub_right,inner_sub_right,inner_add_right,add_neg_cancel]
      rfl
    rw [integral_add t (I _ mr),integral_sub b (I _ py),integral_sub a (I _ px),
      integral_add (I _ mx) (I _ my)] at h0
    exact h0

end GroundCell
end ThermalCrystals.Ground
