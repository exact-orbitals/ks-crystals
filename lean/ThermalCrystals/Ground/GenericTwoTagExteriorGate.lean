import ThermalCrystals.Ground.GenericTwoTagExteriorFormAction
import ThermalCrystals.Ground.GenericMultiplierGroundWeakAction

/-! # The joint-chart IMS balance for any symmetric physical spectator multiplier -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard ColumnEngine
open private greenProjection_sub from ThermalCrystals.GreenLocalRepresentative
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn

/-- A real spectator configuration multiplier acts self-adjointly on the actual column. -/
theorem isSelfAdjoint_twoHoleColumnMult (S : Lattice) {n : ℕ} (g : GateKinetic.Rep n) :
    IsSelfAdjoint (twoHoleColumnMult S g) :=
  isSelfAdjoint_spectatorMul' (g.continuous.measurable.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))) (fun p => g.norm_coe_le_norm p.2.2.2)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nspec" => N-2
local notation "tags" => (volume : Measure (Phys × Phys))

/-- A common full-measure set of absolute tag positions works for every choice of
real symmetric spectator multiplier and physical first derivatives. -/
theorem twoColumn_absolute_gate_ims (Γ : GroundCell M l hl) (hN : 2≤N)
    (green : GreenLocalRepresentative S Γ.cell.green) (c R : Phys) :
    let X := greenProjection S c
    let Y := greenProjection S R
    ∀ᵐ z : Phys × Phys ∂tags, (z.1-c) ∈ ball 0 (greenInjectivityRadius S) →
      (z.2-R) ∈ ball 0 (greenInjectivityRadius S) → ∀ (Z ζ : ℝ) (g : GateKinetic.Rep nspec)
      (G : GateKinetic.FirstDerivatives S g), (∀ (π : Equiv.Perm (Fin nspec)) q, g (q ∘ π) = g q) →
      let J := twoHoleColumnMult S g
      let F := Γ.twoColumn hN (greenProjection S z.1,greenProjection S z.2)
      Γ.twoHoleRegularForm (n := nspec) (by omega) green X Y Z ζ (z.1-c) (z.2-R) (J F) =
        (inner ℂ (J (J F)) (Γ.twoHoleRestGraph hN X Y Z ζ (z.1-c,z.2-R))).re +
        (1/2:ℝ)*∑ i, ∑ j, ‖twoHoleColumnMult S (G.d i j) F‖^2 := by
  intro X Y
  have loc (a b : Phys) : greenProjection S b = greenProjection S a+greenProjection S (b-a) := by
    rw [greenProjection_sub]
    abel
  have near (a : Phys) : ∀ᵐ t : Phys ∂volume, t≠a := compl_mem_ae_iff.mpr (measure_singleton _)
  have nx : ∀ᵐ z : Phys × Phys ∂tags, z.1≠c := Measure.quasiMeasurePreserving_fst.ae (near c)
  have ny : ∀ᵐ z : Phys × Phys ∂tags, z.2≠R := Measure.quasiMeasurePreserving_snd.ae (near R)
  obtain ⟨q,raw⟩ := Γ.exists_twoColumnSpectatorGraph hN X Y
  have h := ae_twoHoleChart S 0 0 (Γ.twoColumn_regularForm_graph_action hN green)
  have a := ae_twoHoleChart S 0 0 raw
  simp only [zero_add] at h a
  filter_upwards [h,a,nx,ny] with z hz hq ec eR hx hy Z ζ g G sym J F
  have dom : TwoHoleFormDomain X Y 0 F := by
    have e := twoHoleExteriorEmbed_domain (q (greenProjection S z.1,greenProjection S z.2))
    have val : twoHoleExteriorEmbed S nspec X Y 0 (q _) = F :=
      congrArg (fun v : ExteriorTagJet S nspec => v none) hq
    rwa [val] at e
  have adm := (dom.mult G sym).mult G sym
  have mixed := hz X Y Z ζ (z.1-c) (z.2-R) (Prod.ext (loc c z.1) (loc R z.2)) hx hy
    (sub_ne_zero.mpr ec) (sub_ne_zero.mpr eR) (J (J F)) adm.memH1
  have ims := Γ.twoHoleRegularForm_ims (n := nspec) (by omega) green Z ζ (z.1-c) (z.2-R) dom G sym
  dsimp only at ims
  change Γ.twoHoleRegularForm _ green X Y Z ζ (z.1-c) (z.2-R) (J F) =
    (Γ.twoHoleRegularFormPair _ green X Y Z ζ (z.1-c) (z.2-R) F (J (J F))).re + _ at ims
  rw [ims,mixed,←Complex.conj_re (inner ℂ (J (J F)) (Γ.twoHoleRestGraph hN X Y Z ζ (z.1-c,z.2-R))),
    inner_conj_symm]
/-- The exact weak energy balance of the physical ground column against its squared
cutoffs. The two cutoff supports lie in the ordinary lifted charts and in the balls
where the common frozen form equals the physical regular potential. Every resulting
scalar density is integrable. -/
theorem twoColumn_tested_gate_energy (Γ : GroundCell M l hl) (hN : 2≤N)
    (green : GreenLocalRepresentative S Γ.cell.green) (c R : Phys) (Z ζ : ℝ) (hZ : 0≤Z) (hζ : 0≤ζ)
    (g : GateKinetic.Rep nspec) (G : GateKinetic.FirstDerivatives S g)
    (sym : ∀ (π : Equiv.Perm (Fin nspec)) q, g (q ∘ π) = g q)
    (b b' : Fin 3 → ℝ) {χ η : Phys → ℝ}
    (sx : ContDiff ℝ ∞ χ) (sy : ContDiff ℝ ∞ η) (cx : HasCompactSupport χ) (cy : HasCompactSupport η)
    (ix : tsupport χ ⊆ hardyChartRegion S b) (iy : tsupport η ⊆ hardyChartRegion S b')
    (gx : ∀ x ∈ tsupport χ, x-c ∈ ball 0 (greenInjectivityRadius S))
    (gy : ∀ y ∈ tsupport η, y-R ∈ ball 0 (greenInjectivityRadius S)) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let J := twoHoleColumnMult S g
    let p := fun z : Phys × Phys => (greenProjection S z.1,greenProjection S z.2)
    let m := fun z : Phys × Phys => χ z.1*η z.2
    let F := fun z => Γ.twoColumn hN (p z)
    let test := fun z => (m z)^2 • J (J (F z))
    let Tx := fun z => (inner ℂ (test z) (Γ.twoTagKinFirst hN (p z))).re
    let Ty := fun z => (inner ℂ (test z) (Γ.twoTagKinSecond hN (p z))).re
    let frozen := fun z => (m z)^2*Γ.twoHoleRegularForm (n := nspec) (by omega) green X Y Z ζ
      (z.1-c) (z.2-R) (J (F z))
    let loss := fun z => (1/2:ℝ)*∑ i,∑ j, ‖twoHoleColumnMult S (G.d i j) (m z • F z)‖^2
    let pole := fun z => Z*(‖J (m z • F z)‖^2/‖z.1-c‖)+ζ*(‖J (m z • F z)‖^2/‖z.2-R‖)
    Integrable Tx tags ∧ Integrable Ty tags ∧ Integrable frozen tags ∧ Integrable pole tags ∧
      Integrable loss tags ∧ (∫ z, Tx z ∂tags)+(∫ z, Ty z ∂tags)+(∫ z, frozen z ∂tags) =
        (∫ z, pole z ∂tags)+(∫ z, loss z ∂tags) := by
  intro X Y J p m F test Tx Ty frozen loss pole
  let rest := fun z : Phys × Phys => (inner ℂ (test z) (Γ.twoHoleRestGraph hN X Y Z ζ (z.1-c,z.2-R))).re
  have action := Γ.twoColumn_masked_graph_action hN J c R Z ζ hZ hζ b b' sx sy cx cy ix iy
  dsimp only at action
  have adj : J.adjoint = J := (isSelfAdjoint_twoHoleColumnMult S g).adjoint_eq
  rw [adj] at action
  change Integrable Tx tags ∧ Integrable Ty tags ∧ Integrable rest tags ∧ Integrable pole tags ∧ _ at action
  obtain ⟨xt,yt,rt,pt,bal⟩ := action
  have source : MemLp (fun z => m z • F z) 2 tags :=
    twoTagChartLift_memLp S b b' sx.continuous sy.continuous cx cy ix iy (Γ.twoColumn_memLp hN)
  have lcost (i : Fin nspec) (j : Fin 3) := (twoHoleColumnMult S (G.d i j)).comp_memLp' source
  have iloss : Integrable loss tags :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (memLp_two_iff_integrable_sq_norm (lcost i j).aestronglyMeasurable).mp (lcost i j)).const_mul (1/2:ℝ)
  have localEq : frozen =ᵐ[tags] rest+loss := by
    filter_upwards [Γ.twoColumn_absolute_gate_ims hN green c R] with z hz
    have coeff (a : ℝ) (u v : ColumnSpace' S nspec) :
        (inner ℂ (a • u) v).re = a*(inner ℂ u v).re := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_left,RCLike.conj_ofReal]
      exact Complex.re_ofReal_mul ..
    have lval : loss z = (m z)^2*((1/2:ℝ)*∑ i,∑ j, ‖twoHoleColumnMult S (G.d i j) (F z)‖^2) := by
      dsimp only [loss]
      simp only [ContinuousLinearMap.map_smul_of_tower,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←Finset.mul_sum]
      ring
    change (m z)^2 * Γ.twoHoleRegularForm _ green X Y Z ζ (z.1-c) (z.2-R) (J (F z)) =
      (inner ℂ ((m z)^2 • J (J (F z))) (Γ.twoHoleRestGraph hN X Y Z ζ (z.1-c,z.2-R))).re + loss z
    rw [coeff,lval,←mul_add]
    by_cases hx : χ z.1=0
    · have e : m z=0 := mul_eq_zero_of_left hx _
      rw [e,zero_pow (by decide : 2≠0),zero_mul,zero_mul]
    by_cases hy : η z.2=0
    · have e : m z=0 := mul_eq_zero_of_right _ hy
      rw [e,zero_pow (by decide : 2≠0),zero_mul,zero_mul]
    exact congrArg ((m z)^2*·) (hz (gx _ (subset_tsupport χ hx)) (gy _ (subset_tsupport η hy)) Z ζ g G sym)
  refine ⟨xt,yt,(rt.add iloss).congr localEq.symm,pt,iloss,?_⟩
  rw [integral_congr_ae localEq,integral_add' rt iloss,←add_assoc]
  exact congrArg (· + ∫ z, loss z ∂tags) bal

end GroundCell
end ThermalCrystals.Ground
