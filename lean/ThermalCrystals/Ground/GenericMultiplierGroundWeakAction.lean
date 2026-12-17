import ThermalCrystals.Ground.GenericMultiplierGroundTagPoles
import ThermalCrystals.Ground.TwoHoleProductEquation

/-! # The original ground graph on the bounded squared field test -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private greenProjection_sub from ThermalCrystals.GreenLocalRepresentative

private theorem tag_squared_pair {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : K →L[ℂ] K) (a : ℝ) (u v : K) :
    inner ℂ (a^2 • J.adjoint (J u)) v = inner ℂ (J (a • u)) (J (a • v)) := by
  simp only [ContinuousLinearMap.map_smul_of_tower,←Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,J.adjoint_inner_left,Complex.ofReal_pow,map_pow]
  ring

private theorem tag_re_inner_integrable {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {u v : X → K}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun x => (inner ℂ (u x) (v x)).re) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hv.toLp v)).re.congr
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x e₁ e₂
  change (inner ℂ (hu.toLp u x) (hv.toLp v x)).re = _
  rw [e₁,e₂]

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "tags" => (volume : Measure (Phys × Phys))

/-- Real expansion of TI's original graph on the actual squared localization of the two-column.
The two tagged kinetic operators, complete regular spectator graph, and both bare charges
appear with their native normalization. Each scalar integral is absolutely convergent.
The bare denominators use the original physical centres, without excluding either centre. -/
theorem twoColumn_masked_graph_action (Γ : GroundCell M l hl) (hN : 2 ≤ N)
    (J : K →L[ℂ] K) (c R : Phys) (Z ζ : ℝ) (hZ : 0 ≤ Z) (hζ : 0 ≤ ζ)
    (b b' : Fin 3 → ℝ) {χ η : Phys → ℝ} (sx : ContDiff ℝ ∞ χ) (sy : ContDiff ℝ ∞ η)
    (cx : HasCompactSupport χ) (cy : HasCompactSupport η)
    (ix : tsupport χ ⊆ hardyChartRegion S b) (iy : tsupport η ⊆ hardyChartRegion S b') :
    let p := fun z : Phys × Phys => (greenProjection S z.1,greenProjection S z.2)
    let m := fun z : Phys × Phys => χ z.1*η z.2
    let f := fun z => J (m z • Γ.twoColumn hN (p z))
    let test := fun z => (m z)^2 • J.adjoint (J (Γ.twoColumn hN (p z)))
    let Tx := fun z => (inner ℂ (test z) (Γ.twoTagKinFirst hN (p z))).re
    let Ty := fun z => (inner ℂ (test z) (Γ.twoTagKinSecond hN (p z))).re
    let A := fun z => (inner ℂ (test z)
      (Γ.twoHoleRestGraph hN (greenProjection S c) (greenProjection S R) Z ζ (z.1-c,z.2-R))).re
    let P := fun z => Z*(‖f z‖^2/‖z.1-c‖)+ζ*(‖f z‖^2/‖z.2-R‖)
    Integrable Tx tags ∧ Integrable Ty tags ∧ Integrable A tags ∧ Integrable P tags ∧
      (∫ z, Tx z ∂tags)+(∫ z, Ty z ∂tags)+(∫ z, A z ∂tags) = ∫ z, P z ∂tags := by
  intro p m f test Tx Ty A P
  have F := Γ.twoColumn_memLp hN
  have raw := fun {u : Cell × Cell → K} (h : MemLp u 2 ((cellMeasure S).prod (cellMeasure S))) =>
    J.comp_memLp' (twoTagChartLift_memLp S b b' sx.continuous sy.continuous cx cy ix iy h)
  have ki (T : Cell × Cell → K) (hT : MemLp T 2 ((cellMeasure S).prod (cellMeasure S))) :
      Integrable (fun z => (inner ℂ (test z) (T (p z))).re) tags := by
    refine (tag_re_inner_integrable (raw F) (raw hT)).congr (.of_forall fun z => ?_)
    exact (congrArg Complex.re (tag_squared_pair J (m z) (Γ.twoColumn hN (p z)) (T (p z)))).symm
  have i₁ : Integrable Tx tags := ki _ (Γ.twoLevelColumn_memLp hN _)
  have i₂ : Integrable Ty tags := ki _ (Γ.twoLevelColumn_memLp hN _)
  have ip : Integrable P tags := (Γ.twoColumn_masked_tag_poles hN J c R Z ζ hZ hζ b b' sx sy cx cy ix iy).1
  have eqn := ((measurePreserving_sub_right (volume : Measure Phys) c).prod
    (measurePreserving_sub_right (volume : Measure Phys) R)).quasiMeasurePreserving.ae
    (Γ.ae_twoHoleGraph hN (greenProjection S c) (greenProjection S R))
  have identity : ∀ᵐ z ∂tags, Tx z+Ty z+A z = P z := by
    filter_upwards [eqn] with z eq
    have row := congrArg (fun v : K => (inner ℂ (test z) v).re) (eq Z ζ)
    have loc (x y : Phys) : greenProjection S y+greenProjection S (x-y) = greenProjection S x := by
      rw [greenProjection_sub]
      abel
    have bare (W r : ℝ) : (inner ℂ (test z) (((W/r:ℝ):ℂ) • Γ.twoColumn hN (p z))).re = W*(‖f z‖^2/r) := by
      have same : inner ℂ (test z) (Γ.twoColumn hN (p z)) = inner ℂ (f z) (f z) :=
        tag_squared_pair J (m z) (Γ.twoColumn hN (p z)) (Γ.twoColumn hN (p z))
      rw [inner_smul_right,same,inner_self_eq_norm_sq_to_K]
      change (((W/r:ℝ):ℂ) * ((‖f z‖:ℝ):ℂ)^2).re = _
      simp only [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
      ring
    change (inner ℂ (test z) (Γ.twoHoleTagGraph hN (greenProjection S c) (greenProjection S R) Z ζ
      (z.1-c,z.2-R))).re = (inner ℂ (test z) (-Γ.twoHoleRestGraph hN (greenProjection S c)
        (greenProjection S R) Z ζ (z.1-c,z.2-R))).re at row
    simp only [twoHoleTagGraph,loc,inner_add_right,inner_sub_right,inner_neg_right,Complex.add_re,
      Complex.sub_re,Complex.neg_re] at row
    change (Tx z-(inner ℂ (test z) (((Z/‖z.1-c‖:ℝ):ℂ) • Γ.twoColumn hN (p z))).re)+
      (Ty z-(inner ℂ (test z) (((ζ/‖z.2-R‖:ℝ):ℂ) • Γ.twoColumn hN (p z))).re) = -A z at row
    rw [bare,bare] at row
    dsimp only [P]
    linarith
  have ir : Integrable A tags :=
    (ip.sub (i₁.add i₂)).congr (identity.mono fun z hz => by change P z-(Tx z+Ty z)=A z; linarith)
  exact ⟨i₁,i₂,ir,ip,by rw [←integral_add i₁ i₂,←integral_add (f := fun z => Tx z+Ty z) (i₁.add i₂) ir]; exact integral_congr_ae identity⟩

end GroundCell
end ThermalCrystals.Ground
