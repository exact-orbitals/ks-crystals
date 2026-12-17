import ThermalCrystals.Ground.G1PhysicalCollar
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ThermalCrystals.Ground.NormingTaylorField
import ThermalCrystals.Ground.NormingPatchAmplitude

noncomputable section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace ThermalCrystals.Ground


/-- Directional field energy in translated coordinates is bounded by the
physical observation-field energy on the original fixed ball. -/
private theorem g1_directional_energy_le {P : Phys → ℝ} {F : Phys → Phys}
    (hF : Continuous F) (c v : Phys) (R : ℝ)
    (hgrad : ∀ t, gradient P t = F (c + t)) :
    (∫ t in closedBall (0 : Phys) R, |fderiv ℝ P t v| ^ 2) ≤
      (∫ t in closedBall c R, ‖F t‖ ^ 2) * ‖v‖ ^ 2 := by
  let e := MeasurableEquiv.addLeft c
  let S := closedBall (0 : Phys) R
  have hS : e '' S = closedBall c R := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (mem_closedBall.mpr (by
        change dist (c + t) c ≤ R
        calc
          dist (c + t) c = dist (c + t) (c + 0) := by simp
          _ = dist t 0 := dist_add_left _ _ _
          _ ≤ R := mem_closedBall.mp ht))
    · intro hz
      refine ⟨-c + z, ?_, ?_⟩
      · apply mem_closedBall.mpr
        have h := mem_closedBall.mp hz
        rw [← dist_add_left (-c) z c, neg_add_cancel] at h
        exact h
      · change c + (-c + z) = z
        simp [← add_assoc]
  have he : MeasurePreserving e volume volume := measurePreserving_add_left volume c
  have heS : MeasurePreserving e ((volume : Measure Phys).restrict S)
      ((volume : Measure Phys).restrict (closedBall c R)) := by
    refine ⟨e.measurable, ?_⟩
    have h := e.restrict_map (volume : Measure Phys) (e '' S)
    rw [he.map_eq, preimage_image_eq _ e.injective, hS] at h
    exact h.symm
  have hbound (t : Phys) : |fderiv ℝ P t v| ^ 2 ≤ ‖F (e t)‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← inner_gradient_left, hgrad]
    change |inner ℝ (F (c+t)) v| ^ 2 ≤ ‖F (c+t)‖ ^ 2 * ‖v‖ ^ 2
    simpa only [mul_pow] using
      (pow_le_pow_left₀ (abs_nonneg (inner ℝ (F (c+t)) v)) (abs_real_inner_le_norm _ _) 2)
  have hI' : IntegrableOn (fun t => ‖F (e t)‖ ^ 2 * ‖v‖ ^ 2) S := by
    have hc : Continuous (fun t : Phys => F (e t)) := hF.comp (continuous_const.add continuous_id)
    exact ((hc.norm.pow 2).mul continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hFd : Continuous (fun t => fderiv ℝ P t v) := by
    simp_rw [← inner_gradient_left, hgrad]
    exact (hF.comp (continuous_const.add continuous_id)).inner continuous_const
  have hId : IntegrableOn (fun t => |fderiv ℝ P t v| ^ 2) S :=
    (hFd.abs.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  calc
    _ ≤ ∫ t in S, ‖F (e t)‖ ^ 2 * ‖v‖ ^ 2 :=
      integral_mono_ae hId hI' (.of_forall hbound)
    _ = ∫ t in closedBall c R, ‖F t‖ ^ 2 * ‖v‖ ^ 2 :=
      heS.integral_comp e.measurableEmbedding (fun t => ‖F t‖ ^ 2 * ‖v‖ ^ 2)
    _ = _ := integral_mul_const _ _

end ThermalCrystals.Ground

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- A uniform pointwise bound on the signed kernel tensor gives a single
integral budget, independent of the unit directions and of the supercell. -/
private theorem g1_signed_kernel_integral_le {κ : Phys → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (d : ℕ) (v : Fin d → Phys) (hv : ∀ i, ‖v i‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hDeriv : ∀ t, ‖iteratedFDeriv ℝ d κ t‖ ≤ B) (r : ℝ) :
    Real.sqrt (∫ t in closedBall (0 : Phys) r, |iteratedFDeriv ℝ d κ (-t) v| ^ 2) ≤
      B * Real.sqrt ((volume (closedBall (0 : Phys) r)).toReal) := by
  let S := closedBall (0 : Phys) r
  let f : Phys → ℝ := fun t => iteratedFDeriv ℝ d κ (-t) v
  have hf : Continuous f :=
    ((ContinuousMultilinearMap.apply ℝ _ ℝ v).continuous.comp
      (hκ.continuous_iteratedFDeriv (m := d) (by simp))).comp continuous_neg
  have hi : IntegrableOn (fun t => |f t| ^ 2) S :=
    (hf.abs.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hconst : IntegrableOn (fun _ : Phys => B ^ 2) S :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hpoint (t : Phys) : |f t| ^ 2 ≤ B ^ 2 := by
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact (((iteratedFDeriv ℝ d κ (-t)).le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => hv i)))).trans (hDeriv (-t))
  have hb := Real.sqrt_le_sqrt (integral_mono_ae hi hconst (.of_forall hpoint))
  simpa [S, f, measureReal_def, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB, mul_comm] using hb


end ThermalCrystals.Ground

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground
open PhysicalBoundary SpectatorSymbol
open private observationField from ThermalCrystals.Ground.NormingPatchAmplitude

/-- Off-axis regular tag tensors with the actual G1 field weight. `a` is a
clear collar derived from exterior mask support, and `o` is the absolute
observation-ball radius. The restoration centre remains the original `c`. -/
private theorem g1_regularTag_collar_budget {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ)
    (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G) (η : NeutralSmear)
    {ρ r a : ℝ} (hη : GreenSmear ρ η.profile)
    (hρ : ρ < greenInjectivityRadius (Λ.supercell l hl))
    {κ : Phys → ℝ} (hκ : GreenSmear r κ) (hs : r ≤ ρ)
    (ha : a ≤ greenInjectivityRadius (Λ.supercell l hl))
    (c R : Phys) (ζ o : ℝ) {n : ℕ} (hN : M.q * l ^ 3 = n + 2) (q : SectorConfig n)
    (clearE : ∀ x : Phys, ‖x‖ < a → ∀ i, TorusDistGe (Λ.supercell l hl) ρ
      ((q i).1 - (greenProjection (Λ.supercell l hl) c + greenProjection (Λ.supercell l hl) x)))
    (clearN : ∀ x : Phys, ‖x‖ < a → ∀ j t,
      nucleusCell M l hl j t ≠ greenProjection (Λ.supercell l hl) c →
      TorusDistGe (Λ.supercell l hl) ρ ((greenProjection (Λ.supercell l hl) c +
        greenProjection (Λ.supercell l hl) x) - nucleusCell M l hl j t))
    (x : Phys) (hx : ‖x‖ + r < a) (hfit : ‖x‖ + r ≤ o) (d : ℕ) (v : Fin (d+1) → Phys) :
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Z := twoHoleSiteCharge M l hl X
    let p := fun i => (q i).1
    let P := normingRegularTag M l hl G η X p
    let I := twoHoleRestoredIonic M l hl G η c Z
    let J := twoHoleRestoredIonic M l hl G η R ζ
    |iteratedFDeriv ℝ (d+1) P x v| ≤
      (‖v (Fin.last d)‖ * Real.sqrt (∫ t in closedBall (0 : Phys) r,
        |iteratedFDeriv ℝ d κ (-t) (Fin.init v)| ^ 2)) *
        patchAmplitude S G η I J (closedBall c o) (closedBall R o) p := by
  intro S X Z p P I J
  have sm : ContDiff ℝ ∞ P := normingRegularTag_smooth M l hl hG η hη X q
  let C := 2 * (pointShortMass κ / S.vol)
  have hnear : ∀ᶠ t : Phys in 𝓝 x, ‖t‖ + r < a :=
    (isOpen_lt (continuous_norm.add continuous_const) continuous_const).mem_nhds hx
  have mean : ∀ᶠ t in 𝓝 x, (∫ s, P (t+s) ∂twoHoleRadialLaw κ) = P t - C :=
    hnear.mono fun t ht => by
      have e := normingRegularTag_radial M l hl hG g η hη hρ X q hκ hs ha clearE clearN t ht
      have two : ((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ)) = -2 := by rw [hN]; push_cast; ring
      dsimp only at e
      rwa [two, neg_mul, ← sub_eq_add_neg] at e
  let F := observationField S G η I p
  have hgrad (t : Phys) : gradient P t = F (c+t) :=
    normingRegularTag_gradient M l hl hG η hη c p t
  have hF : Continuous F := by
    change Continuous (fun t => I t + neutralField S G η
      (List.ofFn fun i => (-1, p i)) (greenProjection S t))
    exact (twoHoleRestoredIonic_smooth M hl hG η hη c _).continuous.add
      (twoHole_smearField_smooth S hG η _).continuous
  let f := v (Fin.last d)
  let A := ∫ t in closedBall c o, ‖F t‖ ^ 2
  let B := ∫ t in closedBall R o, ‖observationField S G η J p t‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hdir := Real.sqrt_le_sqrt (g1_directional_energy_le hF c f o hgrad)
  rw [Real.sqrt_mul hA, Real.sqrt_sq (norm_nonneg _)] at hdir
  have hamp : Real.sqrt A ≤ patchAmplitude S G η I J (closedBall c o) (closedBall R o) p := by
    apply Real.sqrt_le_sqrt
    change A ≤ 1 + (A+B)
    linarith
  have hlen := mul_le_mul_of_nonneg_right hamp (norm_nonneg f)
  exact (g1_norming_radial_tensor_budget_holds sm hκ C d v x mean o hfit).trans
    ((mul_le_mul_of_nonneg_right (hdir.trans hlen) (Real.sqrt_nonneg _)).trans_eq (by ring))

end ThermalCrystals.Ground
namespace ThermalCrystals.Ground
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
open PhysicalBoundary GateKinetic SpectatorSymbol
open private torusDist_of_notMem_packet from ThermalCrystals.Ground.TwoHoleExteriorEnergy
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

private theorem g1_positive_tensor_of_local_difference {F P : Phys → ℝ}
    {T : Set Phys} (hT : IsOpen T) {x : Phys} (hx : x ∈ T) (hP : ContDiff ℝ ∞ P)
    (hEq : EqOn F (fun z => P z - P 0) T) (d : ℕ) :
    iteratedFDeriv ℝ (d+1) F x = iteratedFDeriv ℝ (d+1) P x := by
  have eq : F =ᶠ[𝓝 x] (fun z => P z - P 0) := by
    filter_upwards [hT.mem_nhds hx] with z hz
    exact hEq hz
  have he : iteratedFDeriv ℝ (d+1) F x = iteratedFDeriv ℝ (d+1) (P - fun _ => P 0) x :=
    (eq.iteratedFDeriv ℝ (d+1)).eq_of_nhds
  have hP' : ContDiffAt ℝ ((d+1) : ℕ) P x := hP.contDiffAt.of_le (by simp)
  rw [he, iteratedFDeriv_sub_apply hP' contDiffAt_const]
  simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d), Pi.zero_apply, sub_zero]

/-- The one-tag tensor budget for the actual point-Coulomb increment on the
sharp cutoff exterior. Kernel order and support are fixed for the whole
cluster, and the observation field weight is the actual `patchAmplitude`. -/
theorem g1_oneTag_tensor_budget_on_support {Λ : Lattice} (M : NeutralMotif Λ)
    (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G) (η : NeutralSmear)
    {ρ r : ℝ} (hη : GreenSmear ρ η.profile) {κ : Phys → ℝ}
    (hκ : GreenSmear r κ) (hrρ : r ≤ ρ) {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (c R : Phys) (ζ o : ℝ) {a t D : ℝ} (ht : 0 < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * a)
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) (clear : t + ρ ≤ D)
    (inj : max t ρ < greenInjectivityRadius (Λ.supercell l hl)) (p : ColumnIndex' n)
    (hp : p ∈ twoHoleSupport (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n)
    (x : Phys) (hx : ‖x‖ + r < t) (ho : ‖x‖ + r ≤ o)
    (d : ℕ) (v : Fin (d+1) → Phys) (hv : ∀ i, ‖v i‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hDeriv : ∀ t, ‖iteratedFDeriv ℝ d κ t‖ ≤ B) :
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let q := p.2.2.2
    let I := twoHoleRestoredIonic M l hl G η c (twoHoleSiteCharge M l hl X)
    let J := twoHoleRestoredIonic M l hl G η R ζ
    |iteratedFDeriv ℝ (d+1) (fun z => twoHoleOneTagIncrement M l hl g X z q) x v| ≤
      (B * Real.sqrt ((volume (closedBall (0 : Phys) r)).toReal)) *
        patchAmplitude S G η I J (closedBall c o) (closedBall R o) (fun i => (q i).1) := by
  intro S X q I J
  let P := normingRegularTag M l hl G η X (fun i => (q i).1)
  have hi := (le_max_right t ρ).trans_lt inj
  have hinj := (le_max_left t ρ).trans_lt inj
  have ei (z : Phys) (hz : ‖z‖ < t) (i : Fin n) :
      TorusDistGe S ρ ((q i).1 - (X + greenProjection S z)) := by
    have ex : dist (c + z) c ≤ t := by simpa [dist_eq_norm] using hz.le
    have exc := (twoHoleSupport_excludes_packets hl ex ((le_of_eq (dist_self R)).trans ht.le)
      fit fit hp i).1
    simpa only [greenProjection_add] using torusDist_of_notMem_packet (p := q i) exc
  have nu (z : Phys) (hz : ‖z‖ < t) (j) (s) (h : nucleusCell M l hl j s ≠ X) :
      TorusDistGe S ρ ((X + greenProjection S z) - nucleusCell M l hl j s) := by
    simpa only [greenProjection_add] using twoHole_nuclear_clearance M l hl sep
      (by linarith only [hz, clear] : ‖z‖ + ρ ≤ D) j s h
  have matchP : EqOn (fun z => twoHoleOneTagIncrement M l hl g X z q)
      (fun z => P z - P 0) (ball 0 t) :=
    g1_oneTag_eq_regular_on_support_holds M l hl hG g η hη hN c R ht fit sep clear inj p hp
  have hx' : x ∈ ball (0 : Phys) t := mem_ball_zero_iff.mpr (by linarith [hκ.radius_pos])
  have hP : ContDiff ℝ ∞ P := normingRegularTag_smooth M l hl hG η hη X q
  have hmatch := g1_positive_tensor_of_local_difference isOpen_ball hx' hP matchP d
  rw [hmatch]
  have hTensor := g1_regularTag_collar_budget M l hl hG g η hη hi hκ hrρ hinj.le
    c R ζ o hN q ei nu x hx ho d v
  have hKernel := g1_signed_kernel_integral_le hκ.smooth d (Fin.init v)
    (fun i => hv i.castSucc) hB hDeriv r
  refine hTensor.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hv (Fin.last d))).trans hKernel

end ThermalCrystals.Ground
