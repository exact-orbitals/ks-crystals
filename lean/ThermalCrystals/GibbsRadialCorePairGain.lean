module

public import ThermalCrystals.CountBall
public import ThermalCrystals.GibbsWeightProbability
public import ThermalCrystals.GibbsExteriorSampling
public import ThermalCrystals.NewtonPoint

/-! The Coulomb interaction gained by spreading the electrons of a small ball: for each pair the
bare interaction exceeds the smeared one by a fixed positive amount. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The interaction of two unit charges at `a` and `b`, each smeared with `η`. -/
def radialBumpPair (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (a b : Cell) : ℝ :=
  let pair (u v : Cell) := ∫ θ, smearedCharge S η [(1,u)] θ * smearedPotential S G η [(1,v)] θ
    ∂cellMeasure S
  (pair a b + pair b a)/2

/-- This interaction is the pair kernel at `a - b`. -/
theorem radialBumpPair_eq (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (a b : Cell) : radialBumpPair S G η a b = symmetricSmearPair S G η (a-b) := by
  simp [radialBumpPair,smear_pairing_list S hG,symmetricSmearPair,neg_sub]

/-- The electrons in `U`. -/
def radialCoreLabels {n : ℕ} (U : Set Cell) (x : SectorConfig n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => (x i).1 ∈ U

/-- The pairs `i < j` of electrons in `U`. -/
def radialCorePairs {n : ℕ} (U : Set Cell) (x : SectorConfig n) : Finset (Fin n × Fin n) :=
  ((radialCoreLabels U x) ×ˢ (radialCoreLabels U x)).filter fun p => p.1 < p.2

/-- The periodized short-range kernel at a point is at least its value at any one lift of the
point, since the kernel is nonnegative. -/
theorem radial_defect_ge_lift (S : Lattice) (η : NeutralSmear) {r : ℝ} (hr : GreenSmear r η.profile)
    (v : Phys) (hn : toCell (toCoord S v) ≠ 0) :
    shortKernel η.profile v ≤ positiveShort S η (toCell (toCoord S v)) := by
  classical
  let θ := toCell (toCoord S v)
  let e := fun j : Fin 3 → ℤ => UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
  let y := fun j => fromCoord S ((e j) θ).val
  let f := fun j => shortKernel η.profile (y j)
  have mem (j) : y j ∈ fromCoord S '' cellCube j := ⟨_,((e j) θ).property,rfl⟩
  have red (j) : toCell (toCoord S (y j)) = θ := by
    rw [show toCoord S (y j) = ((e j) θ).val from toCoord_fromCoord S _]
    exact (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ _).symm.trans ((e j).symm_apply_apply θ)
  have nonneg j : 0 ≤ f j := (shortKernel_bounds hr (x := y j) (by
    intro hz
    apply hn
    change θ = 0
    rw [← red j,hz]
    change toCell (S.A⁻¹.mulVec 0) = 0
    rw [Matrix.mulVec_zero]
    rfl)).1
  obtain ⟨K,hK⟩ := Uniqueness.compact_subset_cells S (isCompact_closedBall (0:Phys) (2*r))
  have summ : Summable f := by
    apply summable_of_ne_finset_zero (s:=K)
    intro j hj
    apply shortKernel_zero_outside hr
    by_contra! h
    obtain ⟨k,hk,hy⟩ := mem_iUnion₂.mp (hK (mem_closedBall_zero_iff.mpr h.le))
    exact (pairwiseDisjoint_cellImage S (show j ≠ k by intro he; exact hj (he ▸ hk))).le_bot ⟨mem j,hy⟩
  let c := toCoord S v
  let j := fun i => ⌈c i⌉ - 1
  have hj : c ∈ cellCube j := by
    intro i
    constructor <;> dsimp [j] <;> push_cast <;> linarith [Int.ceil_lt_add_one (c i),Int.le_ceil (c i)]
  let c' : {z : Fin 3 → ℝ // ∀ i, z i ∈ Ioc (j i : ℝ) ((j i : ℝ) + 1)} := ⟨c,hj⟩
  have he : θ = (e j).symm c' := by
    change (fun i => (c i : UnitAddCircle)) = (UnitAddTorus.measurableEquivPiIoc (fun i => (j i:ℝ))).symm c'
    rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply]
  have hy : y j = v := by
    change fromCoord S ((e j) θ).val = _
    rw [he,(e j).apply_symm_apply]
    exact fromCoord_toCoord S _
  change shortKernel η.profile v ≤ max (∑' j, f j) 0
  rw [← hy]
  exact (summ.le_tsum j (fun k _ => nonneg k)).trans (le_max_left _ _)

/-- If the short-range kernel is at least `gain` on the ball of radius `2a`, then, for almost
every configuration and each pair of electrons in a ball of radius `a`, the bare interaction
exceeds the smeared one by at least `gain` minus the constant `shortKernelMass / vol`. -/
theorem configuration_inner_ball_gain (η : NeutralSmear) {r : ℝ}
    (hr : GreenSmear r η.profile) {gain a : ℝ}
    (core : ∀ y : Phys, 0 < ‖y‖ → ‖y‖ ≤ 2*a → gain ≤ shortKernel η.profile y)
    (B : GibbsCell M β l hl) (z : Phys) :
    let S := Λ.supercell l hl
    let U := torusBall S z a
    ∀ᵐ x ∂fermionConfigMeasure S (M.q*l^3), ∀ p ∈ radialCorePairs U x,
      gain ≤ B.green ((x p.2).1-(x p.1).1) - radialBumpPair S B.green η (x p.2).1 (x p.1).1 +
        shortKernelMass η.profile/S.vol := by
  classical
  intro S U
  have null : μcell ({0} : Set Cell) = 0 := by
    by_contra hn
    exact (measure_ne_top μcell Set.univ) (Set.infinite_univ.meas_eq_top ⟨μcell ({0} : Set Cell),hn,fun x _ =>
      le_of_eq (by simp)⟩)
  have off : (fun θ : Cell => if θ=0 then (1:ℝ) else 0) =ᵐ[μcell] (fun _ => 0) := by
    filter_upwards [compl_mem_ae_iff.mpr null] with θ hθ
    simp [show θ ≠ 0 from hθ]
  let w : Cell → ℝ := positiveShort S η
  let m := shortKernelMass η.profile / S.vol
  have eqn : B.green =ᵐ[μcell] fun θ => symmetricSmearPair S B.green η θ + w θ - m := by
    filter_upwards [green_smear_split hr B.green_eq,positiveShort_eq_ae S η hr]
      with θ h hw
    rw [symmetricSmearPair_eq_greenConvolution S B.green_eq η hr]
    simpa only [w,hw,m] using h
  filter_upwards [radial_kernel_arguments M l hl eqn,
    radial_kernel_arguments M l hl off] with x heq hoff
  intro p hp
  obtain ⟨pU,plt⟩ := Finset.mem_filter.mp hp
  obtain ⟨hb,ha⟩ := Finset.mem_product.mp pU
  have hn : (x p.2).1 ≠ (x p.1).1 := by
    intro e
    have h := hoff.1 p.2 p.1 plt
    simp [e] at h
  obtain ⟨v,ha',ea⟩ := (show (x p.2).1 ∈ torusBall S z a from (Finset.mem_filter.mp ha).2)
  obtain ⟨u,hb',eb⟩ := (show (x p.1).1 ∈ torusBall S z a from (Finset.mem_filter.mp hb).2)
  have lift : toCell (toCoord S (v-u)) = (x p.2).1-(x p.1).1 := by
    rw [← ea,← eb,show toCoord S (v-u) = toCoord S v-toCoord S u from Matrix.mulVec_sub _ _ _]
    rfl
  have hne := lift.trans_ne (sub_ne_zero.mpr hn)
  have hab : v ≠ u := by rintro rfl; exact hn (ea.symm.trans eb)
  have small : ‖v-u‖ ≤ 2*a := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right v u z,Metric.mem_closedBall.mp ha',Metric.mem_closedBall.mp hb']
  have h := (core (v-u) (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) small).trans
    (radial_defect_ge_lift S η hr (v-u) hne)
  rw [lift] at h
  rw [radialBumpPair_eq S B.green_eq,heq.1 p.2 p.1 plt]
  change gain ≤ (symmetricSmearPair S B.green η _ + w _ - m) - symmetricSmearPair S B.green η _ + m
  change gain ≤ w _ at h
  linarith

end ThermalCrystals.Interacting
