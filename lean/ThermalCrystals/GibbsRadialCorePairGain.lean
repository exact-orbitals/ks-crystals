import ThermalCrystals.SharedCountBall
import ThermalCrystals.GibbsRadialCountGate

/-! # Direct Hartree gain on distinct pairs of the actual crowded Gibbs core -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Actual direct interaction of two independently smeared unit electronic
charges. The symmetric pairing accommodates the chosen Green representative. -/
def radialBlobPair (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (a b : Cell) : ℝ :=
  let pair (u v : Cell) := ∫ θ, smearedCharge S η [(1,u)] θ * smearedPotential S G η [(1,v)] θ
    ∂cellMeasure S
  (pair a b + pair b a)/2

theorem radialBlobPair_eq (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (a b : Cell) : radialBlobPair S G η a b = symmetricSmearPair S G η (a-b) := by
  simp [radialBlobPair,smear_pairing_list S hG,symmetricSmearPair,neg_sub]

def radialCoreLabels {n : ℕ} (U : Set Cell) (x : SectorConfig n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => (x i).1 ∈ U

def radialCorePairs {n : ℕ} (U : Set Cell) (x : SectorConfig n) : Finset (Fin n × Fin n) :=
  ((radialCoreLabels U x) ×ˢ (radialCoreLabels U x)).filter fun p => p.1 < p.2

/-- An individual lift supplies a lower bound for the periodized short kernel.
Every other contributing image is nonnegative, including across torus seams. -/
theorem radial_defect_ge_lift (S : Lattice) (η : NeutralSmear) {r : ℝ} (hr : GreenSmear r η.profile)
    (hN : NewtonEnclosedMassLaw) (v : Phys) (hn : toCell (toCoord S v) ≠ 0) :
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
  have nonneg j : 0 ≤ f j := (shortKernel_bounds hN hr (x := y j) (by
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
    apply shortKernel_zero_outside hN hr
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

/-- The signed Green difference of each distinct core pair includes the
explicit conducting mean. The estimate holds under the original unselected
canonical measure and hence under every measurable weighted gate. -/
theorem physical_configuration_core_gain (η : NeutralSmear) {r : ℝ}
    (hr : GreenSmear r η.profile) (hN : NewtonEnclosedMassLaw) {gain a : ℝ}
    (core : ∀ y : Phys, 0 < ‖y‖ → ‖y‖ ≤ 2*a → gain ≤ shortKernel η.profile y)
    (B : GibbsCell M β l hl) (z : Phys) :
    let S := Λ.supercell l hl
    let U := radialCoreBall S z a
    ∀ᵐ x ∂B.configurationLaw, ∀ p ∈ radialCorePairs U x,
      gain ≤ B.green ((x p.2).1-(x p.1).1) - radialBlobPair S B.green η (x p.2).1 (x p.1).1 +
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
    filter_upwards [green_smear_split hN euclidean_newton_poisson hr B.green_eq,positiveShort_eq_ae S η hr hN]
      with θ h hw
    rw [symmetricSmearPair_eq_greenPhysicalConvolution S B.green_eq η hr]
    simpa only [w,hw,m] using h
  filter_upwards [B.configurationLaw_ac.ae_le (radial_kernel_arguments M l hl eqn),
    B.configurationLaw_ac.ae_le (radial_kernel_arguments M l hl off)] with x heq hoff
  intro p hp
  obtain ⟨pU,plt⟩ := Finset.mem_filter.mp hp
  obtain ⟨hb,ha⟩ := Finset.mem_product.mp pU
  have hn : (x p.2).1 ≠ (x p.1).1 := by
    intro e
    have h := hoff.1 p.2 p.1 plt
    simp [e] at h
  obtain ⟨v,ha',ea⟩ := (show (x p.2).1 ∈ radialCoreBall S z a from (Finset.mem_filter.mp ha).2)
  obtain ⟨u,hb',eb⟩ := (show (x p.1).1 ∈ radialCoreBall S z a from (Finset.mem_filter.mp hb).2)
  have lift : toCell (toCoord S (v-u)) = (x p.2).1-(x p.1).1 := by
    rw [← ea,← eb,show toCoord S (v-u) = toCoord S v-toCoord S u from Matrix.mulVec_sub _ _ _]
    rfl
  have hne := lift.trans_ne (sub_ne_zero.mpr hn)
  have hab : v ≠ u := by rintro rfl; exact hn (ea.symm.trans eb)
  have small : ‖v-u‖ ≤ 2*a := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right v u z,Metric.mem_closedBall.mp ha',Metric.mem_closedBall.mp hb']
  have h := (core (v-u) (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) small).trans
    (radial_defect_ge_lift S η hr hN (v-u) hne)
  rw [lift] at h
  rw [radialBlobPair_eq S B.green_eq,heq.1 p.2 p.1 plt]
  change gain ≤ (symmetricSmearPair S B.green η _ + w _ - m) - symmetricSmearPair S B.green η _ + m
  change gain ≤ w _ at h
  linarith

/-- Against the actual count-gated canonical ensemble, every distinct core
pair contributes once to the old-minus-trial direct interaction, after its
explicit conducting-Ewald mean correction. No pair independence is imposed
on the gated law. -/
theorem physical_radial_core_pair_gain (η : NeutralSmear) {r : ℝ}
    (hr : GreenSmear r η.profile) (hN : NewtonEnclosedMassLaw) {gain a : ℝ} (hg : 0 ≤ gain)
    (core : ∀ y : Phys, 0 < ‖y‖ → ‖y‖ ≤ 2*a → gain ≤ shortKernel η.profile y) :
    ∀ (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (l : ℕ) (hl : 1 ≤ l)
      (B : GibbsCell M β l hl) (z : Phys) (V strip : Set Cell) (K : ℕ) (cap : ℝ),
      MeasurableSet V → MeasurableSet strip →
      let S := Λ.supercell l hl
      let U := radialCoreBall S z a
      let E := radialCountEvent (n:=M.q*l^3) U V strip K cap
      let μ := (B.configurationLaw E)⁻¹ • B.configurationLaw.restrict E
      ∀ᵐ x ∂μ, (K.choose 2 : ℝ) * gain ≤ ∑ p ∈ radialCorePairs U x,
        (B.green ((x p.2).1-(x p.1).1) - radialBlobPair S B.green η (x p.2).1 (x p.1).1 +
          shortKernelMass η.profile/S.vol) := by
  classical
  intro Λ M β l hl B z V strip K cap hV hstrip S U E μ
  have hE := measurableSet_radialCountEvent (n:=M.q*l^3) (measurableSet_radialCoreBall S z a)
    hV hstrip (K:ℝ) cap
  have ac : μ ≪ B.configurationLaw :=
    Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have inside : ∀ᵐ x ∂μ, x ∈ E := Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hE)
  filter_upwards [inside,ac.ae_le (physical_configuration_core_gain η hr hN core B z)] with x hx each
  have hnum : K ≤ (radialCoreLabels U x).card := by
    have hn : (K:ℝ) ≤ ((radialCoreLabels U x).card : ℝ) := hx.1
    exact_mod_cast hn
  have hcard : (radialCorePairs U x).card = (radialCoreLabels U x).card.choose 2 :=
    Finset.card_product_filter_lt
  calc
    (K.choose 2 : ℝ) * gain ≤ ((radialCorePairs U x).card : ℝ) * gain := by
      apply mul_le_mul_of_nonneg_right _ hg
      rw [hcard]
      exact_mod_cast Nat.choose_le_choose 2 hnum
    _ = ∑ _p ∈ radialCorePairs U x, gain := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun p hp => each p hp)

end ThermalCrystals.PhysicalBoundary
