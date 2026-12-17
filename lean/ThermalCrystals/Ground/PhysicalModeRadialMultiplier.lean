import ThermalCrystals.Ground.PhysicalFrozenModeData
import ThermalCrystals.Ground.LiftPhysicalModeEnergy

/-! # The bare first-tag Coulomb pole in a physical harmonic mode -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open ColumnEngine LiftRegularity PhysicalBoundary TransverseDomain
local notation "ν" => (volume : Measure Phys)
local notation "μ" => (volume : Measure (Phys × Phys))

namespace LiftRegularity

/-- A real radial multiplier is constant on each positive-radius sphere. This
identity allows independently chosen representatives of the two physical rows. -/
theorem realModeCoefficient_radial_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : SphIdx) (b : ℝ → ℝ) (p u : Phys → E)
    (rep : p =ᵐ[ν] fun x => b ‖x‖ • u x) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), realModeCoefficient k p r=b r • realModeCoefficient k u r := by
  filter_upwards [ae_sphere_of_ae rep,ae_restrict_mem measurableSet_Ioi] with r eq (pos : 0<r)
  rw [realModeCoefficient,realModeCoefficient,←integral_smul]
  apply integral_congr_ae
  filter_upwards [eq] with ω hω
  have rad : ‖r • (ω:Phys)‖=r := by
    rw [norm_smul,norm_eq_of_mem_sphere ω,mul_one,Real.norm_eq_abs,abs_of_pos pos]
  rw [hω,rad,smul_comm]

private theorem realModeCoefficient_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : SphIdx) (u p : Column 3 E) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), realModeCoefficient k (u-p : Column 3 E) r=
      realModeCoefficient k u r-realModeCoefficient k p r := by
  have good (v : Column 3 E) := ae_memLp_sphereSlice (Lp.stronglyMeasurable v)
    ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable v)).mp (Lp.memLp v))
  obtain ⟨C,bound⟩ := exists_bound_Yk k
  have integ {f : sphere (0:Phys) 1 → E} (hf : MemLp f 2 sphMeasure) :
      Integrable (fun ω : sphere (0:Phys) 1 => Yk k ω • f ω) sphMeasure :=
    Integrable.bdd_smul (𝕜:=ℝ) (φ:=fun ω : sphere (0:Phys) 1 => Yk k ω) (integrable_of_memLp_sphere hf) C
      ((continuous_Yk k).comp continuous_subtype_val).aestronglyMeasurable
      (.of_forall fun ω => by simpa [Real.norm_eq_abs] using bound ω)
  filter_upwards [ae_sphere_of_ae (Lp.coeFn_sub u p),good u,good p] with r row hu hp
  simp only [realModeCoefficient,←integral_sub (integ hu) (integ hp)]
  apply integral_congr_ae
  filter_upwards [row] with ω h
  rw [h,Pi.sub_apply,smul_sub]

end LiftRegularity

/-- An original physical radial multiplier acts on the Bochner column in y
at almost every x, independently of the choices in both nested L² classes. -/
theorem NestedRep.radial_firstTag {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u p : Column 3 (Column 3 H)} {f : Phys × Phys → H} (b : ℝ → ℝ)
    (hu : NestedRep u f) (hp : NestedRep p (fun z => b ‖z.1‖ • f z)) :
    ⇑p =ᵐ[ν] fun x => b ‖x‖ • u x := by
  filter_upwards [hu,hp] with x vu vp
  apply Lp.ext
  filter_upwards [vu,vp,Lp.coeFn_smul (b ‖x‖) (u x)] with y ey py sm
  rw [sm,py,Pi.smul_apply,ey]

private theorem nested_sub {H : Type*} [NormedAddCommGroup H]
    {u p : Column 3 (Column 3 H)} {f g : Phys × Phys → H} (hu : NestedRep u f) (hp : NestedRep p g) :
    NestedRep (u-p) (fun z => f z-g z) := by
  filter_upwards [hu,hp,Lp.coeFn_sub u p] with x vu vp sub
  rw [sub,Pi.sub_apply]
  filter_upwards [vu,vp,Lp.coeFn_sub (u x) (p x)] with y e h sy
  rw [sy,Pi.sub_apply,e,h]

/-- Splitting the actual pole off an ambient row before harmonic projection
gives the singular multiple of the normalized lifted state in dimension 2d+3. -/
theorem NestedRep.lifted_ambient_sub_pole {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {u p : Column 3 (Column 3 H)} {f : Phys × Phys → H} (Z : ℝ)
    (hu : NestedRep u f) (hp : NestedRep p (fun z => (Z/‖z.1‖) • f z))
    (ambient : Column 3 (Column 3 H)) (d : ℕ) (Y : Fin (2*d+1)) :
    let mode := fun (v : Column 3 (Column 3 H)) (x : PartialWaveSpace d) =>
      ‖x‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ v ‖x‖
    ∀ᵐ x ∂volume, mode ambient x=mode (ambient-p) x+(Z/‖x‖) • mode u x := by
  intro mode
  have rad := realModeCoefficient_radial_mul ⟨d,Y⟩ (fun r => Z/r) p u (hu.radial_firstTag _ hp)
  filter_upwards [ae_lifted_radius d rad,ae_lifted_radius d (realModeCoefficient_sub ⟨d,Y⟩ ambient p)] with x pole sub
  dsimp only [mode]
  rw [sub,smul_sub,pole,smul_comm (‖x‖⁻¹^d) (Z/‖x‖),sub_add_cancel]

/-- The physical harmonic with the dimension-raising radial normalization. -/
def LiftRegularity.normalizedRealMode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (d : ℕ) (Y : Fin (2*d+1)) (u : Column 3 E) (z : PartialWaveSpace d) : E :=
  ‖z‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ u ‖z‖

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
local notation "L" => Column 3 (Column 3 H)

/-- The pole coefficient before and after the change of radial dimension. -/
def PhysicalModePole (Z : ℝ) (u p : L) : Prop :=
  ∀ (d : ℕ) (Y : Fin (2*d+1)),
    (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), realModeCoefficient ⟨d,Y⟩ p r = (Z/r) • realModeCoefficient ⟨d,Y⟩ u r) ∧
      normalizedRealMode d Y p =ᵐ[volume] fun x => (Z/‖x‖) • normalizedRealMode d Y u x

private theorem modePole_of_nested {u p : L} {f : Phys × Phys → H} (Z : ℝ)
    (hu : NestedRep u f) (hp : NestedRep p (fun z => (Z/‖z.1‖) • f z)) : PhysicalModePole Z u p := by
  intro d Y
  have row := hu.radial_firstTag (fun r => Z/r) hp
  have rad := realModeCoefficient_radial_mul ⟨d,Y⟩ (fun r => Z/r) p u row
  refine ⟨rad,?_⟩
  filter_upwards [ae_lifted_radius d rad] with x eq
  simp only [normalizedRealMode,eq]
  exact smul_comm _ _ _

/-- The complete projected ambient source with its bare Coulomb term separated.
Both terms have integrable pairings against every continuous compact scalar test. -/
def PhysicalModeSourceSplit (Z : ℝ) (u ambient regular : L) : Prop :=
  ∀ (d : ℕ) (Y : Fin (2*d+1)) (V : Column (2*d+3) (Column 3 H)), ⇑V =ᵐ[volume] normalizedRealMode d Y u →
    let p := fun x => (Z/‖x‖) • V x
    let g := normalizedRealMode d Y regular
    MemLp g 2 volume ∧ MemLp p 2 volume ∧ (normalizedRealMode d Y ambient =ᵐ[volume] fun x => g x+p x) ∧
    ∀ φ : PartialWaveSpace d → ℝ, Continuous φ → HasCompactSupport φ →
      Integrable (fun x => φ x • g x) ∧ Integrable (fun x => φ x • p x) ∧
        (∫ x, φ x • normalizedRealMode d Y ambient x)=(∫ x, φ x • g x)+(∫ x, φ x • p x)

private theorem modeSplit_of_nested {u p : L} {f : Phys × Phys → H} (Z : ℝ)
    (hu : NestedRep u f) (hp : NestedRep p (fun z => (Z/‖z.1‖) • f z)) (ambient : L) :
    PhysicalModeSourceSplit Z u ambient (ambient-p) := by
  intro d Y V hv pole regular
  have eq := hu.lifted_ambient_sub_pole Z hp ambient d Y
  have pv : normalizedRealMode d Y p =ᵐ[volume] pole := by
    filter_upwards [(modePole_of_nested Z hu hp d Y).2,hv] with x h v
    exact h.trans (congrArg ((Z/‖x‖) • ·) v.symm)
  have mg : MemLp regular 2 volume := (realMode_form_mass d Y (ambient-p)).1
  have mp : MemLp pole 2 volume := ((realMode_form_mass d Y p).1.ae_eq pv)
  have e : normalizedRealMode d Y ambient =ᵐ[volume] fun x => regular x+pole x := by
    filter_upwards [eq,hv] with x e v
    exact e.trans (congrArg (regular x+·) (congrArg ((Z/‖x‖) • ·) v.symm))
  refine ⟨mg,mp,e,?_⟩
  intro φ cφ kφ
  have ig := (mg.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport cφ kφ
  have ip := (mp.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport cφ kφ
  refine ⟨ig,ip,?_⟩
  rw [←integral_add ig ip]
  apply integral_congr_ae
  filter_upwards [e] with x h
  rw [h,smul_add]

end

namespace GroundCell
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
variable (hn : 2≤M.q*l^3) {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ}
variable {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "H" => ColumnSpace' S ns
variable {hN : M.q*l^3=M.q*l^3-2+2} {Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) δ C}
variable (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K) (cut : FieldTagCutoffs (Λ.supercell l hl))

/-- The original ground Hardy estimate supplies a genuine nested L² pole
column with the physical first-site charge, for all degrees and harmonics. -/
theorem physicalFrozenModeData_project_pole (U : Lp Q.Carrier 2 μ) (u : Column 3 (Column 3 H))
    (hu : NestedRep u (Γ.physicalFrozenModeData hn F G cut U).value) :
    ∃ p : Column 3 (Column 3 H), NestedRep p (Γ.physicalFrozenModeData hn F G cut U).pole ∧
      PhysicalModePole (twoHoleSiteCharge M l hl (greenProjection S c)) u p := by
  let data := Γ.physicalFrozenModeData hn F G cut U
  let Z := twoHoleSiteCharge M l hl (greenProjection S c)
  obtain ⟨p,hp⟩ := exists_curry_physical_L2 (Γ.physicalFrozenModeData_inputs hn F G cut U).2.1
  exact ⟨p,hp,modePole_of_nested Z hu (p:=p) hp⟩

/-- The regular nested row is the mass, shift, drift and cutoff commutator
from Γ. Projection gives a separate bare-pole term in every compact test. -/
theorem physicalFrozenModeData_project_source (U : Lp Q.Carrier 2 μ) (u ambient : Column 3 (Column 3 H))
    (hu : NestedRep u (Γ.physicalFrozenModeData hn F G cut U).value)
    (ha : NestedRep ambient ((Γ.physicalFrozenModeData hn F G cut U).ambient C)) :
    let data := Γ.physicalFrozenModeData hn F G cut U
    ∃ regular : Column 3 (Column 3 H),
      NestedRep regular (fun z => data.mass z+C • data.value z-data.drift z+data.commutator z) ∧
      PhysicalModeSourceSplit (twoHoleSiteCharge M l hl (greenProjection S c)) u ambient regular := by
  intro data
  let Z := twoHoleSiteCharge M l hl (greenProjection S c)
  obtain ⟨p,hp,_⟩ := Γ.physicalFrozenModeData_project_pole hn F G cut U u hu
  refine ⟨ambient-p,?_,modeSplit_of_nested Z hu (p:=p) hp ambient⟩
  have sub := nested_sub ha hp
  filter_upwards [sub] with x hx
  filter_upwards [hx] with y hy
  rw [hy]
  change data.pole (x,y)+data.mass (x,y)+C • data.value (x,y)-data.drift (x,y)+data.commutator (x,y)-data.pole (x,y)=_
  abel

end GroundCell
end ThermalCrystals.Ground
