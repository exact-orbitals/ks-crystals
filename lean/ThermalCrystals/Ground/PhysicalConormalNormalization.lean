import ThermalCrystals.Ground.PhysicalFrozenRemainder
import ThermalCrystals.Ground.GenericAngularSupportedFibre

/-! # Uniform normalization of the original two-hole chart on an interior x ball -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

/-- The full shifted physical form, including its x-dependent increment, dominates
the fixed TN carrier after a uniform restriction of the x radius. Its coercivity
is explicit and uses only the actual comparison and first derivative constant. -/
theorem PhysicalSecondTagFields.conormal_coercivity (F : PhysicalSecondTagFields Q a D K) (hD : 1≤D)
    {x y : Phys} (hx : ‖x‖≤a) (hy : ‖y‖≤a) (small : K 1*‖x‖≤1/(2*D)) (u : Q.Carrier) :
    ‖u‖^2 ≤ (2*D)*(referenceChartPair Q u u (x,y)).re := by
  have hd : 0<D := lt_of_lt_of_le zero_lt_one hD
  have zero := (F.chart.comparison y (mem_closedBall_zero_iff.mpr hy) u).1
  change 1/D*‖u‖^2≤(referenceChartPair Q u u (0,y)).re at zero
  have hz : ‖(x,y)‖≤a := by simpa only [Prod.norm_def,max_le_iff] using And.intro hx hy
  have ratio := (Complex.abs_re_le_norm (frozenXForm Q u u (x,y))).trans (F.frozenXForm_bound u u (x,y) hz)
  change |(referenceChartPair Q u u (x,y)-referenceChartPair Q u u (0,y)).re|≤K 1*(‖u‖*‖u‖)*‖x‖ at ratio
  rw [Complex.sub_re] at ratio
  have loss : K 1*(‖u‖*‖u‖)*‖x‖ ≤ (1/(2*D))*‖u‖^2 := by
    calc _ = (K 1*‖x‖)*‖u‖^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right small (sq_nonneg _)
  have half : (1/(2*D))*‖u‖^2≤(referenceChartPair Q u u (x,y)).re := by
    have eq : 1/D=1/(2*D)+1/(2*D) := by field_simp;ring
    rw [eq,add_mul] at zero
    linarith [(abs_le.mp (ratio.trans loss)).1]
  have two : 0<2*D := by positivity
  have res := mul_le_mul_of_nonneg_left half two.le
  rwa [←mul_assoc,mul_one_div_cancel two.ne',one_mul] at res

/-- A positive x radius with the required smallness depends only on the
original uniform TI constants, before a ground ensemble or a system size. -/
theorem exists_conormal_coercive_radius {a D L : ℝ} (ha : 0<a) (hD : 1≤D) (hL : 0≤L) :
    ∃ r : ℝ, 0<r ∧ r≤a ∧ ∀ x : Phys, ‖x‖≤r → L*‖x‖≤1/(2*D) := by
  let r := min a (1/(2*D*(1+L)))
  have hd : 0<D := lt_of_lt_of_le zero_lt_one hD
  refine ⟨r,lt_min ha (by positivity),min_le_left ..,fun x hx => ?_⟩
  have cap := hx.trans (min_le_right ..)
  have h := (le_div_iff₀ (by positivity : 0<2*D*(1+L))).mp cap
  apply (le_div_iff₀ (by positivity : 0<2*D)).mpr
  nlinarith only [h,mul_nonneg (norm_nonneg x) hd.le]

end ThermalCrystals.Ground.GroundCell
