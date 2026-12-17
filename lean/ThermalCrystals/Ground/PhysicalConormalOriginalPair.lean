import ThermalCrystals.Ground.PhysicalConormalPairing
import ThermalCrystals.Ground.GenericAngularGroundGraphTest

/-! # The original complex spectator test in the normalized conormal equation -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
open private columnFormPair columnForm_smul columnForm_conj from ThermalCrystals.Ground.TwoHoleFormPolarization
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell}
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S n
local notation "μ" => (volume : Measure Phys)

private theorem column_real_scalar (a : ℝ) (w : K) : (a:ℂ) • w = a • w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (a:ℂ) w,Lp.coeFn_smul a w] with p hw hr
  rw [hw,hr]
  exact Complex.coe_smul a (w p)

private theorem regular_pair_conj (Z ζ : ℝ) (x y : Phys) (v w : K) :
    conj (Γ.twoHoleRegularFormPair hN gr X Y Z ζ x y v w)=Γ.twoHoleRegularFormPair hN gr X Y Z ζ x y w v := by
  let V : ColumnIndex' n → ℝ := fun p => Γ.twoHoleRegularPotential hN gr X Y Z ζ x y p.2.2.2
  simpa only [columnFormPair,V,Complex.ofReal_zero,zero_mul,add_zero,twoHoleRegularFormPair] using
    columnForm_conj V 0 v w

private theorem regular_pair_mul_right (Z ζ : ℝ) (x y : Phys) (v w : K) (a : ℝ) :
    Γ.twoHoleRegularFormPair hN gr X Y Z ζ x y v (a • w)=(a:ℂ)*Γ.twoHoleRegularFormPair hN gr X Y Z ζ x y v w := by
  let V : ColumnIndex' n → ℝ := fun p => Γ.twoHoleRegularPotential hN gr X Y Z ζ x y p.2.2.2
  have h := columnForm_smul V 0 v w (a:ℂ)
  rw [column_real_scalar] at h
  simpa only [columnFormPair,V,Complex.ofReal_zero,zero_mul,add_zero,twoHoleRegularFormPair] using h

/-- The exact pointwise trace in the tested Γ equation. The test scalar multiplies
the first argument and the wide tag cutoff and cusp weight multiply the original
state in the second. The C shift is retained on the same physical mass pairing. -/
theorem conormal_original_spectator_trace (C t φ : ℝ) (x y : Phys) (v w : K) :
    φ • Γ.twoHoleShiftedFormPair hN gr X Y C x y v (t • w) =
    t • conj (Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
      x y w (φ • v)) + (C:ℂ)*inner ℂ (φ • v) (t • w) := by
  have ms : inner ℂ (φ • v) (t • w)=(φ:ℂ)*inner ℂ v (t • w) := by
    rw [←column_real_scalar φ v,inner_smul_left,Complex.conj_ofReal]
  rw [regular_pair_mul_right, map_mul,Complex.conj_ofReal,regular_pair_conj]
  unfold twoHoleShiftedFormPair
  rw [regular_pair_mul_right]
  rw [ms]
  simp only [Complex.real_smul]
  ring

/-- Fubini on the actual shifted Γ form with its original state and test sides.
Both integrals on the right are the unscaled physical Γ integrals. -/
theorem conormal_original_spectator_integral {δ C α : ℝ} {U Y₀ : Set Phys} (ha : 0≤α)
    (Q : Γ.NormingExteriorForm hN gr X Y δ C) (mY : MeasurableSet Y₀)
    (u : Phys → supported Q.Carrier mY) (v : supported Q.Carrier mY)
    {φ : Phys → ℝ} (inside : tsupport φ⊆U) {bare : Phys × Phys → K} {t : Phys × Phys → ℝ} {test : Phys → K}
    (repU : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, conormalEvaluation Q α ((u x).val y)=t (x,y) • bare (x,y))
    (repV : ∀ᵐ y ∂μ, conormalEvaluation Q α (v.val y)=test y)
    (B : Phys → ℂ) (eqB : ∀ x∈U, B x=α • ∫ y in Y₀, referenceChartPair Q (v.val y) ((u x).val y) (x,y))
    (hq : Integrable (fun z : Phys × Phys => t z • conj (Γ.twoHoleRegularFormPair hN gr X Y
      (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) z.1 z.2 (bare z) (φ z.1 • test z.2))) volume)
    (hm : Integrable (fun z : Phys × Phys => inner ℂ (φ z.1 • test z.2) (t z • bare z)) volume) :
    (∫ x : Phys, φ x • B x)=
      (∫ z : Phys × Phys, t z • conj (Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X)
        (twoHoleSiteCharge M l hl Y) z.1 z.2 (bare z) (φ z.1 • test z.2))) +
      (C:ℂ)*(∫ z : Phys × Phys, inner ℂ (φ z.1 • test z.2) (t z • bare z)) := by
  let q := fun z : Phys × Phys => t z • conj (Γ.twoHoleRegularFormPair hN gr X Y
    (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) z.1 z.2 (bare z) (φ z.1 • test z.2))
  let m := fun z : Phys × Phys => inner ℂ (φ z.1 • test z.2) (t z • bare z)
  change _=(∫ z, q z ∂(volume : Measure Phys).prod volume)+(C:ℂ)*(∫ z, m z ∂(volume : Measure Phys).prod volume)
  have ip : Integrable q ((volume : Measure Phys).prod volume) := hq
  have im : Integrable m ((volume : Measure Phys).prod volume) := hm
  have add := integral_add ip (im.const_mul (C:ℂ))
  have sc : (∫ z, (C:ℂ)*m z ∂(volume : Measure Phys).prod volume)=(C:ℂ)*∫ z, m z ∂(volume : Measure Phys).prod volume := integral_const_mul ..
  rw [←sc,←add]
  change _=∫ z, (q + (fun p => (C:ℂ)*m p)) z ∂(volume : Measure Phys).prod volume
  rw [integral_prod _ (ip.add (im.const_mul (C:ℂ)))]
  apply integral_congr_ae
  filter_upwards [repU] with x hu
  by_cases hx : x∈U
  · rw [eqB x hx,conormal_reference_integral Q ha mY v (u x) x,←integral_smul]
    apply integral_congr_ae
    filter_upwards [hu,repV] with y dut dv
    rw [dut,dv]
    exact conormal_original_spectator_trace C (t (x,y)) (φ x) x y (test y) (bare (x,y))
  · have out := image_eq_zero_of_notMem_tsupport (fun h => hx (inside h))
    rw [out,zero_smul]
    have vanish (y : Phys) : q (x,y)+(C:ℂ)*m (x,y)=0 := by
      simp only [q,m,regular_pair_mul_right,out,Complex.ofReal_zero,zero_mul,map_zero,smul_zero,zero_smul,
        inner_zero_left,mul_zero,add_zero]
    change 0=∫ y : Phys, q (x,y)+(C:ℂ)*m (x,y)
    simp only [vanish,integral_zero]

end ThermalCrystals.Ground.GroundCell
