import ThermalCrystals.Ground.PhysicalConormalSpectatorMask
import ThermalCrystals.Ground.PhysicalConormalFormAction
import ThermalCrystals.Ground.GenericAngularTransverseMask
/-! # The exact integrated spectator loss on physical transverse columns -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic LiftRegularity ColumnEngine TransverseDomain
open private sqrt_integral_sq_lp from ThermalCrystals.Ground.GenericConormalFormTransport
open private reference_pair_smul from ThermalCrystals.Ground.PhysicalConormalFormAction
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "volY" => (volume : Measure Phys)
local notation "L" => Λ.supercell l hl
variable {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
local notation "S" => supported Q.Carrier mY
local notation "H" => Lp (ColumnSpace' L n) 2 volY

/-- The physical spectator derivative acts at every transverse point on the evaluated
column, multiplied by the same transverse cutoff as the original mask. -/
def conormalSpectatorDerivative (g : Rep n) (η : Phys → ℝ) (hη : MemLp η ⊤ volY) :
    S →L[ℂ] H := (observe (twoHoleColumnMult L g) η hη).comp (embed Q.evaluation mY)

theorem conormalSpectatorDerivative_ae (g : Rep n) (η : Phys → ℝ) (hη : MemLp η ⊤ volY) (u : S) :
    ⇑(conormalSpectatorDerivative (Q:=Q) mY g η hη u) =ᵐ[volY] fun y => η y • twoHoleColumnMult L g (Q.evaluation (u.val y)) := by
  filter_upwards [observe_ae (twoHoleColumnMult L g) η hη (embed Q.evaluation mY u),embed_ae Q.evaluation mY u] with y hy e
  exact hy.trans (congrArg (fun v => η y • twoHoleColumnMult L g v) e)

private theorem sqNorm_eq {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (v : Lp B 2 volY) (off : ∀ᵐ y ∂volY, y∉Y₀ → v y=0) :
    ∫ y in Y₀, ‖v y‖^2 = ‖v‖^2 := by
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · rw [←Real.sq_sqrt (integral_nonneg fun y => sq_nonneg ‖v y‖),sqrt_integral_sq_lp]
  · filter_upwards [off] with y e h
    simp [e h]

private theorem real_smul_norm_sq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (r : ℝ) (w : B) :
    ‖r • w‖^2=(r*r)*‖w‖^2 := by rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,pow_two]

private theorem scalar_ims_sum (r m : ℝ) (f g : Fin n → Fin 3 → ℝ) (eq : ∀ i j, g i j=r*f i j) :
    r*(m+(∑ i, ∑ j, f i j)/2)=r*m+(1/2:ℝ)*∑ i, ∑ j, g i j := by
  simp_rw [eq,←Finset.mul_sum]
  ring

private theorem pointwise_scaled_ims {g : Rep n} (d : FirstDerivatives L g)
    (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (T : Q.Carrier →L[ℂ] Q.Carrier) (act : ∀ u, Q.evaluation (T u)=twoHoleColumnMult L g (Q.evaluation u))
    (z : Phys × Phys) (s : ℝ) (v : Q.Carrier) :
    (referenceChartPair Q (s • T v) (s • T v) z).re =
      (referenceChartPair Q ((s*s) • T (T v)) v z).re+
      (1/2:ℝ)*∑ i, ∑ j, ‖s • twoHoleColumnMult L (d.d i j) (Q.evaluation v)‖^2 := by
  have sc (s t : ℝ) (u v : Q.Carrier) : (referenceChartPair Q (s • u) (t • v) z).re=
      (s*t)*(referenceChartPair Q u v z).re := by
    rw [←Complex.coe_smul,←Complex.coe_smul,reference_pair_smul]
    simp [←Complex.ofReal_mul]
  rw [sc]
  have sc' := sc (s*s) 1 (T (T v)) v
  rw [one_smul,mul_one] at sc'
  rw [sc',referenceChartPair_ims d sg T act]
  exact scalar_ims_sum _ _ _ _ (fun _ _ => real_smul_norm_sq ..)

private theorem integral_ims_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (p q : Ω → ℝ)
    (loss : Fin n → Fin 3 → Ω → ℝ) (iq : Integrable q μ) (il : ∀ i j, Integrable (loss i j) μ)
    (eq : ∀ᵐ y ∂μ, p y=q y+(1/2:ℝ)*∑ i, ∑ j, loss i j y) :
    (∫ y, p y ∂μ)=(∫ y, q y ∂μ)+(∑ i, ∑ j, ∫ y, loss i j y ∂μ)/2 := by
  rw [integral_congr_ae eq,integral_add iq ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => il i j).const_mul _),
    integral_const_mul,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => il i j)]
  simp_rw [integral_finsetSum _ (fun j _ => il _ j)]
  ring

private theorem physical_mask_ims_ae (x : Phys)
    {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (T : Q.Carrier →L[ℂ] Q.Carrier) (act : ∀ u, Q.evaluation (T u)=twoHoleColumnMult L g (Q.evaluation u))
    (η : Phys → ℝ) (J : S →L[ℂ] S) (jm : ∀ u, ⇑((J u).val) =ᵐ[volY] fun y => η y • T (u.val y))
    (u : S) (V : Fin n → Fin 3 → H)
    (val : ∀ i j, ⇑(V i j) =ᵐ[volY] fun y => η y • twoHoleColumnMult L (d.d i j) (Q.evaluation (u.val y))) :
    ∀ᵐ y ∂volY, (referenceChartPair Q ((J u).val y) ((J u).val y) (x,y)).re =
      (referenceChartPair Q ((J (J u)).val y) (u.val y) (x,y)).re+(1/2:ℝ)*∑ i, ∑ j, ‖V i j y‖^2 := by
  filter_upwards [jm u,jm (J u),ae_all_iff.mpr (fun i => ae_all_iff.mpr (val i))] with y eq eq2 ev
  let v := u.val y
  let z := (x,y)
  change (J u).val y = η y • T v at eq
  change (J (J u)).val y = η y • T ((J u).val y) at eq2
  have qe : (J (J u)).val y=(η y*η y) • T (T v) := calc
    _ = η y • T ((J u).val y) := eq2
    _ = η y • T (η y • T v) := congrArg (fun w => η y • T w) eq
    _ = _ := by rw [T.map_smul_of_tower,smul_smul]
  have left := congrArg₂ (fun q w => (referenceChartPair Q q w z).re) eq eq
  have right := congrArg (fun q => (referenceChartPair Q q v z).re) qe
  have sumEq : (∑ i, ∑ j, ‖V i j y‖^2)=∑ i, ∑ j, ‖η y • twoHoleColumnMult L (d.d i j) (Q.evaluation v)‖^2 :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      congrArg (fun w : ColumnSpace' L n => ‖w‖^2) (ev i j)))
  exact left.trans ((pointwise_scaled_ims d sg T act z (η y) v).trans
    (congrArg₂ (·+·) right.symm (congrArg ((1/2:ℝ)*·) sumEq.symm)))

private theorem integrated_trace_norms {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {p q : Phys → ℝ} {v w : ℝ} (ip : v=∫ y in Y₀, p y) (iq : w=∫ y in Y₀, q y) (hq : IntegrableOn q Y₀ volY)
    (V : Fin n → Fin 3 → Lp B 2 volY) (off : ∀ i j, ∀ᵐ y ∂volY, y∉Y₀ → V i j y=0)
    (e : ∀ᵐ y ∂volY, p y=q y+(1/2:ℝ)*∑ i, ∑ j, ‖V i j y‖^2) : v=w+(∑ i, ∑ j, ‖V i j‖^2)/2 := by
  have il (i : Fin n) (j : Fin 3) : IntegrableOn (fun y => ‖V i j y‖^2) Y₀ volY :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (V i j)).aestronglyMeasurable).mp (Lp.memLp (V i j))).restrict
  calc
    v = ∫ y in Y₀, p y := ip
    _ = (∫ y in Y₀, q y)+(∑ i, ∑ j, ∫ y in Y₀, ‖V i j y‖^2)/2 := integral_ims_sum p q _ hq il (ae_restrict_of_ae e)
    _ = w+(∑ i, ∑ j, ‖V i j‖^2)/2 := by
      rw [iq]
      simp_rw [sqNorm_eq _ (off _ _)]

/-- The exact Γ kinetic loss integrated over the physical second tag. The hypotheses
on J and A are only their equality to the actual multiplier and form on this patch. -/
theorem PhysicalSecondTagFields.supported_ims (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
    (ba : b≤a) (cap : Y₀ ⊆ ball 0 b) {x : Phys} (hx : ‖x‖<b)
    {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (T : Q.Carrier →L[ℂ] Q.Carrier) (act : ∀ u, Q.evaluation (T u)=twoHoleColumnMult L g (Q.evaluation u))
    (η : Phys → ℝ) (hη : MemLp η ⊤ volY) (J : S →L[ℂ] S)
    (jm : ∀ u, ⇑((J u).val) =ᵐ[volY] fun y => η y • T (u.val y))
    (A : S →L⋆[ℂ] S →L[ℂ] ℂ) (am : ∀ u v, A u v=∫ y in Y₀, referenceChartPair Q (u.val y) (v.val y) (x,y))
    (u : S) :
    (A (J u) (J u)).re=(A (J (J u)) u).re+
      (∑ i, ∑ j, ‖conormalSpectatorDerivative (Q:=Q) mY (d.d i j) η hη u‖^2)/2 := by
  let q (v w : S) (y : Phys) := (referenceChartPair Q (v.val y) (w.val y) (x,y)).re
  have hi (v w : S) : IntegrableOn (q v w) Y₀ volY := (F.reference_pair_integrable G ba mY cap hx v.val w.val).re
  have trace (v w : S) : (A v w).re=∫ y in Y₀, q v w y := by
    rw [am]
    exact (integral_re (F.reference_pair_integrable G ba mY cap hx v.val w.val)).symm
  let V (i : Fin n) (j : Fin 3) := conormalSpectatorDerivative (Q:=Q) mY (d.d i j) η hη u
  have val (i : Fin n) (j : Fin 3) := conormalSpectatorDerivative_ae (Q:=Q) mY (d.d i j) η hη u
  have off (i : Fin n) (j : Fin 3) : ∀ᵐ y ∂volY, y∉Y₀ → V i j y=0 := by
    filter_upwards [val i j,(mem_supported_iff mY u.val).mp u.property] with y he empty hy
    exact he.trans (by rw [empty hy,map_zero,map_zero,smul_zero])
  exact integrated_trace_norms (p:=q (J u) (J u)) (q:=q (J (J u)) u) (trace _ _) (trace _ _)
    (hi _ _) V off (physical_mask_ims_ae mY x d sg T act η J jm u V val)

end ThermalCrystals.Ground.GroundCell
