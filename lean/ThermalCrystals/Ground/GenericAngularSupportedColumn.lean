import ThermalCrystals.Ground.GenericAngularTransverseCurry
import ThermalCrystals.Ground.GenericProductChartMultiplier

/-! # A joint physical column in the common angular transverse graph -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain
variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure (Phys × Phys))

/-- Evaluate the chosen representative of an L² column at a physical tag position. -/
def lpValue {B : Type*} [NormedAddCommGroup B] (v : Lp B 2 volY) (x : Phys) : B := v x

private theorem subtype_column {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (W : Submodule ℂ B) [CompleteSpace W] (f : Phys → B) (m : MemLp f 2 volY)
    (h : ∀ᵐ x ∂volY, f x∈W) : ∃ q : Lp W 2 volY, (fun x => (q x).val) =ᵐ[volY] f := by
  let P := W.orthogonalProjectionOnto
  let a := P.comp_memLp' m
  refine ⟨a.toLp _,?_⟩
  filter_upwards [a.coeFn_toLp,h] with x eqn hx
  rw [eqn]
  exact congrArg Subtype.val (W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨f x,hx⟩)

/-- The angular L² distribution of graph vectors, before evaluation on both tag coordinates. -/
abbrev GraphColumn (E : Q →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y) : Type _ :=
  ↥(Lp (↥(graph (embed E mY))) 2 volY)

/-- Physical representative of the embedded graph value. -/
def graphColumnValue (E : Q →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y)
    (w : GraphColumn E mY) (x : Phys) : Lp K 2 volY :=
  embed E mY (lpValue (B:=graph (embed E mY)) w x).val.fst

/-- Physical representative of one transverse component of the graph. -/
def graphColumnDy (E : Q →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y)
    (w : GraphColumn E mY) (i : Fin 3) (x : Phys) : Lp K 2 volY :=
  (lpValue (B:=graph (embed E mY)) w x).val.snd i

/-- The kinetic L² class of the nested chart vector. -/
def graphColumnKinetic (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys}
    (mY : MeasurableSet Y) (w : GraphColumn E mY) : Lp (Lp K 2 volY) 2 volY :=
  (supportedChart E inj mY).kinetic.compLp w

omit [CompleteSpace Q] in
theorem graphColumnKinetic_ae (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys}
    (mY : MeasurableSet Y) (w : GraphColumn E mY) :
    lpValue (B:=Lp K 2 volY) (graphColumnKinetic E inj mY w) =ᵐ[volY] graphColumnValue E mY w :=
  (supportedChart E inj mY).kinetic.coeFn_compLp w


/-- A supported joint L² form column and its actual sectional y derivatives
determine a Bochner L² vector in the common Hilbert graph; all four physical
coordinates are retained on one full-measure set of first-tag positions. -/
theorem exists_supported_chart_column [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace K]
    (E : Q →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y) {u : Phys × Phys → Q}
    {d : Fin 3 → Phys × Phys → K} (mu : MemLp u 2 volP) (md : ∀ i, MemLp (d i) 2 volP)
    (support : ∀ᵐ p ∂volP, p.2∉Y → u p=0)
    (weak : ∀ᵐ x ∂volY, HasHilbertWeakGradient (fun y => E (u (x,y))) (fun i y => d i (x,y))) :
    ∃ w : Lp (graph (embed E mY)) 2 volY, ∀ᵐ (x : Phys) ∂volY,
      (lpValue (B:=Q) ((lpValue (B:=graph (embed E mY)) w x).val.fst.val) =ᵐ[volY] fun y => u (x,y)) ∧
      ∀ i, lpValue (B:=K) ((lpValue (B:=graph (embed E mY)) w x).val.snd i) =ᵐ[volY] fun y => d i (x,y) := by
  classical
  let U := exists_curry_physical_L2 (B:=Q) (u:=u) mu
  let p := U.choose
  have hp := U.choose_spec
  let D i := exists_curry_physical_L2 (B:=K) (u:=d i) (md i)
  let g i := (D i).choose
  have hg i := (D i).choose_spec
  have sp := Measure.ae_ae_of_ae_prod (μ:=volY) (ν:=volY) (p:=fun z => z.2∉Y → u z=0) support
  have belongs : ∀ᵐ x ∂volY, p x ∈ supported Q mY := by
    filter_upwards [hp,sp] with x eqn outside
    apply (mem_supported_iff mY _).mpr
    filter_upwards [eqn,outside] with y ey oy
    exact fun h => ey.trans (oy h)
  let C := subtype_column (supported Q mY) _ (Lp.memLp p) belongs
  let q := C.choose
  have hq := C.choose_spec
  let V (x : Phys) : Jet (supported Q mY) K := WithLp.toLp 2 (q x,WithLp.toLp 2 (fun i => g i x))
  have mV : MemLp V 2 volY := memLp_prodLp_iff.mpr ⟨Lp.memLp q,memLp_piLp_iff.mpr (fun i => Lp.memLp (g i))⟩
  have hq' : ∀ᵐ x ∂volY, ⇑(q x).val =ᵐ[volY] fun y => u (x,y) := by
    filter_upwards [hq,hp] with x h e
    rwa [h]
  have hV : ∀ᵐ x ∂volY, V x∈graph (embed E mY) := by
    filter_upwards [hq',ae_all_iff.mpr hg,weak] with x rep deriv eqn
    apply (mem_graph_iff ..).mpr
    apply chartWeakGradient_congr_ae eqn _ (fun i => (deriv i).symm)
    exact ((embed_ae E mY (q x)).trans (rep.mono fun y h => congrArg E h)).symm
  let W := subtype_column (graph (embed E mY)) V mV hV
  let w := W.choose
  have hw := W.choose_spec
  refine ⟨w,?_⟩
  filter_upwards [hw,hq',ae_all_iff.mpr hg] with x e val der
  have importJet (a : Jet (supported Q mY) K) (ha : a=V x) :
      (lpValue (B:=Q) a.fst.val =ᵐ[volY] fun y => u (x,y)) ∧
      ∀ i, lpValue (B:=K) (a.snd i) =ᵐ[volY] fun y => d i (x,y) := by
    subst a
    exact ⟨val,der⟩
  exact importJet _ e

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
