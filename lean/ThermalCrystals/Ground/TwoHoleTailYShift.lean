import ThermalCrystals.Ground.GenericAngularSupportedFibre
import ThermalCrystals.Ground.TwoHoleTailShiftLeaves

/-!
# The y-shift on the supported transverse chart

The y-words of the 2B (`twoHole_conormal_tail_2B_statement`) tail come from difference quotients of shifts in the transverse variable.
Translation does not preserve vectors supported in the transverse chart set `Y`, so the shift used
on the chart is a translation followed by a smooth cutoff `η` that vanishes off `Y`:

* `yShift h`: translation `u ↦ u (· + h)` on `L²(ℝ³; B)`, an isometry;
* `cutShift η h = M_η ∘ yShift h`;
* `supportedShift`: the same map on the supported spectator space;
* `graphShift`: the map on the y-H¹ graph. The derivative slot is the Leibniz derivative
  `η τ_h d + (∂η) τ_h (E s)`; that it lands in the graph is the leaf `ShiftCutoffGradient`
  (`shiftCutoffGradient_shiftCutoff_weakGradient_holds`).
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volY" => (volume : Measure Phys)

section shift
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Translation by `h` in the transverse variable. -/
def yShift (h : Phys) : Lp B 2 volY →L[ℂ] Lp B 2 volY :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun y : Phys => y+h) (measurePreserving_add_right volY h)).toContinuousLinearMap

theorem yShift_ae (h : Phys) (u : Lp B 2 volY) : ⇑(yShift h u) =ᵐ[volY] fun y => u (y+h) :=
  Lp.coeFn_compMeasurePreserving u _

/-- A continuous compactly supported real function, as a bounded complex multiplier. -/
theorem realMul_memLp {f : Phys → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp (fun y => (f y : ℂ)) ∞ volY :=
  (Complex.continuous_ofReal.comp hf).memLp_top_of_hasCompactSupport
    (hc.comp_left Complex.ofReal_zero) volY

/-- Translation followed by a bounded multiplier. -/
def cutShift (η : Phys → ℂ) (mη : MemLp η ∞ volY) (h : Phys) : Lp B 2 volY →L[ℂ] Lp B 2 volY :=
  (scalarMul η mη).comp (yShift h)

theorem cutShift_ae (η : Phys → ℂ) (mη : MemLp η ∞ volY) (h : Phys) (u : Lp B 2 volY) :
    ⇑(cutShift η mη h u) =ᵐ[volY] fun y => η y • u (y+h) := by
  filter_upwards [scalarMul_ae η mη (yShift h u),yShift_ae h u] with y h1 h2
  change (scalarMul η mη (yShift h u)) y=_
  rw [h1,h2]

end shift

universe v

variable {Q : Type*} {K : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The cut-off shift on the supported spectator space, for a cutoff vanishing off `Y`. -/
def supportedShift {Y : Set Phys} (mY : MeasurableSet Y) (η : Phys → ℂ) (mη : MemLp η ∞ volY)
    (off : ∀ y∉Y, η y=0) (h : Phys) : supported Q mY →L[ℂ] supported Q mY :=
  ((cutShift η mη h).comp (supported Q mY).subtypeL).codRestrict (supported Q mY) fun s => by
    rw [mem_supported_iff]
    filter_upwards [cutShift_ae η mη h (s : Lp Q 2 volY)] with y hy hn
    change (cutShift η mη h (s : Lp Q 2 volY)) y=0
    rw [hy,off y hn,zero_smul]

omit [CompleteSpace Q] [CompleteSpace K] in
theorem supportedShift_val {Y : Set Phys} (mY : MeasurableSet Y) (η : Phys → ℂ) (mη : MemLp η ∞ volY)
    (off : ∀ y∉Y, η y=0) (h : Phys) (s : supported Q mY) :
    (supportedShift mY η mη off h s : Lp Q 2 volY)=cutShift η mη h (s : Lp Q 2 volY) := rfl

omit [CompleteSpace Q] [CompleteSpace K] in
/-- The embedding intertwines the cut-off shifts. -/
theorem embed_supportedShift (E : Q →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y) (η : Phys → ℂ)
    (mη : MemLp η ∞ volY) (off : ∀ y∉Y, η y=0) (h : Phys) (s : supported Q mY) :
    embed E mY (supportedShift mY η mη off h s)=cutShift η mη h (embed E mY s) := by
  apply Lp.ext
  filter_upwards [embed_ae E mY (supportedShift mY η mη off h s),cutShift_ae η mη h (s : Lp Q 2 volY),
    cutShift_ae η mη h (embed E mY s),(embed_ae E mY s).comp_tendsto
      (measurePreserving_add_right volY h).quasiMeasurePreserving.tendsto_ae] with y e1 e2 e3 e4
  rw [e1,e3,supportedShift_val,e2,map_smul]
  exact congrArg (η y • ·) e4.symm

section graph

omit [CompleteSpace K] in
/-- The Hilbert weak gradient only sees almost-everywhere classes. -/
theorem hasHilbertWeakGradient_congr_ae {f f' : Phys → K} {g g' : Fin 3 → Phys → K}
    (weak : HasHilbertWeakGradient f g) (hf : f =ᵐ[volY] f') (hg : ∀ i, g i =ᵐ[volY] g' i) :
    HasHilbertWeakGradient f' g' := by
  intro φ hd hc v
  refine (integral_congr_ae (hf.symm.mono fun _ e => congrArg (fderiv ℝ φ _ v • ·) e)).trans
    ((weak φ hd hc v).trans (congrArg Neg.neg (integral_congr_ae ((ae_all_iff.mpr hg).mono fun x e => ?_))))
  simp only [e]

local notation "P" => PiLp 2 (fun _ : Fin 3 => Lp K 2 volY)

variable (E : Q →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y) (η : Phys → ℝ) (sη : ContDiff ℝ ∞ η)
  (cη : HasCompactSupport η) (off : ∀ y∉Y, η y=0) (h : Phys)

/-- The complex multiplier of the real cutoff. -/
abbrev cutMul : MemLp (fun y => (η y : ℂ)) ∞ volY := realMul_memLp sη.continuous cη

/-- The complex multiplier of a partial derivative of the cutoff. -/
abbrev cutDerivMul (i : Fin 3) : MemLp (fun y => (fderiv ℝ η y (EuclideanSpace.single i 1) : ℂ)) ∞ volY :=
  realMul_memLp ((sη.continuous_fderiv (by simp)).clm_apply continuous_const) (cη.fderiv_apply ℝ _)

/-- The cut-off shift on the transverse jets: the value is shifted and cut off, and each
derivative gets the Leibniz term of the cutoff. -/
def jetShift : Jet (supported Q mY) K →L[ℂ] Jet (supported Q mY) K :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (supported Q mY) P).symm.toContinuousLinearMap.comp
    (((supportedShift mY _ (cutMul η sη cη) (fun y hy => by simp [off y hy]) h).comp (WithLp.fstL 2 ℂ (supported Q mY) P)).prod
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Lp K 2 volY)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i =>
          (cutShift _ (cutMul η sη cη) h).comp ((PiLp.proj 2 (fun _ : Fin 3 => Lp K 2 volY) i).comp
            (WithLp.sndL 2 ℂ (supported Q mY) P)) +
          (scalarMul _ (cutDerivMul η sη cη i)).comp ((yShift h).comp ((embed E mY).comp (WithLp.fstL 2 ℂ (supported Q mY) P))))))

omit [CompleteSpace Q] [CompleteSpace K] in
theorem jetShift_fst (w : Jet (supported Q mY) K) :
    (jetShift E mY η sη cη off h w).fst=supportedShift mY _ (cutMul η sη cη) (fun y hy => by simp [off y hy]) h w.fst :=
  rfl

omit [CompleteSpace Q] [CompleteSpace K] in
theorem jetShift_snd (w : Jet (supported Q mY) K) (i : Fin 3) :
    (jetShift E mY η sη cη off h w).snd i=cutShift _ (cutMul η sη cη) h (w.snd i)+
      scalarMul _ (cutDerivMul η sη cη i) (yShift h (embed E mY w.fst)) :=
  rfl

omit [CompleteSpace Q] in
/-- **The shift stays in the y-H¹ graph** (given the leaf `ShiftCutoffGradient`). -/
theorem jetShift_mem (k8 : shiftCutoffGradient_shiftCutoff_weakGradient_statement.{v}) {w : Jet (supported Q mY) K}
    (hw : w ∈ graph (embed E mY)) : jetShift E mY η sη cη off h w ∈ graph (embed E mY) := by
  rw [mem_graph_iff] at hw ⊢
  have loc (u : Lp K 2 volY) : LocallyIntegrable u volY := (Lp.memLp u).locallyIntegrable (by norm_num)
  have base := k8 K (fun y => (embed E mY w.fst : Lp K 2 volY) y) (fun j y => (w.snd j : Lp K 2 volY) y)
    (loc _) (fun _ => loc _) hw η sη cη h
  have tr {F : Phys → K} {G : Phys → K} (e : F =ᵐ[volY] G) : (fun y => F (y+h)) =ᵐ[volY] fun y => G (y+h) :=
    e.comp_tendsto (measurePreserving_add_right volY h).quasiMeasurePreserving.tendsto_ae
  refine hasHilbertWeakGradient_congr_ae base ?_ ?_
  · rw [jetShift_fst,embed_supportedShift]
    filter_upwards [cutShift_ae _ (cutMul η sη cη) h (embed E mY w.fst)] with y hy
    rw [hy,Complex.coe_smul]
  · intro a
    rw [jetShift_snd]
    filter_upwards [Lp.coeFn_add (cutShift _ (cutMul η sη cη) h (w.snd a))
        (scalarMul _ (cutDerivMul η sη cη a) (yShift h (embed E mY w.fst))),
      cutShift_ae _ (cutMul η sη cη) h (w.snd a : Lp K 2 volY),
      scalarMul_ae _ (cutDerivMul η sη cη a) (yShift h (embed E mY w.fst)),
      yShift_ae h (embed E mY w.fst : Lp K 2 volY)] with y e1 e2 e3 e4
    rw [e1,Pi.add_apply,e2,e3,e4,Complex.coe_smul,Complex.coe_smul]

/-- The cut-off shift on the y-H¹ graph. -/
def graphShift :
    graph (embed E mY) →L[ℂ] graph (embed E mY) :=
  ((jetShift E mY η sη cη off h).comp (graph (embed E mY)).subtypeL).codRestrict (graph (embed E mY))
    fun w => jetShift_mem E mY η sη cη off h shiftCutoffGradient_shiftCutoff_weakGradient_holds.{v} w.property

omit [CompleteSpace Q] in
theorem graphShift_spectator (inj : Function.Injective E)
    (w : graph (embed E mY)) :
    (supportedChart E inj mY).spectator (graphShift E mY η sη cη off h w)=
      supportedShift mY _ (cutMul η sη cη) (fun y hy => by simp [off y hy]) h ((supportedChart E inj mY).spectator w) :=
  rfl

omit [CompleteSpace Q] in
theorem graphShift_dy (inj : Function.Injective E)
    (w : graph (embed E mY)) (i : Fin 3) :
    (supportedChart E inj mY).dy i (graphShift E mY η sη cη off h w)=
      cutShift _ (cutMul η sη cη) h ((supportedChart E inj mY).dy i w)+
        scalarMul _ (cutDerivMul η sη cη i) (yShift h ((supportedChart E inj mY).kinetic w)) :=
  rfl

omit [CompleteSpace Q] in
theorem graphShift_kinetic (inj : Function.Injective E)
    (w : graph (embed E mY)) :
    (supportedChart E inj mY).kinetic (graphShift E mY η sη cη off h w)=
      cutShift _ (cutMul η sη cη) h ((supportedChart E inj mY).kinetic w) :=
  embed_supportedShift E mY _ _ (fun y hy => by simp [off y hy]) h _

end graph

section adjoint

omit [CompleteSpace K] in
/-- The adjoint of a cut-off shift is the reverse shift with the translated cutoff. -/
theorem inner_cutShift (η : Phys → ℝ) (h : Phys) (mη : MemLp (fun y => (η y : ℂ)) ∞ volY)
    (mη' : MemLp (fun y => (η (y-h) : ℂ)) ∞ volY) (u v : Lp K 2 volY) :
    inner ℂ u (cutShift _ mη h v)=inner ℂ (cutShift _ mη' (-h) u) v := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  have e1 : (fun y => inner ℂ (u y) ((cutShift _ mη h v) y)) =ᵐ[volY]
      fun y => (fun z => inner ℂ ((η (z-h) : ℂ) • u (z-h)) (v z)) (y+h) := by
    filter_upwards [cutShift_ae _ mη h v] with y hy
    simp only [hy,add_sub_cancel_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  have e2 : (fun z => inner ℂ ((cutShift _ mη' (-h) u) z) (v z)) =ᵐ[volY]
      fun z => inner ℂ ((η (z-h) : ℂ) • u (z-h)) (v z) := by
    filter_upwards [cutShift_ae _ mη' (-h) u] with z hz
    rw [hz,sub_eq_add_neg]
  rw [integral_congr_ae e1,integral_add_right_eq_self (fun z => inner ℂ ((η (z-h) : ℂ) • u (z-h)) (v z)) h,
    integral_congr_ae e2]

end adjoint

section kernel

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

end kernel

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
