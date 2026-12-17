import ThermalCrystals.Ground.ColdRootSource
import ThermalCrystals.Ground.ColdAxisPoint
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1WindowTransport
import ThermalCrystals.Ground.LiftWindowKinematics

/-! # Read both radial operators on one joint representative -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter

universe u
namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {Q H : Type u}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Chart" => Space m × Phys

/-- The lifted X force acts on the actual gradient in all `m > 2` coordinates. -/
theorem xForce_read (I : Q →L[ℝ] H) (hm : 2 < m) (κ : ℝ) (v : energyGraph m I) :
    ⇑(m1XForce I hm κ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x) := by
  rw [m1_x_force_eq]
  exact originalXForce_read I κ v

private theorem axisMem {n : ℕ} (κ C : ℝ) {x : Chart → Space n} (hx : Measurable x)
    {u : Chart → H} {d : Fin n → Chart → H}
    (mu : MemLp u 2 volume) (md : ∀ i, MemLp (d i) 2 volume) :
    MemLp (fun z => axisPoint κ C (x z) (u z) (fun i => d i z)) 2 volume := by
  have coeff (i : Fin n) : MemLp (fun z => liftDriftComponent κ i (x z)) ⊤ volume := by
    have hm : Measurable (liftDriftComponent κ i ∘ x) :=
      (measurable_const.mul (measurable_norm.inv.mul (EuclideanSpace.proj i).continuous.measurable)).comp hx
    exact memLp_top_of_bound hm.aestronglyMeasurable |κ|
      (.of_forall fun z => driftComponent_le κ i (x z))
  have drift : MemLp (fun z => ∑ i, liftDriftComponent κ i (x z) • d i z) 2 volume :=
    memLp_finsetSum _ fun i _ => (coeff i).smul (md i)
  exact (mu.const_smul (C + κ^2/2)).sub drift

/-- Compare the X and Y pieces before moving the single observation
through the sum. The external source is already observed. -/
def rootPoint (J : H →L[ℝ] H) (κ ζ C : ℝ) (Y u : Chart → H)
    (dx : Fin m → Chart → H) (dy : Fin 3 → Chart → H) (z : Chart) : H :=
  Y z + J (axisPoint κ 0 z.1 (u z) (fun i => dx i z) +
    axisPoint ζ C z.2 (u z) (fun i => dy i z))

theorem rootPoint_mem (J : H →L[ℝ] H) (κ ζ C : ℝ)
    {Y u : Chart → H} {dx : Fin m → Chart → H} {dy : Fin 3 → Chart → H}
    (src : MemLp Y 2 volume)
    (mu : MemLp u 2 volume) (mx : ∀ i, MemLp (dx i) 2 volume)
    (my : ∀ i, MemLp (dy i) 2 volume) :
    MemLp (rootPoint J κ ζ C Y u dx dy) 2 volume :=
  src.add (J.comp_memLp' ((axisMem κ 0 measurable_fst mu mx).add
    (axisMem ζ C measurable_snd mu my)))

private theorem axisColumn (κ C : ℝ) (y : Phys) (u : Column m H)
    (d : Fin 3 → Column m H) :
    ∀ᵐ x ∂volume, axisPoint κ C y u d x = axisPoint κ C y (u x) (fun i => d i x) := by
  let a := fun i => liftDriftComponent κ i y • d i
  filter_upwards [Lp.coeFn_sub ((C + κ^2/2) • u) (∑ i, a i),
    Lp.coeFn_smul (C + κ^2/2) u, Lp.coeFn_finsetSum Finset.univ a,
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (liftDriftComponent κ i y) (d i))]
    with x row val sum slots
  change (((C + κ^2/2) • u - ∑ i, a i : Column m H) x) = _
  rw [row]
  simp only [Pi.sub_apply, val, sum, Finset.sum_apply, a, fun i => slots i,
    Pi.smul_apply, axisPoint]

private theorem sourceColumn (J : H →L[ℝ] H) (Y X T : Column 3 (Column m H)) :
    let K := J.compLpL 2 (volume : Measure (Space m))
    ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (Space m)),
      (Y + K.compLpL 2 volume (X + T) : Column 3 (Column m H)) y x =
        Y y x + J (X y x + T y x) := by
  intro K
  filter_upwards [Lp.coeFn_add Y (K.compLpL 2 volume (X + T)), K.coeFn_compLpL (X + T),
    Lp.coeFn_add X T] with y a b c
  have e : (Y + K.compLpL 2 volume (X + T) : Column 3 (Column m H)) y =
      Y y + K (X y + T y) := by simpa only [Pi.add_apply, b, c] using a
  rw [e]
  filter_upwards [Lp.coeFn_add (Y y) (K (X y + T y)), J.coeFn_compLpL (X y + T y),
    Lp.coeFn_add (X y) (T y)] with x p q r
  change K (X y + T y) x = _ at q
  simpa only [Pi.add_apply, q, r] using p

/-- The derivatives are those of the same joint preimage. The choice
of representative requires no additional derivative of the seed. -/
theorem rootPoint_read (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (J : H →L[ℝ] H) (κ ζ C : ℝ) (X : energyGraph m I →L[ℝ] Column m H)
    (law : ∀ v : energyGraph m I, ⇑(X v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    (w : energyGraph 3 (energyValue (n := m) I))
    (r : WindowTransport.Joint (m := m) I) {Y : Chart → H} (src : MemLp Y 2 volume) :
    let V := energyValue (n := m) I
    let s := energyTransverse V w
    let u := fun z => I (r.value z)
    topZeroOuter u = energyValue V w →
    ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (Space m)),
      energyTransverse I (s y) x = r.value (x,y) ∧
      (∀ i, energyGradient I i (s y) x = r.dx i (x,y)) ∧
      (∀ j, energyGradient V j w y x = r.dy j (x,y)) ∧
      rootSourceWith I J X ζ C w Y y x = rootPoint J κ ζ C Y u r.dx r.dy (x,y) := by
  intro V s u val
  have rows := WindowKinematics.identify (m := m) (F := ↥(energyGraph m I)) I inj
    (energyTransverse (n := m) I) V (energyGradient (n := m) I) (fun _ => rfl)
    (energyValue_gradient (n := m) I) s (fun j => energyGradient V j w)
    (energyValue_gradient V w) r.mem r.memX r.memY r.weakX r.weakY val
  let T := principalSecondTag V ζ C w
  have values := topZeroOuter_ae (f := u) (I.comp_memLp' r.mem)
  rw [val] at values
  filter_upwards [rows, values, V.coeFn_compLpL s, X.coeFn_compLpL s,
    principalSecondTag_ae V ζ C w, topZeroOuter_ae src,
    sourceColumn J (topZeroOuter Y) (X.compLpL 2 volume s) T] with y read v ev ex ey sy rhs
  change energyValue V w y = V (s y) at ev
  change T y = axisPoint ζ C y (energyValue V w y) (fun i => energyGradient V i w y) at ey
  filter_upwards [read, v, sy, rhs, law (s y),
    axisColumn ζ C y (energyValue V w y) (fun i => energyGradient V i w y)]
    with x a b c h gx gy
  refine ⟨a.1, a.2.1, a.2.2, h.trans ?_⟩
  change energyValue V w y x = u (x,y) at b
  have bx : energyValue I (s y) x = u (x,y) :=
    (congrArg (fun t : Column m H => t x) ev.symm).trans b
  change X (s y) x = axisPoint κ 0 x (energyValue I (s y) x)
    (fun i => energyGradient I i (s y) x) at gx
  simp only [rootPoint, c, ex, gx, ey, gy, bx, b, a.2.1, a.2.2]

end ThermalCrystals.Ground.ColdGain
