import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWindowCut
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroForcing

/-! # Evaluate the single-gate right side on both kinetic rows -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
open private radial_slot_mem from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroForcing
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space m × Phys

def m1WindowPoint (κ ζ c : ℝ) (P : H →L[ℝ] H) (Y u : Z → H)
    (dx : Fin m → Z → H) (dy : Fin 3 → Z → H) (z : Z) : H :=
  Y z + (κ^2/2) • P (u z) + (c+ζ^2/2) • P (u z) -
    (∑ i, liftDriftComponent κ i z.1 • P (dx i z)) -
    ∑ j, liftDriftComponent ζ j z.2 • P (dy j z)

theorem m1_window_point_mem (κ ζ c : ℝ) (P : H →L[ℝ] H)
    {Y u : Z → H} {dx : Fin m → Z → H} {dy : Fin 3 → Z → H}
    (src : MemLp Y 2 volume) (mu : MemLp u 2 volume)
    (mx : ∀ i, MemLp (dx i) 2 volume) (my : ∀ j, MemLp (dy j) 2 volume) :
    MemLp (m1WindowPoint κ ζ c P Y u dx dy) 2 volume := by
  have b := P.comp_memLp' mu
  have x : MemLp (fun z : Z => ∑ i, liftDriftComponent κ i z.1 • P (dx i z)) 2 volume :=
    memLp_finsetSum _ fun i _ => radial_slot_mem measurable_fst (P.comp_memLp' (mx i)) κ i
  have y : MemLp (fun z : Z => ∑ j, liftDriftComponent ζ j z.2 • P (dy j z)) 2 volume :=
    memLp_finsetSum _ fun j _ => radial_slot_mem measurable_snd (P.comp_memLp' (my j)) ζ j
  exact (((src.add (b.const_smul (κ^2/2))).add (b.const_smul (c+ζ^2/2))).sub x).sub y

private theorem window_x_force_ae (I : Q →L[ℝ] H) (hm : 2 < m) (κ : ℝ)
    (v : energyGraph m I) :
    ⇑(m1XForce I hm κ v) =ᵐ[volume] fun x =>
      (-1 : ℝ) • (∑ i, liftDriftComponent κ i x • energyGradient I i v x) +
        (κ^2/2) • energyValue I v x := by
  let a := fun i => x_component hm κ i (energyGradient I i v)
  have hit (i) : ⇑(a i) =ᵐ[volume] fun x => liftDriftComponent κ i x • energyGradient I i v x := by
    let h := liftDriftComponent_memLp_top hm κ i
    let u := energyGradient I i v
    have z := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).coeFn_holder (r := 2) (h.toLp _) u
    filter_upwards [z,h.coeFn_toLp] with x hx hc
    exact hx.trans (congrArg (fun c : ℝ => c • u x) hc)
  have eq : m1XForce I hm κ v = (-1 : ℝ) • (∑ i, a i) + (κ^2/2) • energyValue I v := by
    simp only [m1XForce,add_apply,smul_apply,sum_apply,comp_apply,a]
  rw [eq]
  filter_upwards [Lp.coeFn_add ((-1 : ℝ) • (∑ i, a i)) ((κ^2/2) • energyValue I v),
    Lp.coeFn_smul (-1 : ℝ) (∑ i, a i),Lp.coeFn_smul (κ^2/2) (energyValue I v),
    Lp.coeFn_finsetSum Finset.univ a,ae_all_iff.mpr hit] with x e t h g r
  simpa only [Pi.add_apply,t,h,Pi.smul_apply,g,Finset.sum_apply,fun i => r i] using e

private theorem window_y_force_ae (I : Q →L[ℝ] H) (ζ c : ℝ)
    (w : energyGraph 3 (energyValue (n := m) I)) :
    let V := energyValue (n := m) I
    ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (Space m)),
      principalSecondTag V ζ c w y x = (c+ζ^2/2) • energyValue V w y x -
        ∑ j, liftDriftComponent ζ j y • energyGradient V j w y x := by
  intro V
  filter_upwards [principalSecondTag_ae V ζ c w] with y e
  let A : Column m H := (c+ζ^2/2) • energyValue V w y
  let a : Fin 3 → Column m H := fun j => liftDriftComponent ζ j y • energyGradient V j w y
  have e' : principalSecondTag V ζ c w y = A - ∑ j, a j := e
  filter_upwards [Lp.coeFn_sub A (∑ j, a j), Lp.coeFn_smul (c+ζ^2/2) (energyValue V w y),
    Lp.coeFn_finsetSum Finset.univ a,
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (liftDriftComponent ζ j y) (energyGradient V j w y))]
    with x h t g r
  have sx : (∑ j, a j : Column m H) x = ∑ j, liftDriftComponent ζ j y • energyGradient V j w y x :=
    (g.trans (Finset.sum_apply x _ _)).trans (Finset.sum_congr rfl fun j _ => r j)
  exact (congrArg (fun f : Column m H => f x) e').trans (h.trans (congrArg₂ (· - ·) t sx))

omit [CompleteSpace H] in
private theorem point_algebra (P : H →L[ℝ] H) (Yv uv u1 u2 : H) (g1 gx : Fin m → H)
    (g2 gy : Fin 3 → H) (ax : Fin m → ℝ) (ay : Fin 3 → ℝ) (κ ζ c : ℝ)
    (h1 : u1 = uv) (h2 : u2 = uv) (hx : ∀ i, g1 i = gx i) (hy : ∀ j, g2 j = gy j) :
    Yv + P ((-1 : ℝ) • (∑ i, ax i • g1 i) + (κ^2/2) • u1 + ((c+ζ^2/2) • u2 - ∑ j, ay j • g2 j)) =
      Yv + (κ^2/2) • P uv + (c+ζ^2/2) • P uv - (∑ i, ax i • P (gx i)) -
        ∑ j, ay j • P (gy j) := by
  subst h1 h2
  simp only [hx, hy, neg_smul, one_smul, map_add, map_sub, map_neg, map_sum,
    ContinuousLinearMap.map_smul]
  abel

/-- Evaluate the uncut right side. The depth-three source Y already
has its single observation. No additional P acts on that summand. -/
theorem m1_window_rhs_ae (I : Q →L[ℝ] H) (P : H →L[ℝ] H) (hm : 2 < m) (κ ζ c : ℝ)
    (w : energyGraph 3 (energyValue (n := m) I))
    {Y u : Z → H} {dx : Fin m → Z → H} {dy : Fin 3 → Z → H}
    (src : MemLp Y 2 volume) (mu : MemLp u 2 volume) :
    let V := energyValue (n := m) I
    let s := energyTransverse V w
    let K := P.compLpL 2 (volume : Measure (Space m))
    topZeroOuter u = energyValue V w →
    (∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (Space m)),
      (∀ i, energyGradient I i (s y) x = dx i (x,y)) ∧
      (∀ j, energyGradient V j w y x = dy j (x,y))) →
    ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (Space m)),
      m1WindowRhs I hm κ ζ c K w Y y x = m1WindowPoint κ ζ c P Y u dx dy (x,y) := by
  intro V s K val read
  let X := m1XForce I hm κ
  let D := principalSecondTag V ζ c w
  let g := X.compLpL 2 volume s + D
  have ev := topZeroOuter_ae mu
  rw [val] at ev
  filter_upwards [Lp.coeFn_add (topZeroOuter Y) (K.compLpL 2 volume g),topZeroOuter_ae src,
    K.coeFn_compLpL g,Lp.coeFn_add (X.compLpL 2 volume s) D,X.coeFn_compLpL s,
    window_y_force_ae I ζ c w,ev,V.coeFn_compLpL s,read] with y e h t a b py v r grad
  have gy : g y = X (s y) + D y := a.trans (congrArg (· + D y) b)
  have outer : m1WindowRhs I hm κ ζ c K w Y y = topZeroOuter Y y + K (X (s y) + D y) :=
    e.trans (congrArg (topZeroOuter Y y + ·) (t.trans (DFunLike.congr_arg K gy)))
  have r' : energyValue V w y = V (s y) := r
  filter_upwards [Lp.coeFn_add (topZeroOuter Y y) (K (X (s y) + D y)),h,
    P.coeFn_compLpL (X (s y) + D y),Lp.coeFn_add (X (s y)) (D y),
    window_x_force_ae I hm κ (s y),py,v,grad] with x add srcx map sum px sy ux gr
  have vx : energyValue I (s y) x = u (x,y) :=
    (congrArg (fun f : Column m H => f x) r'.symm).trans ux
  have inner : (X (s y) + D y : Column m H) x =
      (-1 : ℝ) • (∑ i, liftDriftComponent κ i x • energyGradient I i (s y) x) +
        (κ^2/2) • energyValue I (s y) x + ((c+ζ^2/2) • energyValue V w y x -
          ∑ j, liftDriftComponent ζ j y • energyGradient V j w y x) :=
    sum.trans (congrArg₂ (· + ·) px sy)
  have lhs : m1WindowRhs I hm κ ζ c K w Y y x = Y (x,y) + P ((X (s y) + D y : Column m H) x) :=
    (congrArg (fun f : Column m H => f x) outer).trans (add.trans (congrArg₂ (· + ·) srcx map))
  exact (lhs.trans (congrArg (fun z => Y (x,y) + P z) inner)).trans
    (point_algebra P (Y (x,y)) (u (x,y)) _ _ _ (fun i => dx i (x,y)) _ (fun j => dy j (x,y))
      (fun i => liftDriftComponent κ i x) (fun j => liftDriftComponent ζ j y) κ ζ c vx ux gr.1 gr.2)

end ThermalCrystals.Ground.LiftRegularity
