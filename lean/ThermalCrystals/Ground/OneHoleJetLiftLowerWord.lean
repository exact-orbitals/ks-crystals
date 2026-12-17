import ThermalCrystals.Ground.OneHoleJetLiftIncrement
import ThermalCrystals.Ground.OneHoleJetIncrementSplitAngular
import ThermalCrystals.Ground.LiftWeakMatrixDerivative

/-! # Mixed derivatives of the physical increment in the spectator symbol space

The first letter is the outer derivative. The empty list, singleton
and pair reduce to the original multiplier, its partial derivative
and its mixed second derivative. We only need lengths through four.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative
open private field_ball_mono from ThermalCrystals.Ground.OneHoleJetLiftIncrement

def oneHoleLowerPartial (f : Phys → ℝ) : List (Fin 3) → Phys → ℝ
  | [] => f
  | i::w => fun x => fderiv ℝ (oneHoleLowerPartial f w) x (EuclideanSpace.single i 1)

theorem oneHole_lower_smooth {f : Phys → ℝ} (sm : ContDiff ℝ ∞ f) (w : List (Fin 3)) :
    ContDiff ℝ ∞ (oneHoleLowerPartial f w) := by
  induction w with
  | nil => exact sm
  | cons i w ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem oneHole_lower_partial_le {f : Phys → ℝ} (sm : ContDiff ℝ ∞ f) (w : List (Fin 3))
    (x : Phys) : |oneHoleLowerPartial f w x| ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  have all (v : List (Fin 3)) (k : ℕ) : ‖iteratedFDeriv ℝ k (oneHoleLowerPartial f v) x‖ ≤
      ‖iteratedFDeriv ℝ (k+v.length) f x‖ := by
    induction v generalizing k with
    | nil => exact le_rfl
    | cons i v ih =>
      let e := EuclideanSpace.single i (1:ℝ)
      have s := (oneHole_lower_smooth sm v).fderiv_right (m := ∞) (by simp)
      have h := norm_iteratedFDeriv_clm_apply_const (c := e) (n := k)
        s.contDiffAt (x := x) (mod_cast le_top)
      rw [norm_iteratedFDeriv_fderiv,show ‖e‖ = 1 by simp [e,PiLp.norm_single],one_mul] at h
      rw [show k+(i::v).length = (k+1)+v.length by simp only [List.length_cons]; omega]
      exact h.trans (ih (k+1))
  calc
    |oneHoleLowerPartial f w x| = ‖iteratedFDeriv ℝ 0 (oneHoleLowerPartial f w) x‖ := by
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    _ ≤ ‖iteratedFDeriv ℝ (0 + w.length) f x‖ := all w 0
    _ = ‖iteratedFDeriv ℝ w.length f x‖ :=
      congrArg (fun n : ℕ => ‖iteratedFDeriv ℝ n f x‖) (Nat.zero_add w.length)

-- Differentiate only the physical slot. The covering parameter is arbitrary,
-- so the induction never unfolds the sector or the periodic representative.
private theorem lower_cover {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X × Phys → ℝ) (sm : ContDiff ℝ ∞ f) (w : List (Fin 3)) :
    ContDiff ℝ ∞ (fun p : X × Phys => oneHoleLowerPartial (fun y => f (p.1,y)) w p.2) := by
  induction w with
  | nil => exact sm
  | cons i w ih =>
    let e := EuclideanSpace.single i (1:ℝ)
    let g := fun p : X × Phys => oneHoleLowerPartial (fun y => f (p.1,y)) w p.2
    have sg : ContDiff ℝ ∞ g := ih
    have eq : (fun p : X × Phys => oneHoleLowerPartial (fun y => f (p.1,y)) (i::w) p.2) =
        fun p => fderiv ℝ g p (0,e) := by
      funext p
      have h := (sg.differentiable (by simp) (p.1,p.2)).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
      exact congrArg (fun L : Phys →L[ℝ] ℝ => L e) h.fderiv
    rw [eq]
    exact (sg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem lower_quotient {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] (π : X → Y) (hπ : IsOpenQuotientMap π)
    (F : Y × Phys → ℝ) (w : List (Fin 3))
    (sm : ContDiff ℝ ∞ (fun p : X × Phys => F (π p.1,p.2))) :
    Continuous (fun p : Y × Phys =>
      oneHoleLowerPartial (fun y => F (p.1,y) - F (p.1,0)) w p.2) := by
  have hP : IsOpenQuotientMap (Prod.map π (id : Phys → Phys)) :=
    ⟨hπ.surjective.prodMap Function.surjective_id,hπ.continuous.prodMap continuous_id,
      hπ.isOpenMap.prodMap IsOpenMap.id⟩
  let f := fun p : X × Phys => F (π p.1,p.2) - F (π p.1,0)
  have atZero : ContDiff ℝ ∞ (fun p : X × Phys => (p.1,(0 : Phys))) :=
    contDiff_fst.prodMk contDiff_const
  have frozen : ContDiff ℝ ∞ (fun p : X × Phys => F (π p.1,0)) := sm.comp atZero
  have sf : ContDiff ℝ ∞ f := sm.sub frozen
  apply hP.continuous_comp_iff.mp
  exact (lower_cover f sf w).continuous

private theorem sector_lower_word {N : ℕ} (S : Lattice) (F : (Fin N → Cell) × Phys → ℝ)
    (w : List (Fin 3)) (sm : ContDiff ℝ ∞ (fun p : (Fin N → Phys) × Phys =>
      F ((fun i => greenProjection S (p.1 i)),p.2)))
    (b : Phys → Rep N) (val : ∀ y q, b y q =
      F ((fun i => (q i).1),y) - F ((fun i => (q i).1),0)) :
    Continuous (fun p : Phys × SectorConfig N => oneHoleLowerPartial (fun y => b y p.2) w p.1) := by
  let π : (Fin N → Phys) → (Fin N → Cell) := fun y k => greenProjection S (y k)
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.piMap fun _ => greenProjection_openQuotient S
  have hq : Continuous (fun q : SectorConfig N => fun i => (q i).1) :=
    continuous_pi fun i => continuous_fst.comp (continuous_apply i)
  have lift : Continuous (fun p : Phys × SectorConfig N =>
      ((fun i => (p.2 i).1 : Fin N → Cell),p.1)) :=
    (hq.comp continuous_snd).prodMk continuous_fst
  simp_rw [val]
  exact (lower_quotient π hπ F w sm).comp lift

private theorem lower_word_slice {N : ℕ} (b : Phys → Rep N) (w : List (Fin 3)) (x : Phys)
    (h : Continuous (fun p : Phys × SectorConfig N =>
      oneHoleLowerPartial (fun y => b y p.2) w p.1)) :
    Continuous (fun q => oneHoleLowerPartial (fun y => b y q) w x) :=
  h.comp (Continuous.prodMk_right x)

-- Fix the scalar function and the path before introducing evaluation on Rep.
private theorem increment_scalar_deriv (f : Phys → ℝ) (hf : ContDiff ℝ ∞ f)
    (x e : Phys) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • e)) (fderiv ℝ f (x + s • e) e) s := by
  let path : ℝ → Phys := fun t => x + t • e
  have line : HasDerivAt path e s := by
    simpa [path] using ((hasDerivAt_id s).smul_const e).const_add x
  have outer : HasFDerivAt f (fderiv ℝ f (path s)) (path s) :=
    (hf.differentiable (by simp) (path s)).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (l := f) (f := path) (f' := e)
    (l' := fderiv ℝ f (path s)) s outer line

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

private theorem lower_joint (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (w : List (Fin 3)) :
    Continuous (fun p : Phys × SectorConfig n =>
      oneHoleLowerPartial (fun x => E.oneHoleIncrementRep η hη c x p.2) w p.1) := by
  let F := fun p : (Fin n → Cell) × Phys =>
    normingRegularTag M l hl E.cell.green η (greenProjection S c) p.1 p.2
  exact sector_lower_word S F w
    (normingRegularTag_lift_smooth M l hl E.cell.green_eq η hη c n)
    (E.oneHoleIncrementRep η hη c) (E.oneHoleIncrementRep_apply η hη c)

def oneHoleLowerWord (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (w : List (Fin 3)) (x : Phys) : Rep n :=
  ⟨fun q => oneHoleLowerPartial (fun y => E.oneHoleIncrementRep η hη c y q) w x,
    lower_word_slice (E.oneHoleIncrementRep η hη c) w x (E.lower_joint η hη c w)⟩

theorem oneHoleLowerWord_continuous (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (w : List (Fin 3)) : Continuous (E.oneHoleLowerWord η hη c w) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact E.lower_joint η hη c w

theorem oneHoleLowerWord_line (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (w : List (Fin 3)) (i : Fin 3) (x : Phys) :
    HasLineDerivAt ℝ (E.oneHoleLowerWord η hη c w)
      (E.oneHoleLowerWord η hη c (i::w) x) x (EuclideanSpace.single i 1) := by
  let e := EuclideanSpace.single i (1:ℝ)
  let b := fun t : ℝ => E.oneHoleLowerWord η hη c w (x + t • e)
  let db := fun t : ℝ => E.oneHoleLowerWord η hη c (i::w) (x + t • e)
  have cont : Continuous db := (E.oneHoleLowerWord_continuous η hη c (i::w)).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  let I := fun t : ℝ => ∫ s in (0 : ℝ)..t, db s
  have dI : HasDerivAt I (db 0) 0 := intervalIntegral.integral_hasDerivAt_right
    (cont.intervalIntegrable 0 0) cont.aestronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
  have eq : b = fun t => b 0 + I t := by
    funext t
    apply ContinuousMap.ext
    intro q
    let L : Rep n →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ q
    have point (s : ℝ) : HasDerivAt (fun a => L (b a)) (L (db s)) s := by
      let f : Phys → ℝ := oneHoleLowerPartial (fun y => E.oneHoleIncrementRep η hη c y q) w
      have sm : ContDiff ℝ ∞ f := oneHole_lower_smooth (E.contDiff_oneHoleIncrementRep η hη c q) w
      exact increment_scalar_deriv f sm x e s
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => point s) ((L.continuous.comp cont).intervalIntegrable 0 t)
    rw [L.intervalIntegral_comp_comm (cont.intervalIntegrable ..)] at ft
    change L (I t) = L (b t) - L (b 0) at ft
    change L (b t) = L (b 0 + I t)
    rw [map_add,ft]
    abel
  have h : HasDerivAt b (db 0) 0 := by
    exact (dI.const_add (b 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun eq))
  change HasDerivAt b _ 0
  simpa only [db,zero_smul,add_zero] using h

/-- The one-letter words are the coordinate derivatives of the increment itself. -/
theorem oneHoleIncrementRep_line (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (i : Fin 3) (x : Phys) :
    HasLineDerivAt ℝ (E.oneHoleIncrementRep η hη c)
      (E.oneHoleLowerWord η hη c [i] x) x (EuclideanSpace.single i 1) :=
  E.oneHoleLowerWord_line η hη c [] i x

end GroundCell
/-- On the half-width spectator support, every word through a given
order is paid by one field factor. One cell threshold serves every order;
the constant depends on the order. -/
theorem oneHole_lower_word_half {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ L : ℕ, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (q : SectorConfig (spectators M l)),
        oneHoleSmoothRep (cellPoint (Λ.supercell l hl) c) (δ / 2 / (l : ℝ))
          (spectators M l) q ≠ 0 →
        ∀ x : Phys, ‖x‖ < r_obs / 4 → ∀ w : List (Fin 3), w.length ≤ k →
          |E.oneHoleLowerWord η hη c w x q| ≤
            C * E.oneHoleFieldFn η c r_obs (fun k => (q k).1) := by
  have hρ := hη.radius_pos
  obtain ⟨θ,hθ⟩ := small_green_smear (half_pos hρ)
  have fit : ‖toCoordCLM Λ‖ * (r_obs / 2 + 2 * (ρ / 2)) < δ / 2 := by
    rw [show r_obs / 2 + 2 * (ρ / 2) = (r_obs + 2 * ρ) / 2 by ring, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hfit (by norm_num)
  obtain ⟨L₀,jets⟩ := oneHoleJet_increment_jets M c (half_pos hδ) hc.separated
    θ hθ (half_pos hr) fit (by linarith only [hr,hρ,hclear])
  obtain ⟨L₁,field⟩ := oneHole_lift_field_same M c hc hδ η hη hr hfit hclear θ hθ (half_le_self hρ.le)
  obtain ⟨L₂,orig⟩ := oneHole_lift_clear_increment_of_fit M c hc (δ := δ/2) η hη hr
    (by linarith only [hfit]) hclear
  obtain ⟨A,L₃,hA,val⟩ := oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear
  refine ⟨max L₀ (max L₁ (max L₂ L₃)),fun k => ?_⟩
  choose d hd est using (fun i : Fin k => jets i.val)
  obtain ⟨D,hD⟩ := (Set.finite_range d).bddAbove
  let C := max (A*(r_obs/4)) D
  have hC : 0 ≤ C := (mul_nonneg hA (by positivity : 0 ≤ r_obs/4)).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro l hl hL E q hq x hx w len
  obtain ⟨h₀,h₁,h₂,h₃⟩ := (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l ∧ L₃ ≤ l by
    simpa only [max_le_iff] using hL)
  have pos : 0 ≤ E.oneHoleFieldFn η c r_obs (fun k => (q k).1) :=
    zero_le_one.trans (E.one_le_oneHoleFieldFn η c r_obs _)
  cases w with
  | nil =>
    exact (val l hl h₃ E q hq x hx).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hx.le hA).trans (le_max_left _ _)) pos)
  | cons i v =>
    let j : Fin k := ⟨v.length,by simp only [List.length_cons] at len; omega⟩
    have le : d j ≤ C := (hD ⟨j,rfl⟩).trans (le_max_right _ _)
    obtain ⟨g,-⟩ := E.exists_greenLocalRepresentative
    have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr (show 0 < l from hl)
    have mem := mem_oneHoleSupport_of_smoothRep_ne_zero (div_pos (half_pos hδ) hl') hq
    let f := fun y => E.oneHoleIncrementRep η hη c y q
    have eq : f =ᶠ[𝓝 x] fun y =>
        twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) c) y q := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        (show ‖x‖ < r_obs + ρ by linarith))] with y hy
      exact (orig l hl h₂ E g y (mem_ball_zero_iff.mp hy) ((0 : ℕ), (0 : Fin 2), q) mem).symm.trans
        (oneHoleResidualIncrement_eq_oneTag E g c y q)
    have same := field l hl h₁ E ((0 : ℕ), (0 : Fin 2), q) mem
    refine le_trans ?_ (mul_le_mul_of_nonneg_right le pos)
    refine (oneHole_lower_partial_le (E.contDiff_oneHoleIncrementRep η hη c q) (i::v) x).trans ?_
    change ‖iteratedFDeriv ℝ (j.val+1) f x‖ ≤ _
    rw [(eq.iteratedFDeriv ℝ (j.val+1)).eq_of_nhds,same]
    exact (est j l hl h₀ E g q hq x (by linarith only [hx])).trans
      (mul_le_mul_of_nonneg_left (field_ball_mono E c θ hθ (half_le_self hr.le) _) (hd j))

/-- The words through order four, with one constant. -/
theorem oneHole_lower_four_half {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (q : SectorConfig (spectators M l)),
        oneHoleSmoothRep (cellPoint (Λ.supercell l hl) c) (δ / 2 / (l : ℝ))
          (spectators M l) q ≠ 0 →
        ∀ x : Phys, ‖x‖ < r_obs / 4 → ∀ w : List (Fin 3), w.length ≤ 4 →
          |E.oneHoleLowerWord η hη c w x q| ≤
            C * E.oneHoleFieldFn η c r_obs (fun k => (q k).1) := by
  obtain ⟨L,pay⟩ := oneHole_lower_word_half M c hc hδ η hη hr hfit hclear
  obtain ⟨C,hC,bound⟩ := pay 4
  exact ⟨C,L,hC,bound⟩

end ThermalCrystals.Ground
