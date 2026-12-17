import ThermalCrystals.Ground.TwoHoleTailPhysicalFixedRoot
import ThermalCrystals.Ground.TwoHoleTailPhysicalChartColumns
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootRungs
import ThermalCrystals.Ground.TwoHoleLiftBase

/-! Identify the actual empty kinetic column after all physical
outer crops. The output multiplier absorbs both exterior masks on
the original common core, before the angular projection. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)

theorem physical_cropped_kinetic_read {F Q K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 μ) 3) (s : ℕ → ConormalInteriorStep G)
    (X Y : Set Phys) (A T : K →L[ℂ] K) (hold : ∀ v, T (A v) = T v)
    (px : ∀ j, ∀ x ∈ X, (s j).χ ‖x‖ = 1)
    (py : ∀ j (v : Lp K 2 μ), ∀ᵐ y ∂μ, y ∈ Y → A ((s j).J.value v y) = A (v y))
    (w : Lp F 2 μ) (u : Phys × Phys → K)
    (raw : ∀ᵐ x ∂μ, ⇑(G.kinetic (w x)) =ᵐ[μ] fun y => u (x,y))
    {N : ℕ} (Cr : ConormalChartColumns G.kinetic N)
    (crop : Cr.column [] = (List.range N).foldl (fun v j => (s j).crop v) w) :
    ∀ᵐ x ∂μ, x ∈ X → ∀ᵐ y ∂μ, y ∈ Y →
      T ((G.kinetic.compLp (Cr.column [])) x y) = T (u (x,y)) := by
  have step (j : ℕ) (v : Lp F 2 μ) :=
    crop_core_agreement (G := G) (s j) A X Y (px j) (py j) v
  have same := foldl_core_agreement (G := G) s A X Y step (List.range N) w
  rw [← crop] at same
  unfold CoreAgreement at same
  filter_upwards [same, raw, G.kinetic.coeFn_compLp (Cr.column [])] with x hx hr he inside
  rw [he]
  filter_upwards [hx inside, hr] with y hy hu mem
  exact (hold (G.kinetic (Cr.column [] x) y)).symm.trans
    ((congrArg T (hy mem)).trans ((hold (G.kinetic (w x) y)).trans (congrArg T hu)))

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
open private column_right_plateau from ThermalCrystals.Ground.PhysicalConormalCoreReadout

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (c R : Phys)

local notation "S" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' S nₛ

private theorem physical_gate_ground_core {b r : ℝ} (hb : 0 < b) (rb : r ≤ b/2)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1))
    (width ζ : ℝ) (g : Rep nₛ)
    (keep : ∀ q, twoHoleSmoothRep nₛ (greenProjection S c) (greenProjection S R) width q * g q = g q)
    (x y : Phys) (hx : x ∈ closedBall (0:Phys) (r/8)) (hy : y ∈ closedBall (0:Phys) (b/4)) :
    twoHoleColumnMult S g ((Γ.conormalGroundJet hn c R (inner.cut i)
      (twoHoleSmoothMask S nₛ (greenProjection S c) (greenProjection S R) width) ζ).value (x,y)) =
      twoHoleColumnMult S g (Γ.twoHoleGaugedColumn hn c R ζ (x,y)) := by
  have ix : x+c ∈ closedBall c (3*b/4) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_right]
    linarith only [mem_closedBall_zero_iff.mp hx, rb, hb]
  have iy : y+R ∈ closedBall R (3*b/4) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_right]
    linarith only [mem_closedBall_zero_iff.mp hy, hb]
  have tx : (inner.cut i).χ (x+c) = 1 := (inner.core i).1 ix
  have ty : (inner.cut i).η (y+R) = 1 := (inner.core i).2 iy
  rw [conormalGroundJet_value, tx, ty, one_mul, one_mul, ContinuousLinearMap.map_smul_of_tower,
    ← twoHoleColumnMult_smoothRep, column_right_plateau keep, twoHoleGaugedColumn_eq,
    ContinuousLinearMap.map_smul_of_tower] <;> rfl

set_option maxSynthPendingDepth 2 in
theorem physical_ground_plateau {b r δg C D : ℝ} (hδg : 0 < δg) (top : ℕ)
    {green : GreenLocalRepresentative S Γ.cell.green} {hN : M.q*l^3 = nₛ+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R)
      ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (hb : 0 < b) (hr : 0 < r) (rb : r ≤ b/2)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1))
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (Z ζ r_obs p q : ℝ) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let width := (((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let g := Γ.twoHoleGateRep η hη c R Z ζ r_obs p q δg 0
    let T := twoHoleColumnMult S g
    let u := Γ.conormalGroundJet hn c R (inner.cut i) (twoHoleSmoothMask S nₛ X Y width) ζ
    ∀ (w : GraphColumn E (mYb b)),
    (∀ᵐ x ∂μ, lpValue (B:=Kₛ) (graphColumnValue E (mYb b) w x) =ᵐ[μ] fun y => u.value (x,y)) →
    ∀ (s : ℕ → ConormalInteriorStep G),
    (∀ j, (s j).J = conormalFixedGate Q hD (mYb b) hb j) →
    (∀ j, (s j).χ = conormalFixedXCut r j) →
    ∀ {N : ℕ} (Cr : PhysicalChartColumns (ipF := physicalGraphIP E (mYb b)) G.kinetic N),
    Cr.column [] = (List.range N).foldl (fun v j => (s j).crop v) w →
    ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) (r/8) → ∀ᵐ y ∂μ, y ∈ closedBall (0:Phys) (b/4) →
      T ((G.kinetic.compLp (Cr.column [])) x y) = T (Γ.twoHoleGaugedColumn hn c R ζ (x,y)) := by
  intro X Y width E G g T u w raw s mask cut N Cr crop
  have rw := physical_root_width hδg top hl
  have hw := rw.2.1
  have fine := rw.2.2
  have keep := Γ.twoHoleGateRep_keep η hη c R Z ζ r_obs p q δg hδg 0 hw (fine 0 (Nat.zero_le _)).1
  have wide := Γ.twoHoleGateRep_keep η hη c R Z ζ r_obs p q δg hδg 0
    (by positivity) (fine 0 (Nat.zero_le _)).2
  let W := twoHoleColumnMult S (twoHoleSmoothRep nₛ X Y (2*(2*(2*width))))
  have hold (v : Kₛ) : T (W v) = T v := column_right_plateau wide v
  have px (j : ℕ) : ∀ x ∈ closedBall (0:Phys) (r/8), (s j).χ ‖x‖ = 1 :=
    fun x hx => (congrFun (cut j) ‖x‖).trans (conormalFixedXCut_common hr j hx)
  have py (j : ℕ) (v : Lp Kₛ 2 μ) : ∀ᵐ y ∂μ, y ∈ closedBall (0:Phys) (b/4) →
      W ((s j).J.value v y) = W (v y) := by
    have core := conormalFixedGate_value_core Q hD (mYb b) hw hb j v
    have val : (s j).J.value = (conormalFixedGate Q hD (mYb b) hb j).value :=
      congrArg (fun m => m.value) (mask j)
    filter_upwards [core] with y hy oy
    exact (congrArg (fun f => W (f v y)) val).trans (hy oy)
  have seen := physical_cropped_kinetic_read (ipF := physicalGraphIP E (mYb b)) G s
    (closedBall (0:Phys) (r/8)) (closedBall (0:Phys) (b/4)) W T hold px py
    w u.value raw Cr crop
  filter_upwards [seen] with x hx ox
  filter_upwards [hx ox] with y hy oy
  exact (hy oy).trans (Γ.physical_gate_ground_core hn c R hb rb inner i width ζ g keep x y ox oy)

end ThermalCrystals.Ground.GroundCell
