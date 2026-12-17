import ThermalCrystals.Ground.PhysicalConormalGroundFinite
import ThermalCrystals.Ground.PhysicalConormalInteriorStep
import ThermalCrystals.Ground.GenericAngularGroundGraphTest

/-!
# The root column of 2B (`twoHole_conormal_tail_2B_statement`) satisfies the native row under every plateau gate

One graph column `w` realizes the tag-cut gauged ground column (`conormalGroundJet`), with its
weak x-gradient, independently of any spectator gate. For every spectator symbol `g` inside
the plateau of the form-scale mask and every transverse cutoff supported in the tag chart,
the native interior step of the physical chart family has `w` as a row solution.

This is the equation input of the physical Lemma E (`angular_energy_of_row`) for the base word
of 2B, at every weighted depth gate.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nₛ" => N-2
local notation "Kₛ" => ColumnSpace' S nₛ
local notation "μ" => (volume : Measure Phys)

/-- **Root rows.** The root graph column is a row solution of the native step at every
plateau gate and every inner radius. -/
theorem twoColumn_root_rows (Γ : GroundCell M l hl) (hn : 2≤N) {c R : Phys} {b r δ C D : ℝ}
    {K B : ℕ → ℝ} {green : GreenLocalRepresentative S Γ.cell.green} {hN : N=nₛ+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R) (δ/(l:ℝ)) C)
    (hD : 1≤D) (charts : HasPhysicalConormalCharts Q b r D hD K B)
    (hd : 0<δ) (hb : 0<b) (rb : r≤b/2) (hC : 0≤C) (hK : ∀ j, 0≤K j) (hB : ∀ j, 0≤B j)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1)) :
    let width := δ/(l:ℝ)
    let X := greenProjection S c
    let Y := greenProjection S R
    let mY := measurableSet_ball (x:=(0:Phys)) (ε:=b)
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) mY
    let u := Γ.conormalGroundJet hn c R (inner.cut i) (twoHoleSmoothMask S nₛ X Y width)
      (twoHoleSiteCharge M l hl Y)
    ∃ (w : GraphColumn E mY) (dx : Fin 3 → Lp (Lp Kₛ 2 μ) 2 μ),
      HasHilbertWeakGradient (lpValue (B:=Lp Kₛ 2 μ)
        (graphColumnKinetic E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) mY w))
        (fun j => lpValue (B:=Lp Kₛ 2 μ) (dx j)) ∧
      (∀ᵐ x ∂μ, (lpValue (B:=Kₛ) (graphColumnValue E mY w x) =ᵐ[μ] fun y => u.value (x,y)) ∧
        (∀ j, lpValue (B:=Kₛ) (graphColumnDy E mY w j x) =ᵐ[μ] fun y => u.dy j (x,y)) ∧
        ∀ j, lpValue (B:=Kₛ) (lpValue (B:=Lp Kₛ 2 μ) (dx j) x) =ᵐ[μ] fun y => u.dx j (x,y)) ∧
      ∀ {g : Rep nₛ} (d : FirstDerivatives S g) (sg : ∀ (π : Equiv.Perm (Fin nₛ)) q, g (q ∘ π)=g q)
        (_keep : ∀ q, twoHoleSmoothRep nₛ X Y width q*g q=g q)
        (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
        (_hη : tsupport η⊆ball 0 (3*b/4)) {t : ℝ} (_ht : 0<t) (_small : t<r),
        ∃ s : ConormalInteriorStep G,
          s.J=conormalGate Q (conormalAlpha_pos hD) mY d sg η sm cp ∧ s.vel.row=radialVelocity 0 ∧
          s.U=ball 0 r ∧ s.O=ball 0 t ∧ s.χ=conormalRadialCut t ∧
          s.Z=twoHoleSiteCharge M l hl X ∧ s.ζ=twoHoleSiteCharge M l hl Y ∧
          s.κ=C+(twoHoleSiteCharge M l hl Y)^2/2 ∧ s.σ=0 ∧
          (∀ p, 0≤p → p≤t/2 → s.χ p=1) ∧
          (∀ x∈s.U, ∀ f h, s.F₀.val x f h=(2*D) • ∫ y in ball 0 b, referenceChartPair Q
            ((G.spectator f).val y) ((G.spectator h).val y) (x,y)) ∧
          s.Row w := by
  intro width X Y mY E G u
  have pos : 0<width := div_pos hd (by exact_mod_cast (show 0<l from hl))
  have inc : ∀ y, y+R∈tsupport (inner.cut i).η → y∈ball 0 b := by
    intro y hy
    have cap := (inner.support i).2 hy
    have small : ‖y‖≤7*b/8 := by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right] using cap
    exact mem_ball_zero_iff.mpr (by linarith)
  have hg := Γ.exists_conormalGroundJet_graph hn c R pos (conormalAlpha_pos hD) Q (inner.cut i) mY inc
  refine ⟨hg.choose,hg.choose_spec.choose,hg.choose_spec.choose_spec.1,hg.choose_spec.choose_spec.2,?_⟩
  intro g d sg keep η sm cp hη t ht small
  have chart := inner.tensor_chart i
  have st := @HasPhysicalConormalCharts.interiorStep_with_velocity Λ M l nₛ hl Γ hN green X Y width C b r D Q K B
      hD charts (rb.trans (half_le_self hb.le)) hC hK hB t ht small (ball (0:Phys) b) mY (fun _ h => h)
      g d sg η sm cp
  let s := st.choose
  have P := st.choose_spec
  have vel := P.1
  have gate := P.2.1
  have reg := P.2.2.1
  have O := P.2.2.2.1
  have cut := P.2.2.2.2.1
  have z := P.2.2.2.2.2.1
  have y := P.2.2.2.2.2.2.1
  have sh := P.2.2.2.2.2.2.2.1
  have σ0 := P.2.2.2.2.2.2.2.2.1
  have one := P.2.2.2.2.2.2.2.2.2.1
  have form := P.2.2.2.2.2.2.2.2.2.2
  have px : ∀ x∈s.U, (inner.cut i).χ=ᶠ[𝓝 (x+c)] fun _ => 1 := by
    intro x hx
    rw [reg] at hx
    exact chart.2.2.1 x (ball_subset_ball (show r≤3*b/4 by linarith) hx)
  have py : ∀ y, η y≠0 → (inner.cut i).η=ᶠ[𝓝 (y+R)] fun _ => 1 :=
    fun y hy => chart.2.2.2 y (hη (subset_tsupport _ hy))
  refine ⟨s,gate,vel,reg,O,cut,z,y,sh,σ0,one,form,?_⟩
  exact Γ.twoColumn_conormal_native_row hn c R (conormalAlpha_pos hD) Q (inner.cut i) mY chart.1 chart.2.1
    hg.choose hg.choose_spec.choose hg.choose_spec.choose_spec.1 hg.choose_spec.choose_spec.2
    d sg keep η sm cp s gate vel z y sh px py form

end ThermalCrystals.Ground.GroundCell
