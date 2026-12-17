import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftPaid
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootOrders
import ThermalCrystals.Ground.TwoHoleTailPhysicalStep

/-! A paid physical rung from the two rows retained by the ground producer.
The unshifted next weighted gate pays. The unused fixed gate supplies
the shifted test. Both use the actual finite-family root. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)

private theorem radial_gate_off {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    {Γ : GroundCell M l hl} {hN : M.q*l^3 = n+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b α : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (ha : 0 < α) {h₀ : ℝ} (hh₀ : 0 < h₀) {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (j : ℕ) (hj : j ≤ top) {g : Rep n} (d : FirstDerivatives (Λ.supercell l hl) g)
    (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) :
    ∀ u, ∀ᵐ y ∂μ, y ∉ closedBall (0:Phys) (b/4) →
      (conormalDriftRadialGate Q ha (mYb b) d sg hh₀ j).value u y = 0 := by
  intro u
  have val := plateau_conormalGate_value_ae Q ha (mYb b) d sg (rootRadialCut h₀ j)
    (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2 u
  filter_upwards [val] with y hy
  intro far
  have hn : y ∉ tsupport (rootRadialCut h₀ j) :=
    fun hz => far (physical_radial_root_support hh₀ room j hj hz)
  exact hy.trans (by rw [image_eq_zero_of_notMem_tsupport hn, zero_smul])

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- Apply the outer row at the chosen symbol. The gate moved onto the
source uses this same symbol. Only the paid norm sees the wider gate. -/
private theorem paid_at_radial_rung {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    {Γ : GroundCell M l hl} {hN : M.q*l^3 = n+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b r D h₀ : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) (hw : 0 < width) (hb : 0 < b) (hr : 0 < r) (hh₀ : 0 < h₀)
    {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4) (j Ncol : ℕ) (hj : j+1 ≤ top)
    {g : Rep n} (d : FirstDerivatives (Λ.supercell l hl) g)
    (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (keep : ∀ q, twoHoleSmoothRep n X Y (2*(2*(2*width))) q * g q = g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h : Phys) (small : ‖h‖ < h₀) (off' : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0)
    {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ) (tr : t ≤ r/8)
    (Z ζ cₛ ζmax A : ℝ) (hn : 0 ≤ physicalDriftCost ζmax 1 A) :
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let J := conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) d sg hh₀ j
    let J₂ := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) d sg hh₀ j h
    let vel := conormalVelocity Q (conormalAlpha_pos hD) (mYb b) d sg
      (rootRadialCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
    let S := graphShift E (mYb b) η sm cp off h
    let T := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) off' (-h)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
    ∀ (Cr : PhysicalChartColumns (ipF := ip) G.kinetic Ncol) (s outer : ConormalInteriorStep G)
      (wide : G.Mask) (act : Phys → supported Q.Carrier (mYb b) → supported Q.Carrier (mYb b) → ℂ),
      let u := physicalShiftRoot (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
        (A := ↥(supported Q.Carrier (mYb b))) (H := Lp (ColumnSpace' (Λ.supercell l hl) n) 2 μ) G Cr
      s.PhysicalReadout J (ball 0 (r/8)) s.χ Z ζ C act → s.Row u →
      outer.PhysicalReadout (conormalFixedGate Q hD (mYb b) hb Ncol)
        (ball 0 (conormalFixedRadius r Ncol)) (conormalFixedXCut r Ncol) Z ζ C act →
      outer.Row u →
      PhysicalDriftPayment E inj (mYb b) η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
        J J₂ wide cₛ ζ ζmax 1 A →
      PhysicalPaidRung (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) n)
        (G := G) s Cr (physicalCutQuotient E inj (mYb b) η sm cp off h Cr cₛ)
        J vel (physicalShiftForm (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
          (A := ↥(supported Q.Carrier (mYb b))) (H := Lp (ColumnSpace' (Λ.supercell l hl) n) 2 μ)
          G s cₛ S T) J₂.full wide (χ j)
        Z ζ (C+ζ^2/2) (physicalDriftCost ζmax 1 A) := by
  intro E inj G J J₂ vel S T
  refine fun Cr s outer wide act data row read unused paid => ?_
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
  let u := physicalShiftRoot (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
    (A := ↥(supported Q.Carrier (mYb b))) (H := Lp (ColumnSpace' (Λ.supercell l hl) n) 2 μ) G Cr
  have idx : j ≤ top := (Nat.le_succ j).trans hj
  have rev := physical_reverse_rung Q hD (mYb b) hw hb hr hh₀ room j Ncol hj d sg keep
    η h small (contDiff_shift sm h) (hasCompactSupport_shift cp h) off' s outer data read u unused
  have van := radial_gate_off Q (conormalAlpha_pos hD) hh₀ room j idx d sg
  have sub : closedBall (0:Phys) (cuts.radius j) ⊆ ball (0:Phys) (r/8) :=
    closedBall_subset_ball ((cuts.inside j idx).trans_le tr)
  have result := physical_shift_paid_rung (c := cₛ) (ζmax := ζmax) (Cη := 1) (A := A)
    (T := closedBall (0:Phys) (b/4)) (V := ball (0:Phys) (b/2))
    E inj (mYb b) η sm cp off h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    off' Cr s J J₂ wide vel rfl data row rev van isOpen_ball flat
    (closedBall_subset_ball (by linarith only [hb] : b/4 < b/2))
    paid hn (χ j) (cuts.smooth j) (cuts.compact j) (cuts.vanish j) sub
  exact result

theorem physical_ground_paid_rung {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    (c R : Phys) {C D b r δg h₀ : ℝ} (top : ℕ) (hδg : 0 < δg)
    (Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (hb : 0 < b) (hr : 0 < r) (hh₀ : 0 < h₀)
    (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile) (Z ζ r_obs p q : ℝ)
    {ζmax A : ℝ} (hζ : 0 ≤ ζ) (hζm : ζ ≤ ζmax) (hA : 0 ≤ A)
    (bound : ∀ j ≤ top, ∀ (h y : Phys) (i : Fin 3),
      |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η) (hη : ∀ y, |η y| ≤ 1)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h : Phys) (small : ‖h‖ < h₀) (off' : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0)
    {cₛ : ℝ} (hch : |cₛ| * ‖h‖ ≤ 1) {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ}
    (cuts : PhysicalRootCutoffs top t c₀ χ) (tr : t ≤ r/8)
    (j Ncol : ℕ) (hj : j+1 ≤ top) :
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k
    let J₂ := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) hh₀ j h
    let vel := conormalVelocity Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j)
      (rootRadialCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
    let S := graphShift E (mYb b) η sm cp off h
    let T := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) off' (-h)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        (embed E (mYb b))
    ∀ (Cr : PhysicalChartColumns (ipF := ip) G.kinetic Ncol) (s outer : ConormalInteriorStep G)
      (act : Phys → supported Q.Carrier (mYb b) → supported Q.Carrier (mYb b) → ℂ),
      s.PhysicalReadout (J j) (ball 0 (r/8)) s.χ Z ζ C act → s.Row (physicalShiftRoot (ipF := ip) G Cr) →
      outer.PhysicalReadout (conormalFixedGate Q hD (mYb b) hb Ncol)
        (ball 0 (conormalFixedRadius r Ncol)) (conormalFixedXCut r Ncol) Z ζ C act →
      outer.Row (physicalShiftRoot (ipF := ip) G Cr) →
      PhysicalPaidRung (ipF := ip) (G := G) s Cr (physicalCutQuotient E inj (mYb b) η sm cp off h Cr cₛ)
        (J j) vel (physicalShiftForm (ipF := ip) G s cₛ S T) J₂.full (J (j+1)) (χ j)
        Z ζ (C+ζ^2/2) (physicalDriftCost ζmax 1 A) := by
  intro E inj G d sg J J₂ vel S T
  refine fun Cr s outer act data row read unused => ?_
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
  have idx : j ≤ top := le_trans (Nat.le_succ j) hj
  have bounds := physical_root_width hδg top hl
  have hw := bounds.2.1
  have fine := bounds.2.2
  have htwo : (0:ℝ) < 2 := by norm_num
  have hw₈ := mul_pos htwo (mul_pos htwo (mul_pos htwo hw))
  have keep := Γ.twoHoleGateRep_keep ηs hηs c R Z ζ r_obs p (q+(j:ℝ)/2) δg hδg j
    hw₈ (fine j idx).2
  have paid := Γ.physical_literal_drift_payment Q (conormalAlpha_pos hD) (mYb b) ηs hηs
    c R Z ζ r_obs p q δg hδg hh₀ top hA bound j idx η h small (contDiff_shift sm h)
    (hasCompactSupport_shift cp h) hch hζ hζm hη
  have applyRung := paid_at_radial_rung Q hD hw hb hr hh₀ room j Ncol hj (d j) (sg j) keep
    η sm cp off flat h small off' cuts tr Z ζ cₛ ζmax A
    (physicalDriftCost_nonneg (hζ.trans hζm) zero_le_one hA) Cr s outer (J (j+1)) act
  exact applyRung data row read unused paid

end ThermalCrystals.Ground.GroundCell
