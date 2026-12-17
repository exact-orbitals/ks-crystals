import ThermalCrystals.Ground.TwoHoleTailPhysicalNativePair
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoublePlateau
import ThermalCrystals.Ground.TwoHoleTailPhysicalRungKernel

/-! Build the second pad on the finite cut quotients. Only two
reverse supports enter. The mixed test uses their reverse composition
on the original root and its first unused tower row. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep ConormalChartColumns

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

private theorem gp_width_at {δg : ℝ} (hδg : 0 < δg) {l : ℕ} (hl : 1 ≤ l)
    {j top : ℕ} (idx : j ≤ top) :
    let w := (((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)
    0 < w ∧ 0 < 2*(2*(2*w)) ∧
      4 * (2*(2*(2*w))) ≤ 2 * ((8*δg)/(2:ℝ)^j/(l:ℝ)) := by
  intro w
  have scale := physical_root_width hδg top hl
  have hw : 0 < w := scale.2.1
  exact ⟨hw, by positivity, (scale.2.2 j idx).2⟩

private theorem gp_plateau {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    (c R : Phys) {C D b r δg h₀ : ℝ} (top : ℕ) (hδg : 0 < δg)
    (Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (hb : 0 < b) (hr : 0 < r) (hh₀ : 0 < h₀)
    (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile) (Z ζ r_obs p q : ℝ)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η) (hη : ∀ y, |η y| ≤ 1)
    (h k : Phys) (hh : ‖h‖ < h₀/2) (hk : ‖k‖ < h₀/2) (width₀ : h₀ ≤ b/32)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    (K₂ Ncol last : ℕ) (hK : 1 ≤ K₂) (spare : last+1 ≤ top) :
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k
    let act := fun x (p q : supported Q.Carrier (mYb b)) =>
      (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
    let S' := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T' := graphShift E (mYb b) _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        (embed E (mYb b))
    ∀ (Cr : PhysicalChartColumns (ipF := ip) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G)
      (outer : ConormalInteriorStep G),
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 (r/8)) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := ip) G Cr)) →
      outer.PhysicalReadout (conormalFixedGate Q hD (mYb b) hb Ncol)
        (ball 0 (conormalFixedRadius r Ncol)) (conormalFixedXCut r Ncol) Z ζ C act →
      outer.Row (physicalShiftRoot (ipF := ip) G Cr) →
    (∀ j ≤ last, ∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ (s j).U →
      let a := (s j).J.full ((s j).J.full f)
      let src := (s j).physicalTestRow (physicalShiftRoot (ipF := ip) G Cr) ψ
      src a = 0 ∧ src (S' a) = 0 ∧ src (T' a) = 0 ∧ src (S' (T' a)) = 0) := by
  intro E G d sg J act S' T' Cr s outer data read unused
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
    instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
      (embed E (mYb b))
  have sub : last ≤ top := (Nat.le_succ last).trans spare
  intro j hj
  have idx := hj.trans sub
  have info := data j idx
  have scale := gp_width_at (top := top) (j := j) hδg hl idx
  have keep := Γ.twoHoleGateRep_keep ηs hηs c R Z ζ r_obs p (q+(j:ℝ)/2) δg hδg j
    scale.2.1 scale.2.2
  have test := physical_double_plateau Q hD (mYb b) scale.1 hb hr hh₀ room j Ncol
    ((Nat.succ_le_succ hj).trans spare) (d j) (sg j) keep η sm cp h k hh hk oh ok
  have row := test (s j) outer info.1 read
  have doneAt := row (physicalShiftRoot (ipF := ip) G Cr) info.2 unused
  exact doneAt

private theorem gp_rung {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    (c R : Phys) {C D b r δg h₀ : ℝ} (top : ℕ) (hδg : 0 < δg)
    (Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (hb : 0 < b) (hr : 0 < r) (hh₀ : 0 < h₀)
    (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile) (Z ζ r_obs p q : ℝ)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η) (hη : ∀ y, |η y| ≤ 1)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h k : Phys) (hh : ‖h‖ < h₀/2) (hk : ‖k‖ < h₀/2) (width₀ : h₀ ≤ b/32)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    {cₛ cₜ : ℝ} (hs : |cₛ| * ‖h‖ ≤ 1) (ks : |cₜ| * ‖k‖ ≤ 1)
    {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ}
    (cuts : PhysicalRootCutoffs top t c₀ χ) (tr : t ≤ r/8)
    (ht : 0 < t) (t1 : t ≤ 1) (rb : r ≤ b/2) (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    {K L : ℕ → ℝ} (nnK : ∀ i, 0 ≤ K i) (nnL : ∀ i, 0 ≤ L i)
    {a : ℝ} (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (K₂ Ncol last : ℕ) (hK : 1 ≤ K₂) (spare : last+1 ≤ top) :
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k
    let J₂ := fun h k => conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k h
    let Cy := |2*D| * conormalJetCap K (K₂+1)
    let Cy₂ := |2*D| * conormalJetCap K (K₂+2)
    let act := fun x (p q : supported Q.Carrier (mYb b)) =>
      (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
    let S := graphShift E (mYb b) η sm cp off h
    let S' := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E (mYb b) η sm cp off k
    let T' := graphShift E (mYb b) _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let Dᵢ := driftForm E inj (mYb b) η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    let Dⱼ := driftForm E inj (mYb b) η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        (embed E (mYb b))
    ∀ s : ℕ → ConormalInteriorStep G,
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 (r/8)) (s j).χ Z ζ C act) →
    (∀ j ≤ last, PhysicalRungKernel (ipF := ip) G (J j) (J₂ h j) (J₂ k j) (J₂ (h+k) j) ζ (C+ζ^2/2)
      cₛ cₜ S S' T T' Dᵢ Dⱼ (s j).openU (s j).F₀ t K₂ Cy Cy₂) := by
  intro E inj G d sg J J₂ Cy Cy₂ act S S' T T' Dᵢ Dⱼ s data
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
    instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
      (embed E (mYb b))
  have sub : last ≤ top := (Nat.le_succ last).trans spare
  intro j hj
  have rung := physical_rung_kernel_forms Q hD F field mat ba nnK K₂ tr
    (by linarith only [rb, hr] : r/8 ≤ b/2) hb η sm cp off hη inner flat hh₀ width₀ room
    j ((Nat.succ_le_succ hj).trans spare) h k hh hk oh ok hs ks (d j) (sg j)
    (Z := Z) (ζ := ζ)
  have paid := rung (s j) (data j (hj.trans sub))
  exact paid

private theorem gp_drift {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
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
    (h k : Phys) (hh : ‖h‖ < h₀/2) (hk : ‖k‖ < h₀/2) (width₀ : h₀ ≤ b/32)
    {cₛ cₜ : ℝ} (hs : |cₛ| * ‖h‖ ≤ 1) (ks : |cₜ| * ‖k‖ ≤ 1)
    (last : ℕ) (spare : last+1 ≤ top) :
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k
    let J₂ := fun h k => conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k h
    (∀ j ≤ last,
      PhysicalDriftPayment E inj (mYb b) η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
        (J j) (J₂ k j) (J (j+1)) cₜ ζ ζmax 1 A ∧
      PhysicalDriftPayment E inj (mYb b) η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
        (J j) (J₂ h j) (J (j+1)) cₛ ζ ζmax 1 A) := by
  intro E inj d sg J J₂
  have sub : last ≤ top := (Nat.le_succ last).trans spare
  intro j hj
  have second := Γ.physical_literal_drift_payment Q (conormalAlpha_pos hD) (mYb b) ηs hηs
      c R Z ζ r_obs p q δg hδg hh₀ top hA bound j (hj.trans sub) η k
      (by linarith only [hk, hh₀]) (contDiff_shift sm k) (hasCompactSupport_shift cp k) ks hζ hζm hη
  have first := Γ.physical_literal_drift_payment Q (conormalAlpha_pos hD) (mYb b) ηs hηs
      c R Z ζ r_obs p q δg hδg hh₀ top hA bound j (hj.trans sub) η h
      (by linarith only [hh, hh₀]) (contDiff_shift sm h) (hasCompactSupport_shift cp h) hs hζ hζm hη
  exact ⟨second, first⟩

/-- Change the native radial family at a fixed conclusion. None of the
quotient columns or shifted gates depend on the choice of presentation. -/
private theorem gp_native_gate {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    {Γ : GroundCell M l hl} {hN : M.q*l^3 = n+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b D h₀ : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) (g : ℕ → Rep n)
    (d : ∀ j, FirstDerivatives (Λ.supercell l hl) (g j))
    (sg : ∀ j (π : Equiv.Perm (Fin n)) q, g j (q ∘ π) = g j q)
    (hh₀ : 0 < h₀)
    (P : (ℕ → (conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)).Mask) → Prop)
    (paid : P (fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j)
      (driftRadialPadCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2)) :
    P (fun j => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) hh₀ j) := by
  have same :
      (fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j)
        (driftRadialPadCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2) =
      (fun j => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) hh₀ j) := by
    funext j
    rfl
  exact (congrArg P same).mp paid

/-- Identify the two gate families before transporting the chart readout. -/
private theorem gp_native_radial {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    {Γ : GroundCell M l hl} {hN : M.q*l^3 = n+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b D h₀ : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) (g : ℕ → Rep n)
    (d : ∀ j, FirstDerivatives (Λ.supercell l hl) (g j))
    (sg : ∀ j (π : Equiv.Perm (Fin n)) q, g j (q ∘ π) = g j q)
    (hh₀ : 0 < h₀) :
    (fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j)
      (driftRadialPadCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2) =
    (fun j => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) hh₀ j) :=
  gp_native_gate (b := b) Q hD g d sg hh₀
    (Eq (fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j)
      (driftRadialPadCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2)) rfl

theorem physical_ground_pair {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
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
    (h k : Phys) (hh : ‖h‖ < h₀/2) (hk : ‖k‖ < h₀/2) (width₀ : h₀ ≤ b/32)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    {cₛ cₜ : ℝ} (hs : |cₛ| * ‖h‖ ≤ 1) (ks : |cₜ| * ‖k‖ ≤ 1)
    {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ}
    (cuts : PhysicalRootCutoffs top t c₀ χ) (tr : t ≤ r/8)
    (ht : 0 < t) (t1 : t ≤ 1) (rb : r ≤ b/2) (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    {K L : ℕ → ℝ} (nnK : ∀ i, 0 ≤ K i) (nnL : ∀ i, 0 ≤ L i)
    (charts : HasPhysicalConormalCharts Q b r D hD K L)
    {a : ℝ} (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (K₂ Ncol last : ℕ) (hK : 1 ≤ K₂) (spare : last+1 ≤ top)
    {Zmax κmax cS A₀ : ℝ} (hZ : Z ≤ Zmax) (hκ : C+ζ^2/2 ≤ κmax)
    (hA₀ : 0 ≤ A₀)
    (cut : ∀ j ≤ top, ∀ y, |rootRadialCut h₀ j y| ≤ A₀ * |rootRadialCut h₀ (j+1) y|)
    (partialCut : ∀ j ≤ top, ∀ i y, |cutoffPartial (rootRadialCut h₀ j) i y| ≤ A₀ * |rootRadialCut h₀ (j+1) y|) :
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let g := fun k : ℕ => Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k
    let J₂ := fun h k => conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k h
    let C₁ := (2*D)*(2*conormalJetCap K K₂ + conormalJetCap L K₂)
    let C₂ := (2*D)*conormalJetCap L K₂
    let Cy := |2*D| * conormalJetCap K (K₂+1)
    let Cy₂ := |2*D| * conormalJetCap K (K₂+2)
    let B := max ((A₀*cS)^2) (A₀^2)
    let act := fun x (p q : supported Q.Carrier (mYb b)) =>
      (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
    let S := graphShift E (mYb b) η sm cp off h
    let S' := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E (mYb b) η sm cp off k
    let T' := graphShift E (mYb b) _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let Dᵢ := driftForm E inj (mYb b) η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    let Dⱼ := driftForm E inj (mYb b) η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        (embed E (mYb b))
    (∀ j ≤ top, ∀ z, (∑ i, ∑ k, ((d j).d i k z)^2) ≤ cS^2 * (g (j+1) z)^2) →
    ∀ (Cr : PhysicalChartColumns (ipF := ip) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G)
      (outer : ConormalInteriorStep G),
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 (r/8)) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := ip) G Cr)) →
      outer.PhysicalReadout (conormalFixedGate Q hD (mYb b) hb Ncol)
        (ball 0 (conormalFixedRadius r Ncol)) (conormalFixedXCut r Ncol) Z ζ C act →
      outer.Row (physicalShiftRoot (ipF := ip) G Cr) →
      let Ci := physicalCutQuotient E inj (mYb b) η sm cp off h Cr cₛ
      let Cj := physicalCutQuotient E inj (mYb b) η sm cp off k Cr cₜ
      let Cij := physicalCutQuotient E inj (mYb b) η sm cp off k Ci cₜ
      PhysicalPairPad (ipF := ip) G Cr Ci Cj Cij J (J₂ h) (J₂ k) (J₂ (h+k)) χ s
        S S' T T' Dᵢ Dⱼ cₛ cₜ Z ζ K₂ last Zmax ζmax κmax C₁ C₂ Cy Cy₂ A (r/8) t B c₀ := by
  intro E inj G g d sg J J₂ C₁ C₂ Cy Cy₂ B act S S' T T' Dᵢ Dⱼ
  intro dsum Cr s outer data read unused
  have sub : last ≤ top := (Nat.le_succ last).trans spare
  have tb : t ≤ b := by linarith only [tr, rb, hb]
  have hCy : 0 ≤ Cy := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => nnK i)
  let ρ := driftRadialPadCut h₀
  let sρ := fun j => (radial_pad_smooth hh₀ j).1
  let cρ := fun j => (radial_pad_smooth hh₀ j).2
  let Jraw : ℕ → G.Mask := fun j =>
    conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (ρ j) (sρ j) (cρ j)
  have same : Jraw = J := gp_native_radial (n := M.q*l^3-2) (b := b) Q hD g d sg hh₀
  let readAt (j : ℕ) (mask : G.Mask) : Prop :=
    (s j).PhysicalReadout mask (ball 0 (r/8)) (s j).χ Z ζ C act
  have rawData (j : ℕ) (hj : j ≤ last) : readAt j (Jraw j) :=
    (congrArg (readAt j) (congrFun same j).symm).mp ((data j (hj.trans sub)).1)
  have native := physical_native_pair (n := M.q*l^3-2) (b := b) (r := r/8) Q hD
    (charts.shrink (by linarith only [hr] : r/8 ≤ r))
    (Ncol := Ncol) (depth := top) (top := last) K₂ hK Cr
    g d sg ρ sρ cρ (B := B) (cS := cS) hZ hζm hκ cuts sub ht tr tb t1 hA₀
    (le_max_left _ _) (le_max_right _ _) (fun j hj => dsum j (hj.trans sub))
    (fun j _ => Γ.gate_pad_abs_le ηs hηs c R Z ζ r_obs p q δg hδg j)
    (fun j hj => cut j (hj.trans sub)) (fun j hj => partialCut j (hj.trans sub))
    s rawData nnK nnL (Cy := Cy) (Cy₂ := Cy₂) (Dcut := A) hCy (J₂ h) (J₂ k) (J₂ (h+k))
    η sm cp off h k oh ok cₛ cₜ
  have zeroAt := gp_plateau Γ c R top hδg Q hD hb hr hh₀ room ηs hηs Z ζ r_obs p q
    η sm cp hη h k hh hk width₀ oh ok K₂ Ncol last hK spare Cr s outer data read unused
  have kernelAt := gp_rung Γ c R top hδg Q hD hb hr hh₀ room ηs hηs Z ζ r_obs p q
    η sm cp hη off flat h k hh hk width₀ oh ok hs ks cuts tr ht t1 rb inner nnK nnL
    F field mat ba K₂ Ncol last hK spare s (fun j hj => (data j hj).1)
  have driftAt := gp_drift Γ c R top hδg Q hD hb hr hh₀ room ηs hηs Z ζ r_obs p q
    hζ hζm hA bound η sm cp hη h k hh hk width₀ hs ks last spare
  have atKernel := native zeroAt
  have radialMatch (j : ℕ) :
      conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (ρ j) (sρ j) (cρ j) = J j :=
    congrFun same j
  simp only [radialMatch] at atKernel
  have atDrift := atKernel kernelAt
  exact atDrift (fun j hj => ⟨(driftAt j hj).1, (driftAt j hj).2⟩)

end ThermalCrystals.Ground.GroundCell
