import ThermalCrystals.Ground.TwoHoleTailPhysicalNativeYData
import ThermalCrystals.Ground.TwoHoleTailPhysicalKernelRung
import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundPaid

/-! Literal first-y quotient data from the two retained ground rows.
The extra x rungs remain available for the base and source payments. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep ConormalChartColumns

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- A single physical kernel estimate, with the normed structure of
the coefficient itself. Neither field requires a graph inner product. -/
private structure GroundYKernel {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set Phys} (Gy : ConormalChartForm F U) (J J₂ : F →L[ℂ] F)
    (t : ℝ) (K₂ : ℕ) (Cy : ℝ) : Prop where
  jet : ∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f w,
    ‖iteratedFDeriv ℝ i (fun y => Gy.val y f w) x‖ ≤ Cy * ‖f‖ * ‖w‖
  mask : ∀ x ∈ ball (0:Phys) t, ∀ f w, Gy.val x (J (J f)) w = Gy.val x (J f) (J₂ w)

section

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b a D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D)

local notation "L" => Λ.supercell l hl
local notation "G₀" => (conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b))
local notation "E₀" => (conormalEvaluation Q (2*D))

/-- Package the two conclusions at the producer's own gate, before
introducing the column family, row payments or the choice of cell width. -/
private theorem ground_y_kernel_rung {K : ℕ → ℝ}
    (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a) (nn : ∀ i, 0 ≤ K i)
    (K₂ : ℕ) {r t : ℝ} (tr : t ≤ r) (rb : r ≤ b/2) (hb : 0 < b)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (hη : ∀ y, |η y| ≤ 1)
    (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    (h : Phys) (margin : 31*b/32 + ‖h‖ ≤ b)
    (off' : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) {cₛ : ℝ} (scale : |cₛ| * ‖h‖ ≤ 1)
    {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (s : ConormalInteriorStep G₀)
    {Z ζ : ℝ} :
    let J := conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) d sg hh₀ j
    let J₂ := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) d sg hh₀ j h
    let S := graphShift E₀ (mYb b) η sm cp off h
    let T := graphShift E₀ (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) off' (-h)
    let Gy := yQuotientChartForm s.openU s.F₀ cₛ S T
    s.PhysicalReadout J (ball 0 r) s.χ Z ζ C
      (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)) →
    GroundYKernel (F := ↥(graph (embed E₀ (mYb b)))) Gy J.full J₂.full
      t K₂ (|2*D| * conormalJetCap K (K₂+1)) := by
  intro J J₂ S T Gy data
  have raw := physical_kernel_rung Q hD F field mat ba nn K₂ tr rb hb
    η sm cp off hη inner h margin off' scale d sg hh₀ j s data
  exact ⟨raw.1, raw.2⟩

end

section

variable {A K : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : A →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

local notation "Gₛ" => (supportedChart E inj mY)
local notation "ipₛ" => (physicalGraphIP E mY)

/-- Split the two kernel conclusions on the supported graph itself.
The projected form in the kernel premise uses the same graph operations
as the native kernel theorem. Only the paid chart uses the explicit
Hilbert instance on that graph. -/
private theorem ground_y_apply_kernel
    {Ncol K₂ last : ℕ} {Z ζ κ Zmax ζmax κmax C₁ C₂ Cy Md r t B c : ℝ}
    {Cr Cq : PhysicalChartColumns (ipF := ipₛ) (Gₛ).kinetic Ncol}
    {J J₂ : ℕ → (Gₛ).Mask} {vel : ∀ j, (J j).Velocity} {χ : ℕ → ℝ → ℝ}
    (s : ℕ → ConormalInteriorStep Gₛ) (cₛ : ℝ)
    (S T : ↥(graph (embed E mY)) →L[ℂ] ↥(graph (embed E mY))) :
    let Gy := fun j => yQuotientChartForm (s j).openU (s j).F₀ cₛ S T
    PhysicalYPadClaim (F := ↥(graph (embed E mY))) (ipF := ipₛ)
      (Q := ↥(supported A mY)) (K := K)
      Gₛ Cr Cq J vel J₂ χ s Gy K₂ last Z ζ κ Zmax ζmax κmax C₁ C₂ Cy Md r t B c →
    (∀ j ≤ last, GroundYKernel (F := ↥(graph (embed E mY)))
      (Gy j) (J j).full (J₂ j).full t K₂ Cy) →
    (∀ j ≤ last, PhysicalPaidRung (F := ↥(graph (embed E mY))) (ipF := ipₛ)
      (Q := ↥(supported A mY)) (K := K) (G := Gₛ)
      (s j) Cr Cq (J j) (vel j) (Gy j) (J₂ j).full (J (j+1)) (χ j) Z ζ κ Md) →
    PhysicalYPadReadout (F := ↥(graph (embed E mY))) (ipF := ipₛ)
      (Q := ↥(supported A mY)) (K := K)
      Gₛ Cr Cq J J₂ χ K₂ last Zmax ζmax κmax C₁ C₂ Cy Md r B c := by
  intro Gy pad kernel paid
  exact pad (fun j hj => (kernel j hj).jet) (fun j hj => (kernel j hj).mask) paid

/-- Both retained row equations are taken at the same empty column.
Expose the two root projections before specializing the payment rule. -/
private theorem ground_y_pay_rows {Ncol : ℕ}
    (Cr : PhysicalChartColumns (ipF := ipₛ) (Gₛ).kinetic Ncol)
    (s outer : ConormalInteriorStep Gₛ) {D O : Prop}
    (data : D ∧ s.Row (physicalShiftRoot (F := ↥(graph (embed E mY))) (ipF := ipₛ)
      (A := ↥(supported A mY)) (H := Lp K 2 (volume : Measure Phys)) Gₛ Cr))
    (read : O)
    (unused : outer.Row (physicalShiftRoot (F := ↥(graph (embed E mY))) (ipF := ipₛ)
      (A := ↥(supported A mY)) (H := Lp K 2 (volume : Measure Phys)) Gₛ Cr))
    ⦃P : Prop⦄
    (pay : D → s.Row (physicalShiftRoot (F := ↥(graph (embed E mY))) (ipF := ipₛ)
      (A := ↥(supported A mY)) (H := Lp K 2 (volume : Measure Phys)) Gₛ Cr) →
      O → outer.Row (physicalShiftRoot (F := ↥(graph (embed E mY))) (ipF := ipₛ)
        (A := ↥(supported A mY)) (H := Lp K 2 (volume : Measure Phys)) Gₛ Cr) → P) :
    P :=
  pay data.1 data.2 read unused

end

theorem physical_ground_y_data {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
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
    (ht : 0 < t) (t1 : t ≤ 1) (rb : r ≤ b/2) (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    (margin : 31*b/32 + ‖h‖ ≤ b)
    {K L : ℕ → ℝ} (nnK : ∀ i, 0 ≤ K i) (nnL : ∀ i, 0 ≤ L i)
    (charts : HasPhysicalConormalCharts Q b r D hD K L)
    {a : ℝ} (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (K₂ Ncol last : ℕ) (hk : 1 ≤ K₂) (spare : last+1 ≤ top)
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
    let J₂ := fun k => conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k h
    let C₁ := (2*D)*(2*conormalJetCap K K₂ + conormalJetCap L K₂)
    let C₂ := (2*D)*conormalJetCap L K₂
    let Cy := |2*D| * conormalJetCap K (K₂+1)
    let Md := physicalDriftCost ζmax 1 A
    let B := max ((A₀*cS)^2) (A₀^2)
    let act := fun x (p q : supported Q.Carrier (mYb b)) =>
      (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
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
      let Cq := physicalCutQuotient E inj (mYb b) η sm cp off h Cr cₛ
      PhysicalYPadReadout (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        G Cr Cq J J₂ χ K₂ last Zmax ζmax κmax C₁ C₂ Cy Md (r/8) B c₀ := by
  intro E inj G g d sg J J₂ C₁ C₂ Cy Md B act dsum Cr s outer data read unused Cq
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
  have sub : last ≤ top := (Nat.le_succ last).trans spare
  have tb : t ≤ b := by linarith only [tr, rb, hb]
  have hCy : 0 ≤ Cy := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => nnK i)
  let S := graphShift E (mYb b) η sm cp off h
  let T := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) off' (-h)
  let Gy := fun j => yQuotientChartForm (s j).openU (s j).F₀ cₛ S T
  let vel := fun j => conormalVelocity Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j)
    (driftRadialPadCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
  have atColumn := physical_native_y_data Q hD (charts.shrink (by linarith only [hr] : r/8 ≤ r))
    (top := last) (depth := top) K₂ hk Cr Cq
  have atStep := atColumn g d sg (driftRadialPadCut h₀)
    (fun j => (radial_pad_smooth hh₀ j).1) (fun j => (radial_pad_smooth hh₀ j).2)
    (B := B) (cS := cS) hZ hζm hκ cuts sub ht tr tb t1 hA₀
    (le_max_left _ _) (le_max_right _ _) (fun j hj => dsum j (hj.trans sub))
    (fun j _ => Γ.gate_pad_abs_le ηs hηs c R Z ζ r_obs p q δg hδg j)
    (fun j hj => cut j (hj.trans sub)) (fun j hj => partialCut j (hj.trans sub)) s
  have nativePad := atStep (fun j hj => (data j (hj.trans sub)).1) nnK nnL (Md := Md) hCy J₂ Gy
  have padClaim : PhysicalYPadClaim (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
      (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
      G Cr Cq J vel J₂ χ s Gy K₂ last Z ζ (C+ζ^2/2) Zmax ζmax κmax C₁ C₂ Cy Md (r/8) t B c₀ :=
    nativePad
  have kernel (j : ℕ) (hj : j ≤ last) :=
    ground_y_kernel_rung Q hD F field mat ba nnK K₂ tr (by linarith only [rb, hr] : r/8 ≤ b/2) hb
      η sm cp off hη inner h margin off' hch (d j) (sg j) hh₀ j (s j) (data j (hj.trans sub)).1
  have useKernel := ground_y_apply_kernel (A := Q.Carrier) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
    E inj (mYb b) (Ncol := Ncol) (K₂ := K₂) (last := last)
    (Cr := Cr) (Cq := Cq) (J := J) (J₂ := J₂) (vel := vel) (χ := χ)
    (Z := Z) (ζ := ζ) (κ := C+ζ^2/2) (Zmax := Zmax) (ζmax := ζmax) (κmax := κmax)
    (C₁ := C₁) (C₂ := C₂) (Cy := Cy) (Md := Md) (r := r/8) (t := t) (B := B) (c := c₀)
    s cₛ S T
  have accept := useKernel padClaim
  have moved := accept kernel
  have price := physical_ground_paid_rung Γ c R top hδg Q hD hb hr hh₀ room ηs hηs Z ζ r_obs p q
    hζ hζm hA bound η sm cp hη off flat h small off' hch cuts tr
  have paid : ∀ j ≤ last, PhysicalPaidRung (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
      (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
      (G := G) (s j) Cr Cq (J j) (vel j) (Gy j) (J₂ j).full (J (j+1)) (χ j)
      Z ζ (C+ζ^2/2) Md := by
    intro j hj
    have atRung := price j Ncol ((Nat.succ_le_succ hj).trans spare)
    have atRoot := atRung Cr
    have atSteps := atRoot (s j) outer
    have atAction := atSteps act
    have supply := ground_y_pay_rows (A := Q.Carrier) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
      E inj (mYb b) (Ncol := Ncol) Cr (s j) outer (data j (hj.trans sub)) read unused
    have row := supply atAction
    exact row
  have result := moved paid
  have out : PhysicalYPadReadout (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
      (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
      G Cr Cq J J₂ χ K₂ last Zmax ζmax κmax C₁ C₂ Cy Md (r/8) B c₀ := result
  exact out

end ThermalCrystals.Ground.GroundCell
