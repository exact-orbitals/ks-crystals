import ThermalCrystals.Ground.TwoHoleTailPhysicalNativeOrders
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairPad
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftPaid
import ThermalCrystals.Ground.TwoHoleTailPhysicalNativeShift

set_option linter.unusedSectionVars false

/-! Use both native cut shifts on the supported graph before
selecting a mixed coefficient. The x charts and costs depend only
on the root data, independently of the two displacements. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalChartColumns ConormalInteriorStep

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section

open private shiftColumns shift_chart_separable from ThermalCrystals.Ground.TwoHoleTailPhysicalCutQuotient

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace (Lp K 2 μ)]

variable {G : AngularChartDomain F Q (Lp K 2 μ) 3} {Ncol K₂ top m : ℕ}
    {Z ζ C Zmax ζmax κmax C₁ C₂ Cy r t B c : ℝ}

/-- Install separability on the abstract chart and take both quotients there.
The three results use the column constructor underlying physicalCutQuotient. -/
private theorem native_pair_of_steps (Cr : ConormalChartColumns G.kinetic Ncol)
    (hZ : Z ≤ Zmax) (hζ : ζ ≤ ζmax) (hκ : C+ζ^2/2 ≤ κmax)
    (norming : ∀ f : F, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i : Fin 3, ‖(G.dy i f : Lp K 2 μ)‖^2)
    (J : ℕ → G.Mask) (vel : ∀ j, (J j).Velocity) (Jh Jk Jhk : ℕ → G.Mask)
    (A : ∀ j, (J j).ChartForm (ball 0 r) K₂ m 0 C₁ C₂)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hK₂ : 1 ≤ K₂) (hCy : 0 ≤ Cy)
    {χ : ℕ → ℝ → ℝ} {depth : ℕ} (cuts : PhysicalRootCutoffs depth t c χ) (room : top ≤ depth)
    (ht : 0 < t) (tr : t ≤ r) (small : t ≤ 1)
    (s : ℕ → ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G) (act : Phys → Q → Q → ℂ)
    (data : ∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act)
    (radial : ∀ j ≤ top, (vel j).row = radialVelocity 0)
    (Dᵢ Dⱼ : F →L⋆[ℂ] F →L[ℂ] ℂ) (c₁ c₂ : ℝ) {Cy₂ Dcut : ℝ}
    (S S' T T' : F →L[ℂ] F) (L M : (Lp K 2 μ) →L[ℂ] (Lp K 2 μ))
    (hS : ∀ w, G.kinetic (S w) = L (G.kinetic w)) (hT : ∀ w, G.kinetic (T w) = M (G.kinetic w))
    (adjS : ∀ a w, ⟪G.kinetic a, G.kinetic (S w)⟫_ℂ = ⟪G.kinetic (S' a), G.kinetic w⟫_ℂ)
    (adjT : ∀ a w, ⟪G.kinetic a, G.kinetic (T w)⟫_ℂ = ⟪G.kinetic (T' a), G.kinetic w⟫_ℂ)
    (zero : ∀ j ≤ top, ∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ (s j).U →
      let a := (s j).J.full ((s j).J.full f)
      let src := (s j).physicalTestRow (Cr.column []) ψ
      src a = 0 ∧ src (S' a) = 0 ∧ src (T' a) = 0 ∧ src (S' (T' a)) = 0)
    (kernel : ∀ j ≤ top, PhysicalRungKernel G (J j) (Jh j) (Jk j) (Jhk j) ζ (C+ζ^2/2)
      c₁ c₂ S S' T T' Dᵢ Dⱼ (s j).openU (s j).F₀ t K₂ Cy Cy₂)
    (drifts : ∀ j ≤ top,
      DriftPayment (Lp K 2 μ) (((c₂:ℂ)*ζ) • Dⱼ) (J j).full (Jk j).full
        ((J (j+1)).value.comp G.kinetic) ζmax 1 Dcut ∧
      DriftPayment (Lp K 2 μ) (((c₁:ℂ)*ζ) • Dᵢ) (J j).full (Jh j).full
        ((J (j+1)).value.comp G.kinetic) ζmax 1 Dcut)
    (same : ∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, ∀ f v,
      (s j).F₀.val x f v = (A j).action x (G.spectator f) (G.spectator v))
    (form : ∀ j ≤ top, ∀ f : Q, (∑ i : Fin m, ‖((A j).derivative i f : Lp K 2 μ)‖^2) ≤
      B * ‖(J (j+1)).value (G.embed f)‖^2)
    (der : ∀ j ≤ top, ∀ (i : Fin 3) (h : Lp K 2 μ), ‖(J j).derivative i h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (val : ∀ j ≤ top, ∀ h : Lp K 2 μ, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2) :
    let Ci := shiftColumns G Cr c₁ S L hS
    let Cj := shiftColumns G Cr c₂ T M hT
    let Cij := shiftColumns G Ci c₂ T M hT
    PhysicalPairPad G Cr Ci Cj Cij J Jh Jk Jhk χ s S S' T T' Dᵢ Dⱼ
      c₁ c₂ Z ζ K₂ top Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut r t B c := by
  letI : TopologicalSpace.SeparableSpace F := shift_chart_separable G
  have agree (j : ℕ) (hj : j ≤ top) (x : Phys) (hx : x ∈ ball (0:Phys) t) :
      (s j).F₀.val x = (A j).full x := by
    ext f v
    exact same j hj x hx f v
  exact physical_pair_pad (G := G) (ipF := ipF) Cr hZ hζ hκ norming J vel Jh Jk Jhk A
    h₁ h₂ hK₂ hCy cuts room ht tr small s act data radial agree form der val
    Dᵢ Dⱼ c₁ c₂ S S' T T' L M hS hT adjS adjT zero kernel drifts

/-- Read the graph form with the very same chart instances as the paid row.
Only the action on the spectator space is read after specialization. -/
private theorem native_pair_apply_readout {b : ℝ} (J : ℕ → G.Mask)
    (A : ∀ j, (J j).ChartForm (ball 0 r) K₂ m 0 C₁ C₂)
    (s : ℕ → ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G) (act : Phys → Q → Q → ℂ)
    (data : ∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act)
    (tr : t ≤ r) (tb : t ≤ b) ⦃R : Prop⦄
    (paid : (∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, ∀ f v,
      (s j).F₀.val x f v = (A j).action x (G.spectator f) (G.spectator v)) → R)
    (read : ∀ j ≤ top, ∀ x : Phys, ‖x‖ < b → ∀ p q : Q, (A j).action x p q = act x p q) : R := by
  apply paid
  intro j hj x hx f v
  have hu : x ∈ (s j).U := by
    rw [(data j hj).region]
    exact ball_subset_ball tr hx
  exact ((data j hj).action x hu f v).trans
    (read j hj x ((mem_ball_zero_iff.mp hx).trans_le tb) (G.spectator f) (G.spectator v)).symm

end

private theorem native_mask_action {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    {Γ : GroundCell M l hl} {hN : M.q*l^3 = n+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b r D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) {K L : ℕ → ℝ} (charts : HasPhysicalConormalCharts Q b r D hD K L)
    (K₂ : ℕ) {g : Rep n} (d : FirstDerivatives (Λ.supercell l hl) g)
    (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (ρ : Phys → ℝ) (sm : ContDiff ℝ ∞ ρ) (cp : HasCompactSupport ρ)
    {Z ζ t : ℝ} (tr : t ≤ r) (tb : t ≤ b) :
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let J : G.Mask := conormalGate Q (conormalAlpha_pos hD) (mYb b) d sg ρ sm cp
    let vel : J.Velocity := conormalVelocity Q (conormalAlpha_pos hD) (mYb b) d sg ρ sm cp
    let A : J.ChartForm (ball 0 r) K₂ (n*3) 0
        ((2*D)*(2*conormalJetCap K K₂ + conormalJetCap L K₂)) ((2*D)*conormalJetCap L K₂) :=
      (charts K₂ (mYb b) subset_rfl d sg ρ sm cp).choose
    let project : ↥(graph (embed E (mYb b))) →L[ℂ] ↥(supported Q.Carrier (mYb b)) := G.spectator
    ∀ s : ConormalInteriorStep G, s.PhysicalReadout J (ball 0 r) s.χ Z ζ C
      (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)) →
    s.J = J ∧ vel.row = radialVelocity (K := ColumnSpace' (Λ.supercell l hl) n) 0 ∧
      ∀ x ∈ ball (0:Phys) t, ∀ f v, s.F₀.val x f v = A.action x (project f) (project v) := by
  intro E G J vel A project s data
  refine ⟨data.mask, rfl, ?_⟩
  intro x hx f v
  have hu : x ∈ s.U := by rw [data.region]; exact ball_subset_ball tr hx
  have read := (charts K₂ (mYb b) subset_rfl d sg ρ sm cp).choose_spec.1
  exact (data.action x hu f v).trans
    (read x ((mem_ball_zero_iff.mp hx).trans_le tb) (project f) (project v)).symm

/-- Transport the second shift on both inputs with one equality of functions. -/
private theorem native_pair_transport {X : Type*} (pad : X → X → X → Prop) (root : X)
    {u v u' v' : X → X} (hu : u = u') (hv : v = v') :
    pad (u root) (v root) (v (u root)) → pad (u' root) (v' root) (v' (u' root)) := by
  subst u' v'
  exact id

/-- Compare the two pad propositions before applying any of the cost proofs. -/
private theorem native_pair_reindex {A B C P P' R : Prop}
    (row : A → B → C → P) (move : P' → R) (same : P = P') : A → B → C → R :=
  fun form der val => move (same.mp (row form der val))

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b r D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) {K L : ℕ → ℝ} (charts : HasPhysicalConormalCharts Q b r D hD K L)

local notation "Groot" => (conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b))

include charts in
set_option maxHeartbeats 800000 in
theorem physical_native_pair {Ncol top depth : ℕ} (K₂ : ℕ) (hk : 1 ≤ K₂)
    (Cr : PhysicalChartColumns (ipF := (physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b)))
      (Groot).kinetic Ncol)
    (g : ℕ → Rep n) (d : ∀ j, FirstDerivatives (Λ.supercell l hl) (g j))
    (sg : ∀ j (π : Equiv.Perm (Fin n)) q, g j (q ∘ π) = g j q)
    (ρ : ℕ → Phys → ℝ) (sρ : ∀ j, ContDiff ℝ ∞ (ρ j)) (cρ : ∀ j, HasCompactSupport (ρ j))
    {Z ζ Zmax ζmax κmax t c A cS B : ℝ}
    (hZ : Z ≤ Zmax) (hζ : ζ ≤ ζmax) (hκ : C+ζ^2/2 ≤ κmax)
    {χ : ℕ → ℝ → ℝ} (cuts : PhysicalRootCutoffs depth t c χ) (room : top ≤ depth) (ht : 0 < t)
    (tr : t ≤ r) (tb : t ≤ b) (small : t ≤ 1) (hA : 0 ≤ A)
    (hdc : (A*cS)^2 ≤ B) (hbb : A^2 ≤ B)
    (dsum : ∀ j ≤ top, ∀ q, (∑ i, ∑ k, ((d j).d i k q)^2) ≤ cS^2 * (g (j+1) q)^2)
    (dval : ∀ j ≤ top, ∀ q, |g j q| ≤ 1 * |g (j+1) q|)
    (cut : ∀ j ≤ top, ∀ y, |ρ j y| ≤ A * |ρ (j+1) y|)
    (partialCut : ∀ j ≤ top, ∀ i y, |cutoffPartial (ρ j) i y| ≤ A * |ρ (j+1) y|)
    (s : ℕ → ConormalInteriorStep Groot)
    (data : ∀ j ≤ top, (s j).PhysicalReadout
      (conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (ρ j) (sρ j) (cρ j))
      (ball 0 r) (s j).χ Z ζ C
      (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)))
    (nnK : ∀ i, 0 ≤ K i) (nnL : ∀ i, 0 ≤ L i) {Cy Cy₂ Dcut : ℝ} (hCy : 0 ≤ Cy)
    (Jh Jk Jhk : ℕ → (Groot).Mask)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (h k : Phys)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    (cₛ cₜ : ℝ) :
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let J := fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (ρ j) (sρ j) (cρ j)
    let vel := fun j => conormalVelocity Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (ρ j) (sρ j) (cρ j)
    let C₁ := (2*D)*(2*conormalJetCap K K₂ + conormalJetCap L K₂)
    let C₂ := (2*D)*conormalJetCap L K₂
    let S := graphShift E (mYb b) η sm cp off h
    let S' := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E (mYb b) η sm cp off k
    let T' := graphShift E (mYb b) _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let Dᵢ := driftForm E inj (mYb b) η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    let Dⱼ := driftForm E inj (mYb b) η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) n)
        (embed E (mYb b))
    (∀ j ≤ top, ∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ (s j).U →
      let a := (s j).J.full ((s j).J.full f)
      let src := (s j).physicalTestRow (physicalShiftRoot (ipF := ip) Groot Cr) ψ
      src a = 0 ∧ src (S' a) = 0 ∧ src (T' a) = 0 ∧ src (S' (T' a)) = 0) →
    (∀ j ≤ top, PhysicalRungKernel (ipF := ip) Groot (J j) (Jh j) (Jk j) (Jhk j) ζ (C+ζ^2/2)
      cₛ cₜ S S' T T' Dᵢ Dⱼ (s j).openU (s j).F₀ t K₂ Cy Cy₂) →
    (∀ j ≤ top,
      PhysicalDriftPayment E inj (mYb b) η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
        (J j) (Jk j) (J (j+1)) cₜ ζ ζmax 1 Dcut ∧
      PhysicalDriftPayment E inj (mYb b) η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
        (J j) (Jh j) (J (j+1)) cₛ ζ ζmax 1 Dcut) →
    let Ci := physicalCutQuotient E inj (mYb b) η sm cp off h Cr cₛ
    let Cj := physicalCutQuotient E inj (mYb b) η sm cp off k Cr cₜ
    let Cij := physicalCutQuotient E inj (mYb b) η sm cp off k Ci cₜ
    PhysicalPairPad (ipF := ip) Groot Cr Ci Cj Cij J Jh Jk Jhk χ s S S' T T' Dᵢ Dⱼ
      cₛ cₜ Z ζ K₂ top Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut r t B c := by
  intro E inj J vel C₁ C₂ S S' T T' Dᵢ Dⱼ zero kernel drifts Ci Cj Cij
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
  let Col := PhysicalChartColumns (ipF := ip) (Groot).kinetic Ncol
  let pad := fun (U V W : Col) =>
    PhysicalPairPad (ipF := ip) Groot Cr U V W J Jh Jk Jhk χ s S S' T T' Dᵢ Dⱼ
      cₛ cₜ Z ζ K₂ top Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut r t B c
  have step := physical_native_shift_columns Q hD Ncol η sm cp off
  have move := native_pair_transport (X := Col) pad Cr (step h cₛ) (step k cₜ)
  change pad Ci Cj Cij
  have atMask (j : ℕ) (hj : j ≤ top) :=
    native_mask_action Q hD charts K₂ (d j) (sg j) (ρ j) (sρ j) (cρ j)
      (Z := Z) (ζ := ζ) tr tb (s j) (data j hj)
  let ch := fun j => charts K₂ (mYb b) subset_rfl (d j) (sg j) (ρ j) (sρ j) (cρ j)
  have norming := supportedChart_norming E inj (mYb b)
  have hK : 0 ≤ conormalJetCap K K₂ := Finset.sum_nonneg fun i _ => nnK i
  have hL : 0 ≤ conormalJetCap L K₂ := Finset.sum_nonneg fun i _ => nnL i
  have hα := (conormalAlpha_pos hD).le
  let symbol : ∀ j, (J j).ChartForm (ball 0 r) K₂ (n*3) 0 C₁ C₂ :=
    fun j => (ch j).choose
  let action : Phys → ↥(supported Q.Carrier (mYb b)) → ↥(supported Q.Carrier (mYb b)) → ℂ :=
    fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
  let H := Lp (ColumnSpace' (Λ.supercell l hl) n) 2 (volume : Measure Phys)
  let Lh : H →L[ℂ] H := cutShift (B := ColumnSpace' (Λ.supercell l hl) n) _ (cutMul η sm cp) h
  let Lk : H →L[ℂ] H := cutShift (B := ColumnSpace' (Λ.supercell l hl) n) _ (cutMul η sm cp) k
  -- Fix the chart and column parameters before supplying either shift.
  have start := native_pair_of_steps
    (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
    (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) n)
    (G := Groot) (Ncol := Ncol) (K₂ := K₂) (top := top) (m := n*3)
    (Z := Z) (ζ := ζ) (C := C) (Zmax := Zmax) (ζmax := ζmax) (κmax := κmax)
    (C₁ := C₁) (C₂ := C₂) (Cy := Cy) (r := r) (t := t) (B := B) (c := c)
    Cr hZ hζ hκ norming
  have chart := start J vel Jh Jk Jhk symbol
    (mul_nonneg hα (add_nonneg (mul_nonneg zero_le_two hK) hL)) (mul_nonneg hα hL)
    hk hCy cuts room ht tr small s action
  have axes := chart data (fun j hj => (atMask j hj).2.1) Dᵢ Dⱼ cₛ cₜ
    (Cy₂ := Cy₂) (Dcut := Dcut) S S' T T' Lh Lk
  have images := axes (graphShift_kinetic E (mYb b) η sm cp off h inj)
    (graphShift_kinetic E (mYb b) η sm cp off k inj)
  have tests := images
    (kinetic_inner_graphShift E inj (mYb b) η sm cp off h (contDiff_shift sm h)
      (hasCompactSupport_shift cp h) oh)
    (kinetic_inner_graphShift E inj (mYb b) η sm cp off k (contDiff_shift sm k)
      (hasCompactSupport_shift cp k) ok)
  -- Transport the completed row to the three literal quotient columns.
  have build :
      (∀ j ≤ top, ∀ f : ↥(supported Q.Carrier (mYb b)),
        (∑ i : Fin (n*3), ‖((symbol j).derivative i f : H)‖^2) ≤
          B * ‖(J (j+1)).value ((Groot).embed f)‖^2) →
      (∀ j ≤ top, ∀ (i : Fin 3) (v : H), ‖(J j).derivative i v‖^2 ≤ B * ‖(J (j+1)).value v‖^2) →
      (∀ j ≤ top, ∀ v : H, ‖(J j).value v‖^2 ≤ B * ‖(J (j+1)).value v‖^2) →
      pad Ci Cj Cij := by
    have rows := tests zero kernel
    have paid := rows drifts
    have useReadout := native_pair_apply_readout
      (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
      (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) n)
      (G := Groot) (K₂ := K₂) (top := top) (m := n*3)
      (Z := Z) (ζ := ζ) (C := C) (C₁ := C₁) (C₂ := C₂) (r := r) (t := t) (b := b)
      J symbol s action data tr tb
    have fromChart := useReadout paid
    have agreed := fromChart (fun j _ => (ch j).choose_spec.1)
    have transport := native_pair_reindex agreed move
    have aligned := transport rfl
    intro form der val
    have formed := aligned form
    have differentiated := formed der
    have valued := differentiated val
    exact valued
  refine build ?_ ?_ ?_
  · intro j hj f
    exact (physical_order_action_dom Q hD charts K₂ (d j) (sg j) (d (j+1)) (sg (j+1))
      (sρ j) (cρ j) (sρ (j+1)) (cρ (j+1)) (dsum j hj) (cut j hj) f).trans
      (mul_le_mul_of_nonneg_right hdc (sq_nonneg _))
  · intro j hj i v
    exact (conormalGate_derivative_dom Q (conormalAlpha_pos hD) (mYb b)
      (d j) (sg j) (d (j+1)) (sg (j+1)) (sρ j) (cρ j) (sρ (j+1)) (cρ (j+1))
      hA (dval j hj) (partialCut j hj) i v).trans
      (mul_le_mul_of_nonneg_right (by rw [mul_one]; exact hbb) (sq_nonneg _))
  · intro j hj v
    exact (conormalGate_value_dom Q (conormalAlpha_pos hD) (mYb b)
      (d j) (sg j) (d (j+1)) (sg (j+1)) (sρ j) (cρ j) (sρ (j+1)) (cρ (j+1))
      hA (dval j hj) (cut j hj) v).trans
      (mul_le_mul_of_nonneg_right (by rw [mul_one]; exact hbb) (sq_nonneg _))

end ThermalCrystals.Ground.GroundCell
