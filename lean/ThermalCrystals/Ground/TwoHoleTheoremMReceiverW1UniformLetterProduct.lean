import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterGateValue
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterBottom
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterRead
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterXDrift
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate

/-! # The physical first-letter compact product at the sharp cutoff -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap GateKinetic
open private mode_gate from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S (M.q*l^(3:ℕ)-(2:ℕ))

/-- Identify the measured bottom word after the two physical masks. -/
theorem m1_uniform_mode_base {wt : TwoHoleWeightW1} (hN : 2 ≤ M.q*l^3) (μ : NeutralSmear) {ρ : ℝ}
    (hμ : GreenSmear ρ μ.profile) (c R : Phys) (Z ζ o : ℝ)
    {δ r : ℝ} (hδ : 0 < δ) (d : ℕ) (a : Fin (2*d+1))
    (g : Chart d → K) (U : List (Fin 3) → Chart d → K) :
    let J := E.twoHolePhysicalSmoothMask c R δ
    let t := wt
    let W := E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t
    let P := twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) t.exponents.1 t.exponents.2 δ 2)
    let mode := E.twoHoleLiftedMode hN c R Z ζ d a
    (fun z => J (g z)) =ᵐ[volume.restrict (ball 0 r)] (fun z => J (mode z)) →
    U [] =ᵐ[volume.restrict (ball 0 r)] (fun z =>
      E.twoHolePhysicalSmoothMask c R (2*δ) (W (mode z))) →
    (fun z => P (J (g z))) =ᵐ[volume.restrict (ball 0 r)] U [] := by
  intro J t W P mode row val
  obtain ⟨absorb,observe⟩ := mode_gate E μ hμ c R Z ζ (o+ρ) hδ t
  filter_upwards [row,val] with z e h
  exact (congrArg P e).trans ((absorb _).trans ((observe _).trans h.symm))

end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap LiftRegularity PhysicalBoundary Transport GateKinetic
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S (M.q*l^(3:ℕ)-(2:ℕ))

/-- Read each first receiver derivative with the same selected weight. -/
theorem m1_uniform_letter_dy {wt : TwoHoleWeightW1} (hN : 2 ≤ M.q*l^3)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ L r s : ℝ} (hδ : 0 < δ)
    (d : ℕ) (i : Fin (2*d+1)) (k : Fin 3)
    (ξ : Cutoff (2*d+3)) (η : Cutoff 3)
    (sx : tsupport (⇑ξ) ⊆ ball 0 (r/2)) (sy : tsupport (⇑η) ⊆ ball 0 s)
    (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑η) ⊆ ball (0 : Chart d) L)
    (B : List (Fin 3) → Chart d → K)
    (first : M1ModeLetter (ball 0 (r/2)) (ball 0 s) B [] k)
    {f : Chart d → K} (mf : MemLp f 2 volume)
    {u : Chart d → ℂ} {dy : Fin 3 → Chart d → ℂ}
    (mu : MemLp u 2 volume) (md : ∀ j, MemLp (dy j) 2 volume)
    (wy : HasMixedWeakGradientY u dy) (v : K)
    (V : Column (2*d+3) (Column 3 K))
    (rep : ∀ᵐ x ∂volume, ⇑(V x) =ᵐ[volume] fun y => η y • ξ x • B [k] (x,y))
    {φ : PartialWaveSpace d → ℝ} (ω : Cutoff 3)
    (px : ∀ x ∈ tsupport φ, ξ x = 1) (py : ∀ y ∈ tsupport (⇑ω), η y = 1) :
    let O := ball (0 : Chart d) L
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let J := E.twoHolePhysicalSmoothMask c R δ
    let t := wt
    let W := E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t
    let P := twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) t.exponents.1 t.exponents.2 δ 2)
    f =ᵐ[volume.restrict O] (fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)) →
    u =ᵐ[volume.restrict O] (fun z => inner ℂ (P (P v)) (J (mode z))) →
    B [] =ᵐ[volume.restrict O] (fun z => E.twoHolePhysicalSmoothMask c R (2*δ) (W (mode z))) →
    ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑ω) → inner ℝ (V x y) (P v) = (dy k (x,y)).re := by
  intro O mode J t W P fine scalar field
  have row : (fun z => J (f z)) =ᵐ[volume.restrict O] (fun z => J (mode z)) := by
    filter_upwards [fine] with z e
    exact (congrArg J e).trans (E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ)
      (show 2*(δ/2) ≤ δ by linarith) (mode z))
  let g := fun z => P (J (f z))
  have mg : MemLp g 2 volume := P.comp_memLp' (J.comp_memLp' mf)
  have measured : g =ᵐ[volume.restrict O] B [] :=
    E.m1_uniform_mode_base (wt := wt) hN μ hμ c R Z ζ o hδ d i f B row field
  have matchv : ∀ᵐ z ∂volume.restrict O,
      g z = B [] z ∧ @inner ℝ K InnerProductSpace.complexToReal.toInner (g z) (P v) = (u z).re := by
    filter_upwards [measured,scalar,row] with z b e h
    have gate : inner ℂ (P (P v)) (J (mode z)) = inner ℂ (P v) (P (J (mode z))) :=
      (E.m1_letter_gate_pair μ hμ c R Z ζ o hδ t v (J (mode z))).2.2
    refine ⟨b,?_⟩
    have right : u z = inner ℂ (P v) (g z) :=
      e.trans (gate.trans (congrArg (inner ℂ (P v)) (congrArg P h.symm)))
    rw [right]
    exact (real_inner_comm (P v) (g z)).trans (real_inner_eq_re_inner ℂ (P v) (g z))
  have loc := (ae_restrict_iff' (show MeasurableSet O from measurableSet_ball)).mp matchv
  rw [Measure.volume_eq_prod] at loc
  have base : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑ξ) → y ∈ tsupport (⇑η) → g (x,y) = B [] (x,y) ∧
        @inner ℝ K InnerProductSpace.complexToReal.toInner (g (x,y)) (P v) = (u (x,y)).re := by
    filter_upwards [Measure.ae_ae_of_ae_prod loc] with x hx
    filter_upwards [hx] with y hy
    exact fun ix iy => hy (sub ⟨ix,iy⟩)
  have out := m1_letter_dy_read (H := K) ξ η measurableSet_ball sx sy B k first mg mu md wy (P v)
    base V rep ω px py
  filter_upwards [out] with x hx
  filter_upwards [hx] with y hy
  exact fun ix iy => (same_real_inner (E := K) MeasureTheory.L2.innerProductSpace
    InnerProductSpace.complexToReal _ _).trans (hy ix iy)

end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GateKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S n

open private mode_gate from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate

private theorem letter_test («ω» : Cutoff 3) (k : Fin 3)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    let β := -yTestDerivative k (⇑«ω» * ψ)
    ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ tsupport (⇑«ω») := by
  intro β
  let p := yTestDerivative k (⇑«ω» * ψ)
  have cp : HasCompactSupport p :=
    (show HasCompactSupport (⇑«ω» * ψ) from hc.mul_left).fderiv_apply ℝ (yAxis k)
  have sub : tsupport β ⊆ tsupport p := by
    apply closure_mono
    intro y hy e
    exact hy (by change -(p y) = 0; rw [e,neg_zero])
  have cut : tsupport p ⊆ tsupport (⇑«ω») :=
    (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans tsupport_mul_subset_left
  exact ⟨(yTestDerivative_smooth k («ω».contDiff.mul hs)).neg,
    cp.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans cut⟩

end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GateKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S n

open private mode_gate from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode

/-- The graph norm of the identity graph, inferred on abstract Hilbert spaces.
`GraphTransport.graphInner` does not give it here (synthesis times out). -/
private abbrev letterGraphSpace {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (I : U →L[ℝ] V) :
    NormedSpace ℝ (energyGraph 3 I) := inferInstance

attribute [local instance] normPhysicalGraph

local instance letterIdGraph : NormedSpace ℝ (energyGraph 3 (ContinuousLinearMap.id ℝ K)) :=
  letterGraphSpace (ContinuousLinearMap.id ℝ K)

set_option maxHeartbeats 600000 in
set_option cleanup.letToHave false in
/-- Signed compact product on the original fine form with arbitrary W₁.
The first conjunct is the gate value of the weighted test. -/
theorem m1_uniform_letter_product {wt : TwoHoleWeightW1} (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = n+2}
    (green : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L C Bd Bs : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (inj : L ≤ greenInjectivityRadius S) (sep : cellPoint S R - cellPoint S c ≠ 0)
    (Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (cut : FieldTagCutoffs S) (hc : EqOn cut.χ 1 (closedBall c L))
    (hr : EqOn cut.η 1 (closedBall R L))
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R (δ/2) z.1 z.2)
      (ball 0 L))
    (inc : ∀ z ∈ closedBall (0 : Phys × Phys) L,
      ∀ q ∈ twoHoleExteriorSet n (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)),
        |E.twoHolePotentialIncrement hN' green (cellPoint S c) (cellPoint S R) z q| ≤ Bd)
    (sel : ∀ y ∈ closedBall (0 : Phys) L,
      |twoHoleSelectedPairIncrement green (cellPoint S c) (cellPoint S R) 0 y| ≤ Bs)
    {a D : ℝ} {B : ℕ → ℝ} (F : PhysicalSecondTagFields Q a D B)
    (ha : 0 < a) (hD : 1 ≤ D) (la : L ≤ a)
    (d : ℕ) (i : Fin (2*d+1)) (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (o : ℝ) {r₀ r s M₁ : ℝ} (lr₀ : L ≤ r₀) (lr : L ≤ r) (ls : L ≤ s)
    (U₁ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (k : Fin 3) (ξ : Cutoff (2*d+3)) (η «ω» : Cutoff 3)
    {r₁ s₁ : ℝ} (sx : tsupport (⇑ξ) ⊆ ball 0 (r₁/2)) (sy : tsupport (⇑η) ⊆ ball 0 s₁)
    (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑η) ⊆ ball (0 : Chart d) L)
    {Ω : Set (PartialWaveSpace d)} (px : ∀ x ∈ Ω, ξ x = 1)
    {Y₀ : Set Phys} (oy : IsOpen Y₀) (small : tsupport (⇑«ω») ⊆ Y₀)
    (one : ∀ y ∈ Y₀, η y = 1) (inside : tsupport (⇑«ω») ⊆ ball (0 : Phys) a)
    (Bv : List (Fin 3) → Chart d → K)
    (ordered : ∀ j, M1ModeLetter (ball 0 (r₁/2)) (ball 0 s₁) Bv [] j)
    (W : Fin 3 → Column (2*d+3) (energyGraph 3 (ContinuousLinearMap.id ℝ K)))
    (DX : Fin (2*d+3) → Column (2*d+3) (Column 3 K)) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let κ := twoHoleKappa Z d
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    let O := ball (0 : Chart d) L
    let src := E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one (src z))) U₁ →
    ∀ (f : Chart d → Q.Carrier), MemLp f 2 (volume.restrict O) →
      (fun z => Q.evaluation (f z)) =ᵐ[volume.restrict O] fine →
    ∀ (w₀ : energyGraph (2*d+3) J),
      (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 r₀ →
        ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r₀ → energyValue J w₀ x y = fine (x,y)) →
    let t := wt
    let h := E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) t.exponents.1 t.exponents.2 δ 2
    let P := twoHoleColumnMult S h
    let P₀ := P.restrictScalars ℝ
    let H := P₀.compLpL 2 (volume : Measure Phys)
    let Vw := fun j => (energyValue («n» := 3) (ContinuousLinearMap.id ℝ K)).compLpL 2 volume (W j)
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 2 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t (src z))) Y →
    Bv [] =ᵐ[volume.restrict O] (fun z => E.twoHolePhysicalSmoothMask c R (2*δ)
      (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t (mode z))) →
    (∀ j, ∀ᵐ x ∂volume, ⇑(Vw j x) =ᵐ[volume] fun y => η y • ξ x • Bv [j] (x,y)) →
    HasHilbertWeakGradientN (Vw k) (fun j => DX j) →
    ∀ Lq : Q.Carrier →L[ℝ] Q.Carrier, (∀ v, Q.evaluation (Lq v) = P (Q.evaluation v)) →
    ∀ (df : Fin 3 → Chart d → Q.Carrier) (g : Chart d → Q.Carrier),
      (fun z => Q.evaluation (g z)) =ᵐ[volume.restrict O] Bv [] →
      MemLp (m1LetterCut ξ η f) 2 volume →
      (∀ j, MemLp (m1LetterCut ξ η (df j)) 2 volume) →
      MemLp (m1LetterCut ξ «ω» g) 2 volume →
      (∀ j, MemLp (m1LetterEdge ξ η f df j) 2 volume) →
      HasHilbertWeakGradientN (topZeroOuter (m1LetterCut ξ η f))
        (fun j => topZeroOuter (m1LetterEdge ξ η f df j)) →
    ∀ (w : energyGraph (2*d+3) J),
      (∀ᵐ x ∂volume, I.compLpL 2 volume (topZeroSlices (m1LetterCut ξ «ω» (df k)) x) =
        energyValue J w x) →
      H.compLpL 2 volume (energyValue J w) = (tagCutMap «ω»).compLpL 2 volume (Vw k) ∧
      ∀ A : T.Carrier →L[ℝ] T.Carrier, J.comp A = H.comp J → H.toLinearMap.IsSymmetric →
        M1LetterProduct I T.toGraph J A Ω w
          (m1LetterOrdinary (by omega : 2 < 2*d+3) κ ζ C «ω» k (Y [] [k]) W DX)
          (F.lp 1 (Fin.cons (yAxis k) Fin.elim0)) (topZeroSlices (m1LetterCut ξ «ω» g)) := by
  intro Z ζ κ mode fine O src I T J wide f mroot root w₀ read₀ t h P P₀ H Vw
    tight field rep weak Lq act df g fieldQ mf md mg me edge w eval
  let J₀ := E.twoHolePhysicalSmoothMask c R δ
  have sym₀ : J₀.toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_twoHoleSmoothMask S n (cellPoint S c) (cellPoint S R) (δ/(l:ℝ)))
  have absorb (z : Chart d) : J₀ (fine z) = J₀ (mode z) :=
    E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ)
      (show 2*(δ/2) ≤ δ by linarith) (mode z)
  have base : (fun z => P (Q.evaluation (f z))) =ᵐ[volume.restrict O] fun z => Q.evaluation (g z) := by
    obtain ⟨pass,observe⟩ := mode_gate E μ hμ c R Z ζ (o+ρ) hδ t
    filter_upwards [root,field,fieldQ] with z first row last
    exact (congrArg P first).trans ((pass (fine z)).symm.trans
      ((congrArg P (absorb z)).trans ((pass (mode z)).trans
        ((observe (mode z)).trans (row.symm.trans last.symm)))))
  have matchSrc := E.m1_mode_g1_words hN green μ hμ c R Z ζ o hδ lr ls d i t
    (U := U₁) (Y := Y) (C := M₁) wide tight [] [] (by simp) (by simp)
  have py : ∀ y ∈ tsupport (⇑«ω»), η y = 1 := fun y e => one y (small e)
  have subω : tsupport (⇑ξ) ×ˢ tsupport (⇑«ω») ⊆ O := by
    intro r e
    refine sub ⟨e.1,?_⟩
    by_contra out
    exact one_ne_zero ((py _ e.2).symm.trans (image_eq_zero_of_notMem_tsupport out))
  have val : H.compLpL 2 volume (energyValue J w) = (tagCutMap «ω»).compLpL 2 volume (Vw k) :=
    m1_letter_gate_value I P₀ ξ η «ω» oy small one measurableSet_ball sx sy Bv k (ordered k)
      f df measurableSet_ball subω (base.trans fieldQ) mf md me edge (energyValue J w)
      (Vw k) eval (rep k)
  refine ⟨val,fun A cmp sym => ?_⟩
  have hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a := fun z hz =>
    mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans ((mem_ball_zero_iff.mp hz).le.trans la))
  intro φ hs hcφ hφ b ψ syψ cyψ θ z
  have hpx : ∀ x ∈ tsupport φ, ξ x = 1 := fun x e => px x (hφ e)
  have support : tsupport φ ×ˢ tsupport (⇑«ω») ⊆ O := by
    intro r e
    refine subω ⟨?_,e.2⟩
    by_contra out
    exact one_ne_zero ((hpx _ e.1).symm.trans (image_eq_zero_of_notMem_tsupport out))
  let τ := Lq (Lq θ)
  have ev : Q.evaluation τ = P (P (Q.evaluation θ)) :=
    (act (Lq θ)).trans (congrArg P (act θ))
  have gate := E.m1_letter_gate_pair μ hμ c R Z ζ o hδ t (Q.evaluation θ)
  have fix : Q.evaluation τ = J₀ (Q.evaluation τ) := by
    rw [ev]
    exact (gate 0).1
  have move (u : K) : inner ℂ (Q.evaluation τ) u = inner ℂ (P (Q.evaluation θ)) (P u) :=
    (congrArg (fun v => inner ℂ v u) ev).trans (gate u).2.2
  have bot := E.m1_letter_bottom hN green c R hδ hL inj sep Q cut hc hr cont inc sel F ha hD la
    d i μ ρ o lr₀ lr ls U₁ (M₁ := M₁) wide f mroot root w₀ read₀ τ fix
  refine bot.elim fun U hU => hU.elim fun V hV => hV.elim fun dx hdx => hdx.elim fun dy hb => ?_
  have mu := hb.1
  have mv := hb.2.1
  have mx := hb.2.2.1
  have my := hb.2.2.2.1
  have wx := hb.2.2.2.2.1
  have wy := hb.2.2.2.2.2.1
  have scalar := hb.2.2.2.2.2.2.1
  have measured := hb.2.2.2.2.2.2.2.1
  have law := hb.2.2.2.2.2.2.2.2
  let β := -yTestDerivative k (⇑«ω» * ψ)
  have lt := letter_test «ω» k syψ cyψ
  have sb : ContDiff ℝ ∞ β := lt.1
  have cb : HasCompactSupport β := lt.2.1
  have suppβ : tsupport β ⊆ tsupport (⇑«ω») := lt.2.2
  have eq := law φ β hs hcφ sb cb (fun _ e => support ⟨e.1,suppβ e.2⟩)
  have obs : U =ᵐ[volume.restrict O] fun r => inner ℂ (P (P (Q.evaluation θ))) (J₀ (mode r)) :=
    scalar.trans (Eventually.of_forall fun r => congrArg (fun v => inner ℂ v (J₀ (mode r))) ev)
  have read (j : Fin 3) := E.m1_uniform_letter_dy (wt := wt) hN μ hμ c R Z ζ o hδ d i j ξ η sx sy sub
    Bv (ordered j) (f := fun r => Q.evaluation (V r)) (Q.evaluation.comp_memLp' mv)
    mu my wy (Q.evaluation θ) (Vw j) (rep j) «ω» hpx py measured obs field
  have read' (j : Fin 3) : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)),
      ∀ᵐ y ∂(volume : Measure Phys), x ∈ tsupport φ → y ∈ tsupport (⇑«ω») →
        @inner ℝ K physicalFluxColumnReal.toInner (Vw j x y) (P₀ (I θ)) = (dy j (x,y)).re := by
    filter_upwards [read j] with x hx
    filter_upwards [hx] with y hy
    exact fun ix iy => (same_real_inner (E := K) physicalFluxColumnReal
      MeasureTheory.L2.innerProductSpace _ _).trans (hy ix iy)
  have testRep : ⇑(J (A z)) =ᵐ[volume] fun y => ψ y • P (Q.evaluation θ) :=
    (m1_flux_test I T.toGraph A P₀ «ω» syψ cyψ θ cmp).1
  have forcing := m1_letter_source «ω» k hs.continuous hcφ syψ cyψ measurableSet_ball support
    (wide.1.memLp [] [] (by simp) (by simp)) tight.1 P matchSrc (P (Q.evaluation θ))
    (Q.evaluation τ) move (J (A z)) testRep
  have regular := F.m1_letter_form_join ha T.toGraph A (b := h) Lq act ξ η «ω» k
    measurableSet_ball hy subω inside oy small one hs hcφ hpx syψ cyψ θ J₀ sym₀ fix
    fine mode absorb U V mv scalar measured f df g root base mf md mg me edge cmp w eval
  exact m1_letter_balance (by omega : 2 < 2*d+3) κ ζ C «ω» k I T.toGraph
    (F.lp 0 Fin.elim0) (F.lp 1 (Fin.cons (yAxis k) Fin.elim0)) T.represents A P₀
    (Y [] [k]) W DX (topZeroSlices (m1LetterCut ξ «ω» g)) hs hcφ syψ cyψ θ mx my wx wy
    (fun r => m3ReceiverForm F τ r.2 (V r)) (fun r => inner ℂ (Q.evaluation τ) (U₁ [] [] r))
    cmp sym w val weak read' eq forcing regular

end ThermalCrystals.Ground.GroundCell
