import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerSharp
import ThermalCrystals.Ground.FirstLiftSeedColumn
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterFormJoin
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstEdges

/-! # The signed form input of the paired balance on the selected graph -/

/-! # Gated equality of the two empty values on the compact test support -/

noncomputable section
open MeasureTheory Filter Set
namespace ThermalCrystals.Ground.LiftRegularity
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private map_slices split_x from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose

variable {n : ℕ} {Q H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys

/-- Compare after a single gate. The joint form and the padded form
need agree only after applying L, even inside the chart. -/
theorem m1_window_probe_eq (L : Q →L[ℝ] H)
    {W q : Z → Q} (mw : MemLp W 2 volume) (χ : Cutoff n) (ξ η : Cutoff 3)
    (mq : MemLp (m1LetterCut χ ξ q) 2 volume)
    {φ : Space n → ℝ} (s : Continuous φ) (c : HasCompactSupport φ)
    (px : ∀ x ∈ tsupport φ, χ x = 1) (py : ∀ y ∈ tsupport (⇑η), ξ y = 1)
    {O : Set Z} (ho : MeasurableSet O) (sub : tsupport φ ×ˢ tsupport (⇑η) ⊆ O)
    (base : (fun z => L (W z)) =ᵐ[volume.restrict O] fun z => L (q z)) :
    let p : MemLp φ 2 volume := s.memLp_of_hasCompactSupport c
    ∀ᵐ y ∂volume, y ∈ tsupport (⇑η) →
      L (probe p (topZeroSlices W) y) = L (probe p (topZeroSlices (m1LetterCut χ ξ q)) y) := by
  intro p
  let u := fun z => L (W z)
  let v := fun z => L (m1LetterCut χ ξ q z)
  let S := L.compLpL 2 (volume : Measure Phys)
  let T := probe (H := H) p
  have read (f : Z → Q) (mf : MemLp f 2 volume) :
      S (probe p (topZeroSlices f)) = T.compLpL 2 volume (topZeroOuter (fun z => L (f z))) := by
    rw [← probe_fiber (L.compLpL 2 (volume : Measure Phys)),map_slices L mf]
    exact split_x (L.comp_memLp' mf) s c
  have sw : MeasurePreserving Prod.swap
      ((volume : Measure Phys).prod (volume : Measure (Space n)))
      ((volume : Measure (Space n)).prod (volume : Measure Phys)) := Measure.measurePreserving_swap
  rw [EventuallyEq,ae_restrict_iff' ho] at base
  have localize : ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (Space n)),
      (x,y) ∈ O → L (W (x,y)) = L (q (x,y)) :=
    Measure.ae_ae_of_ae_prod (sw.quasiMeasurePreserving.ae base)
  have mu : MemLp u 2 volume := L.comp_memLp' mw
  have mv : MemLp v 2 volume := L.comp_memLp' mq
  have a := L.coeFn_compLpL (probe p (topZeroSlices W))
  have b := L.coeFn_compLpL (probe p (topZeroSlices (m1LetterCut χ ξ q)))
  filter_upwards [a,b,T.coeFn_compLpL (topZeroOuter u),T.coeFn_compLpL (topZeroOuter v),
    topZeroOuter_ae mu,topZeroOuter_ae mv,localize] with y e f h t l r eq hy
  have e₁ : L (probe p (topZeroSlices W) y) = T (topZeroOuter u y) :=
    e.symm.trans ((congrArg (fun a : Column 3 H => a y) (read W mw)).trans h)
  have e₂ : L (probe p (topZeroSlices (m1LetterCut χ ξ q)) y) = T (topZeroOuter v y) :=
    f.symm.trans ((congrArg (fun a : Column 3 H => a y) (read _ mq)).trans t)
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  change probe p (topZeroOuter u y) = probe p (topZeroOuter v y)
  rw [probe_apply,probe_apply]
  apply integral_congr_ae
  filter_upwards [l,r,eq] with x le re he
  by_cases hx : x ∈ tsupport φ
  · rw [le,re]
    change φ x • L (W (x,y)) = φ x • L (ξ y • χ x • q (x,y))
    rw [px x hx,py y hy,one_smul,one_smul,he (sub ⟨hx,hy⟩)]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap LiftRegularity PhysicalBoundary TopZero GateKinetic
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private firstLift_seed_cut_mem from ThermalCrystals.Ground.FirstLiftSeedColumn
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal normPhysicalGraph
attribute [local instance] GraphTransport.graphInner

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {B : ℕ → ℝ} {d : ℕ}
    {Q : E.NormingExteriorForm hn green X Y σ C}
    {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
local notation "S" => Λ.supercell l hl
local notation "N" => (2*d+3)
local notation "K" => ColumnSpace' S n

/-- Exactly the regular-form line in m1_tower_pair_balance. The three
predecessors have one gate each. The current graph contributes B₀
once against the twice-gated test. -/
theorem PhysicalSecondTagFields.m1_window_pair_form
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a)
    (R : T ≃L[ℝ] energyGraph 3 (Q.evaluation.restrictScalars ℝ))
    (A : T →L[ℝ] T) {b : Rep n} (G : FirstDerivatives S b)
    (perm : ∀ (π : Equiv.Perm (Fin n)) z, b (z ∘ π) = b z)
    (L : Q.Carrier →L[ℝ] Q.Carrier)
    (act : ∀ z, Q.evaluation (L z) = twoHoleColumnMult S b (Q.evaluation z))
    (χ : Cutoff N) (ξ η : Cutoff 3) (j k : Fin 3)
    {r : ℝ} (ax : tsupport (⇑χ) ⊆ ball 0 r) (ay : tsupport (⇑ξ) ⊆ ball 0 r)
    {O : Set (Chart d)} (ho : MeasurableSet O) (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (inside : tsupport (⇑η) ⊆ ball (0 : Phys) a)
    {Ω : Set Phys} (small : tsupport (⇑η) ⊆ Ω) (flat : ∀ y ∈ Ω, ξ y = 1)
    {φ : PartialWaveSpace d → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (px : ∀ x ∈ tsupport φ, χ x = 1)
    {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ) (θ : Q.Carrier)
    (J₀ : K →L[ℂ] K) (pass : ∀ x, twoHoleColumnMult S b (J₀ x) = twoHoleColumnMult S b x)
    (fine mode : Chart d → K) (absorb : ∀ z, J₀ (fine z) = J₀ (mode z))
    (U : Chart d → ℂ) (W : Chart d → Q.Carrier) (mw : MemLp W 2 volume)
    (scalar : U =ᵐ[volume.restrict O] fun z => inner ℂ (Q.evaluation (L (L θ))) (J₀ (mode z)))
    (measured : (fun z => Q.evaluation (W z)) =ᵐ[volume.restrict O] fine)
    (q : List (Fin 3) → Chart d → Q.Carrier)
    (mq : MemLp (q []) 2 (volume.restrict (ball 0 r)))
    (root : (fun z => Q.evaluation (q [] z)) =ᵐ[volume.restrict O] fun z => J₀ (fine z)) :
    let I := Q.evaluation.restrictScalars ℝ
    let P := (twoHoleColumnMult S b).restrictScalars ℝ
    let J := (energyValue (n := 3) I).comp R.toContinuousLinearMap
    let p : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    let z := R.symm (yGraphTest I ψ sy cy θ)
    let τ := yTestDerivative k (yTestDerivative j (⇑η * ψ))
    let B₀ := F.lp 0 Fin.elim0
    let B₁ := fun i => F.lp 1 (Fin.cons (yAxis i) Fin.elim0)
    let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
    let L₁ := L.compLpL 2 (volume : Measure Phys)
    let u := fun t => L₁.compLpL 2 volume (topZeroSlices (m1LetterCut χ η (q t)))
    J.comp A = (P.compLpL 2 volume).comp J →
    ∀ v : energyGraph N J, M1WindowFormRead I R χ ξ η Ω j k q v →
      (pair φ τ (fun x => m3ReceiverForm F (L (L θ)) x.2 (W x))).re + C * (pair φ τ U).re =
        inner ℝ (secondTagFormAction B₂ (probe p (u []))) (energyTransverse I (R (A z))) +
        inner ℝ (secondTagFormAction (B₁ k) (probe p (u [j]))) (energyTransverse I (R (A z))) +
        inner ℝ (secondTagFormAction (B₁ j) (probe p (u [k]))) (energyTransverse I (R (A z))) +
        inner ℝ (secondTagFormAction B₀ (energyTransverse I (R (probe p (energyTransverse J v)))))
          (energyTransverse I (R (A (A z)))) := by
  intro I P J p z τ B₀ B₁ B₂ L₁ u cmp v projected
  let V := fun t => probe p (topZeroSlices (m1LetterCut χ ξ (q t)))
  let dV := fun t i => probe p (topZeroSlices
    (m1LetterEdge χ ξ (q t) (fun e => q (e::t)) i))
  have support : tsupport φ ×ˢ tsupport (⇑η) ⊆ O := by
    intro x h
    refine sub ⟨?_,h.2⟩
    by_contra hx
    exact one_ne_zero ((px _ h.1).symm.trans (image_eq_zero_of_notMem_tsupport hx))
  have eq : (fun x => P (I (W x))) =ᵐ[volume.restrict O] fun x => P (I (q [] x)) := by
    filter_upwards [measured,root] with x e h
    exact (congrArg P e).trans ((pass (fine x)).symm.trans (congrArg P h.symm))
  have sc : U =ᵐ[volume.restrict O] fun x => inner ℂ (Q.evaluation (L (L θ))) (Q.evaluation (W x)) := by
    have sym : (twoHoleColumnMult S b).toLinearMap.IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_twoHoleColumnMult S b)
    filter_upwards [scalar,measured] with x e h
    refine e.trans ?_
    have s₁ : inner ℂ (twoHoleColumnMult S b (Q.evaluation (L θ))) (J₀ (fine x)) =
        inner ℂ (Q.evaluation (L θ)) (twoHoleColumnMult S b (J₀ (fine x))) := sym _ _
    have s₂ : inner ℂ (twoHoleColumnMult S b (Q.evaluation (L θ))) (fine x) =
        inner ℂ (Q.evaluation (L θ)) (twoHoleColumnMult S b (fine x)) := sym _ _
    rw [h,← absorb x,act (L θ),s₁,s₂,pass]
  have cut : MemLp (m1LetterCut χ ξ (q [])) 2 volume :=
    firstLift_seed_cut_mem χ ξ ax ay mq
  have agree := m1_window_probe_eq (P.comp I) mw χ ξ η cut sx.continuous cx px
    (fun y hy => flat y (small hy)) ho support eq
  have pr := projected sx.continuous cx
  have step : ∀ w : List (Fin 3), w = [] ∨ w = [k] →
      HasHilbertWeakGradientN (V w) (fun i => dV w i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ Ω → dV w i y = V (i::w) y := pr.1
  have trim : ∀ w : List (Fin 3), w.length ≤ 2 →
      cutColumn η (V w) = probe p (topZeroSlices (m1LetterCut χ η (q w))) := pr.2.1
  have current : energyTransverse I (R (probe p (energyTransverse J v))) =
      cutColumn η (V [j,k]) := pr.2.2
  have reg := F.m1_tower_pair_regular ha j k η inside ho hy small sx cx sy cy support
    V dV step G perm L act θ mw U sc agree
  have action : I.comp L = P.comp I := ContinuousLinearMap.ext act
  let test := jetColumn (fun y => ψ y • L θ)
  have st := m1_seed_form_test I (physicalEvaluation_injective Q) R A L P action sy cy θ cmp
  have single : energyTransverse I (R (A z)) = test := st.1
  have twice : energyTransverse I (R (A (A z))) = L₁ test := st.2
  have lower (t : List (Fin 3)) (ht : t.length ≤ 2) : probe p (u t) = L₁ (cutColumn η (V t)) :=
    (probe_fiber L₁ p (topZeroSlices (m1LetterCut χ η (q t)))).trans (congrArg L₁ (trim t ht).symm)
  have e₁ := congrArg₂ (fun a c : Column 3 Q.Carrier => inner ℝ (secondTagFormAction B₂ a) c)
    (lower [] (by simp)) single
  have e₂ := congrArg₂ (fun a c : Column 3 Q.Carrier => inner ℝ (secondTagFormAction (B₁ k) a) c)
    (lower [j] (by simp)) single
  have e₃ := congrArg₂ (fun a c : Column 3 Q.Carrier => inner ℝ (secondTagFormAction (B₁ j) a) c)
    (lower [k] (by simp)) single
  have e₄ := congrArg₂ (fun a c : Column 3 Q.Carrier => inner ℝ (secondTagFormAction B₀ a) c)
    current twice
  exact reg.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) e₁ e₂) e₃) e₄).symm

end ThermalCrystals.Ground.GroundCell
