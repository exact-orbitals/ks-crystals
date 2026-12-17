import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Root
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Retest
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWord
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Root
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1EmptyTowerSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterProjection
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWideField

/-! # Signed empty equation with its two projected prices -/

/-! # The signed empty word with the G1 price separated -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private m1_box_ae from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair

variable {n p : ℕ} {F H : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem root_box (χ : Cutoff n) (ω : Cutoff 3) (P : H →L[ℝ] H)
    (src : Column n (Column 3 H)) {Y : Space n × Phys → H} (my : MemLp Y 2 volume)
    (hit : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑ω) → P (src x y) = Y (x,y)) :
    let K := P.compLpL 2 (volume : Measure Phys)
    cutColumn χ ((tagCutMap ω).compLpL 2 volume (K.compLpL 2 volume src)) = m1_box χ ω Y := by
  intro K
  let Z := K.compLpL 2 volume src
  apply Lp.ext
  filter_upwards [cutColumn_ae χ ((tagCutMap ω).compLpL 2 volume Z),
    (tagCutMap ω).coeFn_compLpL Z,topZero_double_map_ae P src,hit,m1_box_ae χ ω my]
    with x a b c d e
  change cutColumn χ ((tagCutMap ω).compLpL 2 volume Z) x = _
  rw [a,b,tagCutMap_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (χ x) (cutColumn ω (Z x)),cutColumn_ae ω (Z x),c,d,e]
    with y l r q h m
  change Z x y = P (src x y) at q
  rw [l,Pi.smul_apply,r,q,m,smul_comm]
  by_cases hx : x ∈ tsupport (⇑χ)
  · by_cases hy : y ∈ tsupport (⇑ω)
    · rw [h hx hy]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_smul,zero_smul]
  · simp only [image_eq_zero_of_notMem_tsupport hx,zero_smul,smul_zero]

private theorem signed_zero (p n : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    TopZeroHasRows p (0 : Column n E) (fun _ => 0) := by
  refine ⟨fun _ => 0,rfl,fun _ _ => ?_,fun _ _ => by simp⟩
  exact (weakGradient_iff_tests (0 : Column n E) (fun _ => 0)).mpr (by intros; simp)

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
variable {d : ℕ} {F H : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "NX" => (2*d+3)

set_option maxHeartbeats 400000 in
/-- Use the original squared test through the once-gated equation.
Keep its exact remainder for the narrower mask. -/
theorem m2_receiver_root_entry (hn : 2 < NX)
    (I : F →L[ℝ] H) (inj : Function.Injective I)
    {B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (L : F →L[ℝ] F) (P : H →L[ℝ] H) (act : I.comp L = P.comp I)
    (sym : P.toLinearMap.IsSymmetric)
    (W T₀ : H →L[ℝ] H) (cancel : ∀ x, W (W (T₀ x)) = P (P x))
    (lift : ∃ A : F →L[ℝ] F, I.comp A = T₀.comp I)
    (Ω : Set (Space NX)) (χ : Cutoff NX) (inside : tsupport (⇑χ) ⊆ Ω)
    (ψ ω : Cutoff 3) (pad : ∀ y ∈ tsupport (⇑ω), ψ y = 1) (κ ζ c : ℝ)
    {V : Space NX × Phys → F} (mV : MemLp V 2 volume)
    {U : List (Fin NX) → List (Fin 3) → Space NX × Phys → H}
    (jet : IsMixedSobolevJet (d+3) 2 U)
    {C : ℝ} (hC : 0 ≤ C) (cap : mixedJetNormSq U (d+3) 2 ≤ C^2)
    (rad : ∃ t : ℝ × Phys → H, ∀ᵐ z ∂(volume : Measure (Space NX × Phys)),
      U [] [] z = t (‖z.1‖,z.2))
    {O : Set (Space NX × Phys)} (hO : IsOpen O)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑ω) ⊆ O)
    (bottom : (fun z => I (V z)) =ᵐ[volume.restrict O] U [] [])
    {u Y₀ : Space NX × Phys → H}
    (mu : MemLp u 2 volume) (my : MemLp Y₀ 2 volume)
    (src : Column NX (Column 3 H))
    (hit : ∀ᵐ x ∂(volume : Measure (Space NX)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑ω) → P (src x y) = Y₀ (x,y)) :
    let R := T.toGraph.toContinuousLinearMap
    let J := (energyValue I).comp R
    let Y := tagCutMap (H := H) ω
    let K := P.compLpL 2 (volume : Measure Phys)
    let D := topZeroReceiverCut I inj T ω
    let cut := transverseMask (n := (2*d+3)) J D Y (topZero_receiver_cut_value I inj T ω)
    ∀ (A A₂ : T.Carrier →L[ℝ] T.Carrier) (cmp : J.comp A = K.comp J)
      (cw : J.comp A₂ = (tagMaskedColumn ψ W).comp J),
    let gate := transverseMask (n := (2*d+3)) J A K cmp
    let field := transverseMask (n := (2*d+3)) J A₂ (tagMaskedColumn ψ W) cw
    ∀ (w : energyGraph NX J),
      let kin := originalDriftForcing J κ (fun _ => 0) w +
        ((principalSecondTag I ζ c).comp R).compLpL 2 volume (energyTransverse J w)
      (∀ t : energyGraph NX J, InteriorEnergyTest J Ω t →
        inner ℝ w (field (field t)) = inner ℝ (kin + src) (energyValue J (field (field t)))) →
      (∀ᵐ x ∂(volume : Measure (Space NX)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑ω) → energyValue J (gate w) x y = U [] [] (x,y)) →
      (∀ᵐ x ∂(volume : Measure (Space NX)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑ω) → W (energyValue J w x y) = u (x,y)) →
      ∀ M : Column 3 H →L[ℝ] Column 3 H, ‖M‖ ≤ 1 → ∀ N : T.Carrier →L[ℝ] T.Carrier,
      M2ReceiverEntry (d+2) J A K cmp (W.compLpL 2 volume) χ ω u Y₀ M N
        (m2ReceiverRootCost χ ω κ ζ c C) (fun _ => 0) := by
  intro R J Y K D cut A A₂ cmp cw gate field w kin law read rf M hm N
  let z := cutEnergy J χ (cut w)
  have sk : K.toLinearMap.IsSymmetric := symmetric_column_pair P sym
  have test := topZero_field_to_unit I inj T Ω ψ ω pad W T₀ P cancel sym lift
    A A₂ cmp cw w (kin + src) law
  let E := (topZeroChartErrorMap I ω).comp R
  have sy : Y.toLinearMap.IsSymmetric := fun v t => cutColumn_symmetric ω v t
  have comm (v t : T.Carrier) :
      inner ℝ (D v) t = inner ℝ v (D t) - inner ℝ (E v) (J t) := by
    have h (q : T.Carrier) : T.toGraph (D q) = cutEnergy I ω (T.toGraph q) :=
      T.toGraph.apply_symm_apply _
    have he : E v = chartError I ω (T.toGraph v) := topZeroChartErrorMap_apply I ω (T.toGraph v)
    exact (T.represents (D v) t).trans
      ((congrArg (fun g => secondTagVaryingPair I B g (T.toGraph t)) (h v)).trans
        ((receiver_varyingPair_cut I B ω (T.toGraph v) (T.toGraph t)).trans
          (congrArg₂ (fun a b : ℝ => a - b)
            ((congrArg (fun g => secondTagVaryingPair I B (T.toGraph v) g) (h t)).symm.trans
              (T.represents v (D t)).symm)
            (congrArg (fun c => inner ℝ c (J t)) he.symm))))
  have eq := topZero_two_cut_once_gated J A K cmp sk D Y (topZero_receiver_cut_value I inj T ω)
    sy E comm Ω χ inside w (K.compLpL 2 volume (kin + src)) test
  let G := cutColumn χ (Y.compLpL 2 volume (K.compLpL 2 volume kin) -
      K.compLpL 2 volume (E.compLpL 2 volume (energyTransverse J w))) -
    K.compLpL 2 volume (chartError J χ (cut w))
  have cost : TopZeroHasRows (d+2) (M.compLpL 2 volume G) (m2ReceiverRootCost χ ω κ ζ c C) :=
    m2_receiver_root_remainder hn I inj T L P act χ ω κ ζ c mV jet hC cap rad hO.measurableSet sub
      bottom A cmp w read M hm
  have ext : cutColumn χ (Y.compLpL 2 volume (K.compLpL 2 volume src)) = m1_box χ ω Y₀ :=
    root_box χ ω P src my hit
  have box (B₀ : H →L[ℝ] H) :
      let M := B₀.compLpL 2 (volume : Measure Phys)
      M.compLpL 2 volume (energyValue J z) =
        cutColumn χ (Y.compLpL 2 volume (M.compLpL 2 volume (energyValue J w))) := by
    intro M
    have e : M.comp Y = Y.comp M :=
      ContinuousLinearMap.ext (fun v => cutColumn_compLp B₀ ω v)
    exact (congrArg (fun c : Column NX (Column 3 H) => M.compLpL 2 volume c)
        (cutEnergy_value J χ (cut w))).trans
      ((cutColumn_compLp M χ (energyValue J (cut w))).trans
        (congrArg (fun c : Column NX (Column 3 H) => cutColumn χ c)
          ((congrArg (fun c : Column NX (Column 3 H) => M.compLpL 2 volume c)
              (transverseMask_value J D Y (topZero_receiver_cut_value I inj T ω) w)).trans
            ((fiber_comp Y M (energyValue J w)).trans
              ((congrArg (fun S : Column 3 H →L[ℝ] Column 3 H =>
                  S.compLpL 2 volume (energyValue J w)) e).trans
                (fiber_comp M Y (energyValue J w)).symm)))))
  have split (a b e f : Column NX (Column 3 H)) :
      cutColumn χ (a+b-e) - f = cutColumn χ b + (cutColumn χ (a-e) - f) := by
    change tagCutMap χ (a+b-e) - f = tagCutMap χ b + (tagCutMap χ (a-e) - f)
    simp only [map_sub,map_add]
    abel
  refine ⟨z,G,0,?_,(box W).trans (root_box χ ω W _ mu rf),
    cost,by rw [map_zero]; exact signed_zero (d+3) NX _⟩
  intro q mask
  have h : inner ℝ z (mask (mask q)) = inner ℝ
      (cutColumn χ (Y.compLpL 2 volume (K.compLpL 2 volume (kin + src)) -
        K.compLpL 2 volume (E.compLpL 2 volume (energyTransverse J w))) -
        K.compLpL 2 volume (chartError J χ (cut w))) (energyValue J (mask q)) := eq q
  have re : cutColumn χ (Y.compLpL 2 volume (K.compLpL 2 volume (kin + src)) -
        K.compLpL 2 volume (E.compLpL 2 volume (energyTransverse J w))) -
        K.compLpL 2 volume (chartError J χ (cut w)) = m1_box χ ω Y₀ + G :=
    (congrArg (fun c : Column NX (Column 3 H) =>
        cutColumn χ (c - K.compLpL 2 volume (E.compLpL 2 volume (energyTransverse J w))) -
          K.compLpL 2 volume (chartError J χ (cut w)))
      ((congrArg (fun c : Column NX (Column 3 H) => Y.compLpL 2 volume c)
        ((K.compLpL 2 volume).map_add kin src)).trans ((Y.compLpL 2 volume).map_add _ _))).trans
      ((split _ _ _ _).trans (congrArg (fun c : Column NX (Column 3 H) => c + G) ext))
  exact (h.trans (congrArg (fun c : Column NX (Column 3 H) =>
      inner ℝ c (energyValue J (mask q))) re)).trans
    ((add_zero _).symm.trans (congrArg (fun r : ℝ =>
      inner ℝ (m1_box χ ω Y₀ + G) (energyValue J (mask q)) + r) (inner_zero_left _).symm))

end ThermalCrystals.Ground.LiftRegularity
