import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerTerminal
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRectangle
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointJoint

/-! # Read the final X derivative from the terminal, without a larger input jet -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground.M1Tight
open LiftRegularity

variable {n p : ℕ} {Q H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "Sheet" K:max => List (Fin n) → List (Fin 3) → Z → K

attribute [local instance] GraphTransport.graphInner

open private second from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightTest

private theorem commute_local {O : Set Z} {f g u v : Z → H} {a b : Z}
    (xu : edge O f u a) (xv : edge O g v a) (fy : edge O f g b) : edge O u v b := by
  intro φ hs hc sub
  let t : Test n := ⟨φ,hs,hc,fun _ _ => trivial⟩
  have left := xu _ (diff b t).contDiff (diff b t).hasCompactSupport
    ((tsupport_fderiv_apply_subset (f := φ) ℝ b).trans sub)
  have right := fy _ (diff a t).contDiff (diff a t).hasCompactSupport
    ((tsupport_fderiv_apply_subset (f := φ) ℝ a).trans sub)
  change (∫ z, diff a (diff b t) z • f z) = -∫ z, diff b t z • u z at left
  change (∫ z, diff b (diff a t) z • f z) = -∫ z, diff a t z • g z at right
  rw [second a b t,right] at left
  exact (neg_injective left.symm).trans (xv φ hs hc sub)

/-- The receiver readout of one outer graph vector, for any inner graph `G`
whose rows are aligned with the receiver form. -/
private theorem graph_read {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] (I : Q →L[ℝ] H) (J : G →L[ℝ] Column 3 H) (R : G →L[ℝ] Column 3 Q)
    (L : Fin 3 → G →L[ℝ] Column 3 H)
    (align : ∀ g, J g = I.compLpL 2 volume (R g))
    (grad : ∀ g, HasHilbertWeakGradientN (J g) (fun i => L i g))
    (hR : ‖R‖ ≤ 1) (hL : ∀ i, ‖L i‖ ≤ Real.sqrt 2) (z : energyGraph n J) :
    ∃ (q : Z → Q) (D : Fin 3 → Z → H),
      MemLp q 2 volume ∧ (eLpNorm q 2 volume).toReal ≤ ‖z‖ ∧
      (∀ i, MemLp (D i) 2 volume ∧ (eLpNorm (D i) 2 volume).toReal ≤ Real.sqrt 2 * ‖z‖) ∧
      HasMixedWeakGradientY (fun z => I (q z)) D ∧
      ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
        energyValue (n := n) J z x y = I (q (x,y)) :=
  m1_read_columns I J R L align grad hR hL _
    (((energyTransverse (n := n) J).le_of_opNorm_le (energyTransverse_norm_le _) z).trans_eq
      (one_mul _))

/-- Each receiver word yields its own X tower. Its lower graph
representatives also give the transverse gradients of the same values.
Only the empty X word is matched to the input. -/
theorem m2_receiver_read (I : Q →L[ℝ] H) {L C : ℝ}
    {f : Z → H} (mf : MemLp f 2 volume) {u : Column n (Column 3 H)}
    (paid : M1TowerTerminal I p C u)
    (base : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ ball 0 L → y ∈ ball 0 L → u x y = f (x,y)) :
    ∃ (X : List (Fin n) → Z → H) (V : List (Fin n) → Z → Q)
      (D : List (Fin n) → Fin 3 → Z → H),
      X [] =ᵐ[volume.restrict (ball 0 L)] f ∧
      (∀ w, w.length ≤ p+1 → MemLp (X w) 2 volume ∧ (eLpNorm (X w) 2 volume).toReal ≤ C) ∧
      (∀ w, w.length < p+1 → HasMixedWeakGradientX (X w) (fun i => X (i::w))) ∧
      ∀ w, w.length ≤ p → MemLp (V w) 2 volume ∧ (eLpNorm (V w) 2 volume).toReal ≤ C ∧
        (fun z => I (V w z)) =ᵐ[volume.restrict (ball 0 L)] X w ∧
        HasMixedWeakGradientY (fun z => I (V w z)) (D w) ∧
        ∀ i, MemLp (D w i) 2 volume ∧ (eLpNorm (D w i) 2 volume).toReal ≤ C := by
  obtain ⟨R,root,weak,cost,graph⟩ := paid
  choose X mx nx rep using fun w => m1_uncurry (R w)
  have eq (w) : topZeroSlices (X w) = R w := by
    apply Lp.ext
    filter_upwards [topZeroSlices_ae (mx w),rep w] with x a b
    exact Lp.ext (a.trans b.symm)
  have data (w : List (Fin n)) : ∃ (q : Z → Q) (dy : Fin 3 → Z → H), w.length ≤ p →
      MemLp q 2 volume ∧ (eLpNorm q 2 volume).toReal ≤ C ∧
      (fun z => I (q z)) =ᵐ[volume.restrict (ball 0 L)] X w ∧
      HasMixedWeakGradientY (fun z => I (q z)) dy ∧
      ∀ i, MemLp (dy i) 2 volume ∧ (eLpNorm (dy i) 2 volume).toReal ≤ C := by
    by_cases h : w.length ≤ p
    · refine (graph w h).elim fun z hz => ?_
      refine (graph_read I (energyValue (n := 3) I) (energyTransverse (n := 3) I)
        (energyGradient (n := 3) I) (fun _ => rfl) (energyValue_gradient (n := 3) I)
        (energyTransverse_norm_le (n := 3) I) (energyGradient_norm_le (n := 3) I) z).elim fun q hq => hq.elim fun dy hd => ?_
      refine ⟨q,dy,fun _ => ⟨hd.1,hd.2.1.trans hz.2.1,
        joint_match (I.comp_memLp' hd.1) (mx w) ?_,hd.2.2.2.1,
        fun i => ⟨(hd.2.2.1 i).1,(hd.2.2.1 i).2.trans hz.2.2⟩⟩⟩
      filter_upwards [hd.2.2.2.2,rep w] with x a b
      filter_upwards [a,b] with y hy h' _ _
      exact hy.symm.trans ((congrArg (fun F : Column n (Column 3 H) => F x y) hz.1).trans h')
    · exact ⟨0,0,fun hw => (h hw).elim⟩
  choose V D q using data
  refine ⟨X,V,D,joint_match (mx []) mf ?_,fun w hw => ⟨mx w,(nx w).trans_le (cost w hw)⟩,?_,q⟩
  · rw [← root] at base
    filter_upwards [rep [],base] with x a b
    filter_upwards [a,b] with y hy h hx hy'
    exact hy.symm.trans (h hx hy')
  · intro w hw
    apply m1_adjoint_joint_x (mx w) (fun i => mx (i::w))
    simp_rw [eq]
    exact weak w hw

end ThermalCrystals.Ground.M1Tight
