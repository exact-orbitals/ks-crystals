import ThermalCrystals.Ground.ColdXProbe
import ThermalCrystals.Ground.LiftSecondTagVaryingForm
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedChart
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroOnceTensor

/-! # Probe the Y form on the X energy graph -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section

variable {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (I : Q →L[ℝ] H) (T : F →L[ℝ] G) (A : Q →L[ℝ] F) (J : H →L[ℝ] G)
    (cmp : T.comp A = J.comp I) (u : energyGraph 3 I)

def moveGraph : energyGraph 3 T :=
  energyOf T (A.compLpL 2 volume (energyTransverse I u))
    (fun i => J.compLpL 2 volume (energyGradient I i u)) (by
      rw [fiber_comp, cmp, ← fiber_comp]
      exact weakGradient_fiber J _ _ (energyValue_gradient I u))

theorem moveGraph_value :
    energyValue T (moveGraph I T A J cmp u) = J.compLpL 2 volume (energyValue I u) := by
  change T.compLpL 2 volume (A.compLpL 2 volume (energyTransverse I u)) =
    J.compLpL 2 volume (I.compLpL 2 volume (energyTransverse I u))
  rw [fiber_comp, fiber_comp, cmp]

theorem moveGraph_gradient (i : Fin 3) :
    energyGradient T i (moveGraph I T A J cmp u) =
      J.compLpL 2 volume (energyGradient I i u) :=
  GraphTransport.gradient_eq (energyValue_gradient T _)
    (weakGradient_fiber J _ _ (energyValue_gradient I u)) (moveGraph_value I T A J cmp u) i

end

/-- A pointwise decomposition of a varying form lifts to its action on
columns. The second summand passes through a fixed intermediate fibre. -/
private theorem liftFormAction {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (A R : F →L[ℝ] Q) (K : F →L[ℝ] H) (T : H →L[ℝ] Q) (c : ℝ)
    (law : ∀ᵐ y ∂volume, ∀ u, A (M y u) = B y (R u) + c • T (K u))
    (s : Column 3 F) :
    A.compLpL 2 volume (secondTagFormAction M s) =
      secondTagFormAction B (R.compLpL 2 volume s) +
      c • T.compLpL 2 volume (K.compLpL 2 volume s) := by
  let r := R.compLpL 2 (volume : Measure Phys) s
  let f := secondTagFormAction B r
  let D := T.comp K
  let g := D.compLpL 2 (volume : Measure Phys) s
  have eq : A.compLpL 2 volume (secondTagFormAction M s) = f + c • g := by
    apply Lp.ext
    filter_upwards [law, A.coeFn_compLpL (secondTagFormAction M s), secondTagFormAction_ae M s,
      Lp.coeFn_add f (c • g), Lp.coeFn_smul c g, secondTagFormAction_ae B r,
      R.coeFn_compLpL s, D.coeFn_compLpL s] with y act a m add smul b read d
    have first : f y = B y (R (s y)) := b.trans (congrArg (B y) read)
    have second : (c • g : Column 3 Q) y = c • T (K (s y)) :=
      smul.trans (congrArg (c • ·) d)
    exact (a.trans ((congrArg A m).trans (act (s y)))).trans
      (add.trans (congrArg₂ (· + ·) first second)).symm
  exact eq.trans (congrArg (fun v => f + c • v) (fiber_comp K T s).symm)

section

variable {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

private theorem adjointActionPair (I : Q →L[ℝ] H) (L : Q →L[ℝ] F)
    (a : Column 3 F) (b z : Column 3 Q) (k : Column 3 H)
    (act : L.adjoint.compLpL 2 volume a = b + (1/2 : ℝ) • I.adjoint.compLpL 2 volume k) :
    inner ℝ a (L.compLpL 2 volume z) =
      inner ℝ b z + (1/2 : ℝ) * inner ℝ k (I.compLpL 2 volume z) := by
  rw [fiber_adjoint_pair L z a, act, inner_add_left, real_inner_smul_left,
    ← fiber_adjoint_pair I z k]

/-- The adjoint action transfers the form term. The two maps on gradients
are adjoints, so their pairings agree in every coordinate. -/
private theorem moveVaryingPair (I : Q →L[ℝ] H) (T : F →L[ℝ] G)
    (L : Q →L[ℝ] F) (R : F →L[ℝ] Q) (D : G →L[ℝ] H)
    (ins : T.comp L = D.adjoint.comp I) (proj : I.comp R = D.comp T)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (M : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (u : energyGraph 3 T) (z : energyGraph 3 I) (k : Column 3 H)
    (act : L.adjoint.compLpL 2 volume (secondTagFormAction M (energyTransverse T u)) =
      secondTagFormAction B (R.compLpL 2 volume (energyTransverse T u)) +
        (1/2 : ℝ) • I.adjoint.compLpL 2 volume k) :
    let t := moveGraph I T L D.adjoint ins z
    let q := moveGraph T I R D proj u
    secondTagVaryingPair T M u t =
      secondTagVaryingPair I B q z + (1/2 : ℝ) * inner ℝ k (energyValue I z) := by
  intro t q
  have grad : (∑ j, inner ℝ (energyGradient T j u) (energyGradient T j t)) =
      ∑ j, inner ℝ (energyGradient I j q) (energyGradient I j z) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [t, q, moveGraph_gradient, fiber_adjoint_pair, adjoint_adjoint]
  have form := adjointActionPair I L (secondTagFormAction M (energyTransverse T u))
    (secondTagFormAction B (R.compLpL 2 volume (energyTransverse T u))) (energyTransverse I z) k act
  exact (congrArg₂ (· + ·) form (congrArg (fun x : ℝ => (1/2 : ℝ) * x) grad)).trans
    (add_right_comm _ _ _)

end

/-- An adjoint insertion preserves a fixed column when the symmetric
operators commute with the corresponding probe. -/
private theorem fixedAdjointColumn {m : ℕ} (D : Q →L[ℝ] H)
    (J : H →L[ℝ] H) (K : Q →L[ℝ] Q)
    (sym : J.toLinearMap.IsSymmetric) (lift : K.toLinearMap.IsSymmetric)
    (comm : D.comp K = J.comp D) {u : Column m H} {v : Column m Q}
    (value : v = D.adjoint.compLpL 2 volume u)
    (fixed : J.compLpL 2 volume u = u) :
    K.compLpL 2 volume v = v := by
  have swap : D.adjoint.comp J = K.comp D.adjoint := by
    refine ContinuousLinearMap.ext fun h => ?_
    apply ext_inner_left ℝ
    intro a
    have move : D (K a) = J (D a) := DFunLike.congr_fun comm a
    calc
      inner ℝ a (D.adjoint (J h)) = inner ℝ (D a) (J h) := adjoint_inner_right D a (J h)
      _ = inner ℝ (J (D a)) h := (sym (D a) h).symm
      _ = inner ℝ (D (K a)) h := congrArg (fun b : H => inner ℝ b h) move.symm
      _ = inner ℝ (K a) (D.adjoint h) := (adjoint_inner_right D (K a) h).symm
      _ = inner ℝ a (K (D.adjoint h)) := lift a (D.adjoint h)
  subst v
  exact (ColumnTransport.intertwine (n := m) D.adjoint J K swap u).trans
    (congrArg (D.adjoint.compLpL 2 (volume : Measure (Space m))) fixed)

variable {n : ℕ} (I : Q →L[ℝ] H) (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
local notation "V" => energyValue (n := n) I
local notation "P" => energyTransverse (n := n) I
local notation "M" => receiverSeedXField P B
local notation "L" => xInsert I φ hs hc
local notation "R" => xProbeForm I φ hs hc
local notation "K" => xProbeKinetic I φ hs hc
local notation "D" => scalarTest (H := H) φ hs hc

theorem xInsertAction (s : Column 3 (energyGraph n I)) :
    (L).adjoint.compLpL 2 volume (secondTagFormAction M s) =
      secondTagFormAction B ((R).compLpL 2 volume s) +
      (1/2 : ℝ) • I.adjoint.compLpL 2 volume ((K).compLpL 2 volume s) := by
  exact liftFormAction (F := energyGraph n I) (Q := Q) (H := H)
    M B (L).adjoint R K I.adjoint (1/2 : ℝ) (xInsertPair I φ hs hc B) s

/-- The Cartesian kinetic term in the field becomes a separate X term.
All receiver derivatives remain in the varying pair. -/
theorem xInsertVaryingPair (u : energyGraph 3 V) (z : energyGraph 3 I) :
    let t := moveGraph I V L (D).adjoint (xInsertValue I φ hs hc) z
    let q := moveGraph V I R D (xProbeFormValue I φ hs hc) u
    secondTagVaryingPair V M u t =
      secondTagVaryingPair I B q z +
        (1/2 : ℝ) * inner ℝ ((K).compLpL 2 volume (energyTransverse V u)) (energyValue I z) := by
  exact moveVaryingPair I V L R D (xInsertValue I φ hs hc) (xProbeFormValue I φ hs hc)
    B M u z ((K).compLpL 2 (volume : Measure Phys) (energyTransverse V u))
    (xInsertAction I B φ hs hc (energyTransverse V u))

theorem xInsertFixed (J : H →L[ℝ] H) (sym : J.toLinearMap.IsSymmetric)
    (z : energyGraph 3 I) (fixed : J.compLpL 2 volume (energyValue I z) = energyValue I z) :
    let t := moveGraph I V L (D).adjoint (xInsertValue I φ hs hc) z
    let Jx := J.compLpL 2 (volume : Measure (Space n))
    Jx.compLpL 2 volume (energyValue V t) = energyValue V t := by
  intro t Jx
  have probe : (D).comp Jx = J.comp D :=
    ColumnTransport.probe_comp (n := n) J (hs.continuous.memLp_of_hasCompactSupport hc)
  have value := moveGraph_value I V L (D).adjoint (xInsertValue I φ hs hc) z
  exact fixedAdjointColumn (m := 3) (Q := Column n H) (H := H) D J Jx
    sym (symmetric_column_pair (n := n) J sym) probe value fixed

end ThermalCrystals.Ground.ColdGain
