import ThermalCrystals.Ground.LiftGraphTransport
import ThermalCrystals.Ground.LiftPhysicalEnergyStep
import ThermalCrystals.Ground.LiftRadialDriftColumnGradient

/-! # Weak gradients and radial drift after observation

B acts on a graph column and D on the measured jet. The scalar Y test
uses a probe for D, while the tensor balance uses the identity.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {Q E H F : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Equality of observed values determines each observed weak derivative. -/
theorem measuredGradient (B : H →L[ℝ] H) (D : F →L[ℝ] H)
    (u : Column n H) (g : Fin n → Column n H) (hu : HasHilbertWeakGradientN u (fun i => g i))
    {T : List (Fin n) → Space n → F} (jet : IsHilbertSobolevJet 1 T)
    (val : B.compLpL 2 volume u = D.compLpL 2 volume (jetColumn (T []))) (i : Fin n) :
    B.compLpL 2 volume (g i) = D.compLpL 2 volume (jetColumn (T [i])) := by
  have weak : HasHilbertWeakGradientN (jetColumn (T [])) (fun j => jetColumn (T [j])) :=
    weakGradient_congr_ae (jet.weak [] (by simp)) (jetColumn_ae (jet.memLp [] (by simp))).symm
      (fun j => (jetColumn_ae (jet.memLp [j] (by simp))).symm)
  exact GraphTransport.gradient_eq
    (df := fun j => B.compLpL 2 volume (g j)) (dg := fun j => D.compLpL 2 volume (jetColumn (T [j])))
    (weakGradient_fiber B u g hu) (weakGradient_fiber D _ (fun j => jetColumn (T [j])) weak) val i

theorem jetColumnZero : jetColumn (fun _ : Space n => (0 : H)) = 0 :=
  Lp.ext ((jetColumn_ae (MemLp.zero (ε := H) (μ := (volume : Measure (Space n))) (p := 2))).trans
    (Lp.coeFn_zero H 2 volume).symm)

theorem probeJetColumn {φ : Space n → ℝ} (b : MemLp φ 2 volume) {f : Space n → H}
    (m : MemLp f 2 volume) : probe b (jetColumn f) = ∫ x, φ x • f x := by
  rw [probe_apply]
  apply integral_congr_ae
  filter_upwards [jetColumn_ae m] with x h
  rw [h]

private theorem measuredJet_ae (D : F →L[ℝ] H) {f : Space n → F} (m : MemLp f 2 volume) :
    ⇑(D.compLpL 2 volume (jetColumn f)) =ᵐ[volume] fun x => D (f x) := by
  filter_upwards [D.coeFn_compLpL (jetColumn f), jetColumn_ae m] with x a b
  rw [a, b]

/-- The radial product needs only the observed first derivatives. -/
theorem measuredDrift (hn : 2 < n) (I : Q →L[ℝ] H) (B : H →L[ℝ] H) (D : F →L[ℝ] H)
    (a : energyGraph n I) (κ : ℝ) {T : List (Fin n) → Space n → F}
    (jet : IsHilbertSobolevJet 1 T)
    (rows : B.compLpL 2 volume (energyValue I a) = D.compLpL 2 volume (jetColumn (T [])) ∧
      ∀ i, B.compLpL 2 volume (energyGradient I i a) = D.compLpL 2 volume (jetColumn (T [i]))) :
    B.compLpL 2 volume (originalDriftForcing I κ (fun _ => 0) a) =
      D.compLpL 2 volume (physicalDriftSource κ (fun _ _ => 0) T []) := by
  have slot (i : Fin n) :
      B.compLpL 2 volume (jetColumn (fun x => liftDriftComponent κ i x • energyGradient I i a x)) =
        D.compLpL 2 volume (jetColumn (chartCutoffJet (liftDriftComponent κ i)
          (fun v => T (v ++ [i])) [])) := by
    have e := B.coeFn_compLpL (energyGradient I i a)
    rw [rows.2 i] at e
    have m := jet.memLp [i] (by simp)
    have mc := liftDriftComponent_memLp_top hn κ i
    have form : chartCutoffJet (liftDriftComponent κ i) (fun v => T (v ++ [i])) [] =
        fun x => liftDriftComponent κ i x • T [i] x := by
      funext x
      rw [chartCutoffJet_nil]
      rfl
    rw [form]
    apply Lp.ext
    refine (measuredJet_ae B (mc.smul (Lp.memLp (energyGradient I i a)))).trans
      (EventuallyEq.trans ?_ (measuredJet_ae D (mc.smul m)).symm)
    filter_upwards [e.symm.trans (measuredJet_ae D m)] with x h
    change B (liftDriftComponent κ i x • energyGradient I i a x) =
      D (liftDriftComponent κ i x • T [i] x)
    rw [map_smul, h, map_smul]
  simp only [originalDriftForcing, physicalDriftSource, jetColumnZero, zero_add,
    map_add, map_smul, map_sum, slot, rows.1]

private theorem columnIdentity (u : Column n H) :
    (ContinuousLinearMap.id ℝ H).compLpL 2 volume u = u :=
  Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL u)

/-- Weak uniqueness identifies the measured kinetic X derivatives. -/
theorem m1_mode_gradient (I : E →L[ℝ] H) (P : H →L[ℝ] H)
    (w : energyGraph n I) {T : List (Fin n) → Space n → H}
    (jet : IsHilbertSobolevJet 1 T)
    (val : P.compLpL 2 volume (energyValue I w) = jetColumn (T [])) (i : Fin n) :
    P.compLpL 2 volume (energyGradient I i w) = jetColumn (T [i]) := by
  exact (measuredGradient P (ContinuousLinearMap.id ℝ H) (energyValue I w)
    (fun j => energyGradient I j w) (energyValue_gradient I w) jet
    (val.trans (columnIdentity _).symm) i).trans (columnIdentity _)

/-- Restore the signed X drift of the measured column. The unknown
graph is used only through its value and first Cartesian gradients. -/
theorem m1_mode_x_drift (hn : 2 < n) (κ : ℝ) (I : E →L[ℝ] H) (P : H →L[ℝ] H)
    (w : energyGraph n I) {T : List (Fin n) → Space n → H}
    (jet : IsHilbertSobolevJet 1 T)
    (val : P.compLpL 2 volume (energyValue I w) = jetColumn (T [])) :
    P.compLpL 2 volume (originalDriftForcing I κ (fun _ => 0) w) =
      physicalDriftSource κ (fun _ _ => 0) T [] := by
  exact (measuredDrift hn I P (ContinuousLinearMap.id ℝ H) w κ jet
    ⟨val.trans (columnIdentity _).symm,
      fun i => (m1_mode_gradient I P w jet val i).trans (columnIdentity _).symm⟩).trans
    (columnIdentity _)

end ThermalCrystals.Ground.LiftRegularity
