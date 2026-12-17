import ThermalCrystals.Ground.TwoHoleTailPhysicalPaidDriftRow
import ThermalCrystals.Ground.TwoHoleTailPhysicalReversePlateau

/-! The paid quotient row with the chart's physical mask, velocity and charges. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

open TransverseDomain ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section Chart

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : AngularChartDomain F Q H 3} {N : ℕ}

/-- The masked row and its price depend on the velocity only through the derivative.
Keeping this argument separate lets us replace the mask without a dependent cast. -/
def PaidRungTerms (s : ConormalInteriorStep G) (Cr C : ConormalChartColumns G.kinetic N)
    (J : G.Mask) (d : F →L[ℂ] H) (Gy : ConormalChartForm F s.U)
    (J₂ : F →L[ℂ] F) (wide : G.Mask) (χ : ℝ → ℝ) (Z ζ κ Md : ℝ) : Prop :=
    ∃ corr : List ConormalGenerator → (ProductChartGraph 3 F H →L⋆[ℂ] ℂ),
      (∀ (word : List ConormalGenerator) (k : ℕ) (a δ : ℝ), 0 < δ → ∀ t : ProductChartGraph 3 F H,
        (⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖ * χ ‖x‖)^2 •
          J.full (J.full (angularTail k (C.column word) x))) →
        ‖corr word t‖ ≤ Md *
          Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * χ ‖x‖) •
            J.full (angularTail k (C.column word) x)‖^2) *
          Real.sqrt (driftMass J₂ (wide.value.comp G.kinetic) χ a δ k (Cr.column word))) ∧
      ∀ word : List ConormalGenerator, word.length < N →
        ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ s.U → ∀ f,
        tagFormRow G.kinetic Z (s.F₀.addConstant s.openU
            (angularTransverseForm G.kinetic G.dy d ζ κ)).val (C.column word) φ (J.full (J.full f)) =
          ((conormalWordSources word).map (fun t =>
            C.term s.F₀ Z t φ (J.full (J.full f)))).sum +
          ((ySources word).map (fun t => Cr.term Gy Z t φ (J.full (J.full f)))).sum +
          corr word (realChartTensor G.kinetic hs hc (J.full (J.full f)))

private theorem paid_for_chart [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace H]
    (s : ConormalInteriorStep G) (Cr : ConormalChartColumns G.kinetic N)
    (c : ℝ) (S S' : F →L[ℂ] F) (Lk : H →L[ℂ] H)
    (hES : ∀ w, G.kinetic (S w) = Lk (G.kinetic w))
    (hk : ∀ a w, ⟪G.kinetic a, G.kinetic (S w)⟫_ℂ = ⟪G.kinetic (S' a), G.kinetic w⟫_ℂ)
    (row : s.Row (Cr.column []))
    (reverse : ∀ f (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s.U →
      tagFormRow G.kinetic s.Z s.fullForm.val (Cr.column []) φ (S' (s.J.full (s.J.full f))) = 0)
    (Gy : ConormalChartForm F s.U) (Bf : F →L⋆[ℂ] F →L[ℂ] ℂ)
    (J : G.Mask) (d : F →L[ℂ] H) (Z ζ κ : ℝ)
    (hJ : s.J = J) (hd : s.vel.derivative = d) (hZ : s.Z = Z) (hζ : s.ζ = ζ) (hκ : s.κ = κ)
    (agree : ∀ f y z, (yQuotientChartForm s.openU (s.F₀.addConstant s.openU
      (angularTransverseForm G.kinetic G.dy d ζ κ)) c S S').val y (J.full (J.full f)) z =
        (Gy.addConstant s.openU Bf).val y (J.full (J.full f)) z)
    (J₂ : F →L[ℂ] F) (wide : G.Mask) {ζmax Cη B : ℝ}
    (paid : DriftPayment H Bf J.full J₂ (wide.value.comp G.kinetic) ζmax Cη B)
    (hn : 0 ≤ physicalDriftCost ζmax Cη B)
    (χ : ℝ → ℝ) (sm : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
    (cp : HasCompactSupport (fun x : Phys => χ ‖x‖)) {radius : ℝ}
    (vanish : ∀ r > radius, χ r = 0) (inside : closedBall (0:Phys) radius ⊆ s.U) :
    PaidRungTerms s Cr (Cr.quotient c S Lk hES) J d Gy J₂ wide χ Z ζ κ
      (physicalDriftCost ζmax Cη B) := by
  subst J d Z ζ κ
  exact physical_paid_drift_row s Cr c S S' Lk hES hk row reverse Gy Bf agree J₂ wide
    paid hn χ sm cp vanish inside

end Chart

variable {G : AngularChartDomain F Q (Lp K 2 μ) 3} {N : ℕ}

/-- One correction functional is shared by the tensor equation and the
squared-test estimate. Its mass uses the literal next kinetic gate. -/
def PhysicalPaidRung (s : ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G)
    (Cr C : ConormalChartColumns G.kinetic N) (J : G.Mask) (v : J.Velocity)
    (Gy : ConormalChartForm F (ConormalInteriorStep.U
      (F := F) (Q := Q) (H := Lp K 2 μ) (G := G) s)) (J₂ : F →L[ℂ] F) (wide : G.Mask)
    (χ : ℝ → ℝ) (Z ζ κ Md : ℝ) : Prop :=
  PaidRungTerms (F := F) (Q := Q) (H := Lp K 2 μ) (G := G) s Cr C J v.derivative Gy J₂ wide χ Z ζ κ Md

theorem physical_paid_rung [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
    (s : ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G) (Cr : ConormalChartColumns G.kinetic N)
    (c : ℝ) (S S' : F →L[ℂ] F) (Lk : (Lp K 2 μ) →L[ℂ] (Lp K 2 μ))
    (hES : ∀ w, G.kinetic (S w) = Lk (G.kinetic w))
    (hk : ∀ a w, ⟪G.kinetic a, G.kinetic (S w)⟫_ℂ = ⟪G.kinetic (S' a), G.kinetic w⟫_ℂ)
    (J : G.Mask) (v : J.Velocity) (hv : v.row = radialVelocity 0)
    {U : Set Phys} {ψ : ℝ → ℝ} {Z ζ C : ℝ} {act : Phys → Q → Q → ℂ}
    (data : s.PhysicalReadout J U ψ Z ζ C act)
    (row : s.Row (Cr.column [])) (reverse : s.PhysicalReverseTest (Cr.column []) S')
    (Gy : ConormalChartForm F (ConormalInteriorStep.U
      (F := F) (Q := Q) (H := Lp K 2 μ) (G := G) s)) (Bf : F →L⋆[ℂ] F →L[ℂ] ℂ)
    (agree : ∀ f y z, (yQuotientChartForm s.openU (s.F₀.addConstant s.openU
      (angularTransverseForm G.kinetic G.dy
        ((radialVelocity 0).comp (ContinuousLinearMap.pi G.dy)) ζ (C+ζ^2/2))) c S S').val y
          (J.full (J.full f)) z = (Gy.addConstant s.openU Bf).val y (J.full (J.full f)) z)
    (J₂ : F →L[ℂ] F) (wide : G.Mask) {ζmax Cη B : ℝ}
    (paid : DriftPayment (Lp K 2 μ) Bf J.full J₂ (wide.value.comp G.kinetic) ζmax Cη B)
    (hn : 0 ≤ physicalDriftCost ζmax Cη B)
    (χ : ℝ → ℝ) (sm : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
    (cp : HasCompactSupport (fun x : Phys => χ ‖x‖)) {radius : ℝ}
    (vanish : ∀ r > radius, χ r = 0) (inside : closedBall (0:Phys) radius ⊆ U) :
    PhysicalPaidRung (F := F) (Q := Q) (K := K) (G := G) s Cr (Cr.quotient c S Lk hES)
      J v Gy J₂ wide χ Z ζ (C+ζ^2/2)
      (physicalDriftCost ζmax Cη B) := by
  let d : F →L[ℂ] Lp K 2 μ := (radialVelocity 0).comp (ContinuousLinearMap.pi G.dy)
  have hd : s.vel.derivative = d := by
    change s.vel.row.comp (ContinuousLinearMap.pi G.dy) = _
    exact congrArg (fun r : (Fin 3 → Lp K 2 μ) →L[ℂ] Lp K 2 μ =>
      r.comp (ContinuousLinearMap.pi G.dy)) data.velocity
  have hvd : v.derivative = d := by
    change v.row.comp (ContinuousLinearMap.pi G.dy) = _
    exact congrArg (fun r : (Fin 3 → Lp K 2 μ) →L[ℂ] Lp K 2 μ =>
      r.comp (ContinuousLinearMap.pi G.dy)) hv
  have sub : closedBall (0:Phys) radius ⊆ s.U := by rw [data.region]; exact inside
  unfold PhysicalPaidRung
  rw [hvd]
  exact paid_for_chart (F := F) (Q := Q) (H := Lp K 2 μ) (G := G) s Cr c S S' Lk hES hk
    row reverse Gy Bf J d Z ζ (C+ζ^2/2) data.mask hd data.primary data.secondary data.shift
    agree J₂ wide paid hn χ sm cp vanish sub

end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep
