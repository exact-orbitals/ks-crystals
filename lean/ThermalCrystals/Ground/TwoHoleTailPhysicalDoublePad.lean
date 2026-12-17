import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleYData
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleActions
import ThermalCrystals.Ground.TwoHoleTailPhysicalPlateau

/-! Transport the four physical tests into the exact pad row. Keep
the same selected correction in its mass and in the three readouts. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns ConormalInteriorStep TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {G : AngularChartDomain F Q (Lp K 2 μ) 3} {Ncol K₂ top m : ℕ}
    {Z ζ C Zmax ζmax κmax C₁ C₂ Cy r t B c : ℝ}

/-- Keep the reverse order S' (T' a) when reading the physical row
through its native mask and the exact velocity of the chart. -/
theorem physical_double_readout_zero (s : ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G)
    (J : G.Mask) {U : Set Phys} {act : Phys → Q → Q → ℂ}
    (data : s.PhysicalReadout J U s.χ Z ζ C act)
    (u : Lp F 2 μ) (S' T' : F →L[ℂ] F)
    (zero : ∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ s.U →
      let a := s.J.full (s.J.full f)
      let src := s.physicalTestRow u ψ
      src a = 0 ∧ src (S' a) = 0 ∧ src (T' a) = 0 ∧ src (S' (T' a)) = 0) :
    ∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ s.U →
      let a := J.full (J.full f)
      let D := angularTransverseForm G.kinetic G.dy
        ((radialVelocity 0).comp (ContinuousLinearMap.pi G.dy)) ζ (C+ζ^2/2)
      let src := tagFormRow G.kinetic Z (s.F₀.addConstant s.openU D).val u ψ
      src a = 0 ∧ src (S' a) = 0 ∧ src (T' a) = 0 ∧ src (S' (T' a)) = 0 := by
  have hd : s.vel.derivative = (radialVelocity 0).comp (ContinuousLinearMap.pi G.dy) := by
    change s.vel.row.comp (ContinuousLinearMap.pi G.dy) = _
    rw [data.velocity]
  intro f ψ hs hc hu
  have row := zero f ψ hs hc hu
  unfold physicalTestRow fullForm at row
  rw [hd, data.primary, data.secondary, data.shift, data.mask] at row
  exact row

/-- Change the velocity on one scalar test before adjoining any word sums. -/
private theorem double_pad_radial_test (s : ConormalInteriorStep G) (J : G.Mask)
    (v : J.Velocity) (hv : v.row = radialVelocity 0) (Z ζ κ : ℝ)
    (u : Lp F 2 μ) (ψ : Phys → ℝ) (f : F) :
    tagFormRow G.kinetic Z (s.F₀.addConstant s.openU
      (angularTransverseForm G.kinetic G.dy v.derivative ζ κ)).val u ψ f =
    tagFormRow G.kinetic Z (s.F₀.addConstant s.openU
      (angularTransverseForm G.kinetic G.dy
        ((radialVelocity 0).comp (ContinuousLinearMap.pi G.dy)) ζ κ)).val u ψ f := by
  have hd : v.derivative = (radialVelocity 0).comp (ContinuousLinearMap.pi G.dy) := by
    change v.row.comp (ContinuousLinearMap.pi G.dy) = _
    rw [hv]
  rw [hd]

variable [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace (Lp K 2 μ)]

/-- The correction is selected for all legal words before a slot
or angular regularizer is chosen. Take J₂ to be the shifted j-mask. -/
theorem physical_double_pad (Cr : ConormalChartColumns G.kinetic Ncol)
    (hZ : Z ≤ Zmax) (hζ : ζ ≤ ζmax) (hκ : C+ζ^2/2 ≤ κmax)
    (norming : ∀ f : F, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i : Fin 3, ‖(G.dy i f : Lp K 2 μ)‖^2)
    (J : ℕ → G.Mask) (vel : ∀ j, (J j).Velocity) (J₂ : ℕ → F →L[ℂ] F)
    (A : ∀ j, (J j).ChartForm (ball 0 r) K₂ m 0 C₁ C₂)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hK₂ : 1 ≤ K₂) (hCy : 0 ≤ Cy)
    {χ : ℕ → ℝ → ℝ} {depth : ℕ} (cuts : PhysicalRootCutoffs depth t c χ) (room : top ≤ depth)
    (ht : 0 < t) (tr : t ≤ r) (small : t ≤ 1)
    (s : ℕ → ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G) (act : Phys → Q → Q → ℂ)
    (data : ∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act)
    (radial : ∀ j ≤ top, (vel j).row = radialVelocity 0)
    (same : ∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, (s j).F₀.val x = (A j).full x)
    (form : ∀ j ≤ top, ∀ f : Q, (∑ i : Fin m, ‖((A j).derivative i f : Lp K 2 μ)‖^2) ≤
      B * ‖(J (j+1)).value (G.embed f)‖^2)
    (der : ∀ j ≤ top, ∀ (i : Fin 3) (h : Lp K 2 μ), ‖(J j).derivative i h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (val : ∀ j ≤ top, ∀ h : Lp K 2 μ, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (Gi Gj Ghat : ∀ j, ConormalChartForm F (ConormalInteriorStep.U
      (F := F) (Q := Q) (H := Lp K 2 μ) (G := G) (s j)))
    (jets : ∀ j ≤ top, ∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f h,
      ‖iteratedFDeriv ℝ i (fun y => (Gj j).val y f h) x‖ ≤ Cy * ‖f‖ * ‖h‖)
    (move : ∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, ∀ f h,
      (Gj j).val x ((J j).full ((J j).full f)) h = (Gj j).val x ((J j).full f) (J₂ j h))
    (Bi Bj Bij : F →L⋆[ℂ] F →L[ℂ] ℂ) (c₁ c₂ : ℝ)
    (S S' T T' : F →L[ℂ] F) (L M : (Lp K 2 μ) →L[ℂ] (Lp K 2 μ))
    (hS : ∀ w, G.kinetic (S w) = L (G.kinetic w)) (hT : ∀ w, G.kinetic (T w) = M (G.kinetic w))
    (adjS : ∀ a w, ⟪G.kinetic a, G.kinetic (S w)⟫_ℂ = ⟪G.kinetic (S' a), G.kinetic w⟫_ℂ)
    (adjT : ∀ a w, ⟪G.kinetic a, G.kinetic (T w)⟫_ℂ = ⟪G.kinetic (T' a), G.kinetic w⟫_ℂ) :
    let D := angularTransverseForm G.kinetic G.dy
      ((radialVelocity 0).comp (ContinuousLinearMap.pi G.dy)) ζ (C+ζ^2/2)
    let Fm := fun j => (s j).F₀.addConstant (s j).openU D
    let Hi := fun j => yQuotientChartForm (s j).openU (Fm j) c₁ S S'
    let Hj := fun j => yQuotientChartForm (s j).openU (Fm j) c₂ T T'
    let Hij := fun j => yQuotientChartForm (s j).openU (Hi j) c₂ T T'
    let Ci := Cr.quotient c₁ S L hS
    let Cj := Cr.quotient c₂ T M hT
    let Cij := Ci.quotient c₂ T M hT
    (∀ j ≤ top, ∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ (s j).U →
      let a := (s j).J.full ((s j).J.full f)
      let src := (s j).physicalTestRow (Cr.column []) ψ
      src a = 0 ∧ src (S' a) = 0 ∧ src (T' a) = 0 ∧ src (S' (T' a)) = 0) →
    (∀ j ≤ top, ∀ f y v, (Hi j).val y ((J j).full ((J j).full f)) v =
      ((Gi j).addConstant (s j).openU Bi).val y ((J j).full ((J j).full f)) v) →
    (∀ j ≤ top, ∀ f y v, (Hj j).val y ((J j).full ((J j).full f)) v =
      ((Gj j).addConstant (s j).openU Bj).val y ((J j).full ((J j).full f)) v) →
    (∀ j ≤ top, ∀ f y v, (Hij j).val y ((J j).full ((J j).full f)) v =
      ((Ghat j).addConstant (s j).openU Bij).val y ((J j).full ((J j).full f)) v) →
    ∃ P : YPadData G Ci Cij K₂ top Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) 1 r B c,
      P.J = J ∧ P.J₂ = J₂ ∧ P.χ = χ ∧
      ∃ corr : ℕ → List ConormalGenerator → (ProductChartGraph 3 F (Lp K 2 μ) →L⋆[ℂ] ℂ),
        (∀ j w k a δ, P.Yd j w k a δ =
          physicalTestYd (corr j w) (J j).full (angularTail k (Cij.column w))
            (fun x => angularWeight a δ x * χ j x)) ∧
        ∀ j ≤ top, ∀ w : List ConormalGenerator, w.length < Ncol →
          PhysicalCorrectionRead Cr Ci Cj (Gi j) (Gj j) (Ghat j) Bi Bj Bij Z w (corr j w) := by
  intro D Fm Hi Hj Hij Ci Cj Cij zero ai aj aij
  have bound (j : ℕ) (hj : j ≤ top) : ∀ x ∈ (s j).U, ‖x‖ ≤ r := by
    rw [(data j hj).region]
    exact fun _ hx => (mem_ball_zero_iff.mp hx).le
  have inj : Function.Injective G.kinetic := G.embed_inj.comp G.spec_inj
  have actions := physical_double_actions inj Cr top (fun j => (s j).U)
    (fun j => (s j).openU) bound Z c₁ c₂ (fun j => (s j).F₀) (fun _ => D)
    (fun j => (J j).full) S S' T T' L M hS hT adjS adjT Gi Gj Ghat Bi Bj Bij
    (fun j hj => physical_double_readout_zero (s j) (J j) (data j hj) (Cr.column []) S' T' (zero j hj))
    ai aj aij
  have first := data 0 (Nat.zero_le _)
  have z := (s 0).hZ.trans_eq first.primary
  have v := (s 0).hζ.trans_eq first.secondary
  have k := (s 0).hκ.trans_eq first.shift
  refine actions.elim fun corr rows => ?_
  have result := physical_double_y_data (G := G) (top := top) Ci Cij ⟨z, hZ⟩ ⟨v, hζ⟩ ⟨k, hκ⟩
    norming J vel J₂ A h₁ h₂ hK₂ hCy cuts room ht tr small s (fun j hj => (data j hj).region)
    same form der val Gj jets move corr rows.1
    (fun j hj w hw φ hs hc hu f =>
      (double_pad_radial_test (G := G) (s j) (J j) (vel j) (radial j hj)
        Z ζ (C+ζ^2/2) (Cij.column w) φ ((J j).full ((J j).full f))).trans
          (rows.2.1 j hj w hw φ hs hc hu f))
  exact result.elim fun P fields =>
    ⟨P, fields.1, fields.2.1, fields.2.2.1, corr, fields.2.2.2, rows.2.2⟩

end ThermalCrystals.Ground.ColumnEngine
