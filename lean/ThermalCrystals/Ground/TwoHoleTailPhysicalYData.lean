import ThermalCrystals.Ground.TwoHoleTailPhysicalSourceData

/-! A single physical quotient family on all tested rungs. The fixed
output gate, the shifted test gate and the next gate remain distinct. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {G : AngularChartDomain F Q (Lp K 2 μ) 3} {Ncol K₂ top m : ℕ}
    {Z ζ κ Zmax ζmax κmax C₁ C₂ Cy Md r t B c : ℝ}

/-- Choose once per legal rung, keeping the two uses of the witness together.
Only this abstract proof needs to reduce the choice outside the tested range. -/
private theorem select_paid_rungs {A : Type} [Zero A] {last : ℕ}
    {bound row : ℕ → A → Prop}
    (paid : ∀ j ≤ last, ∃ w : A, bound j w ∧ row j w) :
    ∃ pick : ℕ → A, (∀ j ≤ last, bound j (pick j)) ∧ ∀ j ≤ last, row j (pick j) := by
  let pick (j : ℕ) : A := if hj : j ≤ last then (paid j hj).choose else 0
  have both (j : ℕ) (hj : j ≤ last) : bound j (pick j) ∧ row j (pick j) := by
    unfold pick
    rw [dif_pos hj]
    exact (paid j hj).choose_spec
  exact ⟨pick, fun j hj => (both j hj).1, fun j hj => (both j hj).2⟩

/-- The two kernel inputs are the jet bound through order K₂, including
zero, and movement of the second copy of the mask. The paid rung supplies
the same correction functional for the row and the squared test. -/
theorem physical_y_data (Cr C : ConormalChartColumns G.kinetic Ncol)
    (hZ : 0 ≤ Z ∧ Z ≤ Zmax) (hζ : 0 ≤ ζ ∧ ζ ≤ ζmax) (hκ : 0 ≤ κ ∧ κ ≤ κmax)
    (norming : ∀ f : F, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i : Fin 3, ‖(G.dy i f : Lp K 2 μ)‖^2)
    (J : ℕ → G.Mask) (vel : ∀ j, (J j).Velocity) (J₂ : ℕ → F →L[ℂ] F)
    (A : ∀ j, (J j).ChartForm (ball 0 r) K₂ m 0 C₁ C₂)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hK₂ : 1 ≤ K₂) (hCy : 0 ≤ Cy)
    {χ : ℕ → ℝ → ℝ} {depth : ℕ} (cuts : PhysicalRootCutoffs depth t c χ) (room : top ≤ depth)
    (ht : 0 < t) (tr : t ≤ r) (small : t ≤ 1)
    (s : ℕ → ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G) (region : ∀ j ≤ top, (s j).U = ball 0 r)
    (same : ∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, (s j).F₀.val x = (A j).full x)
    (form : ∀ j ≤ top, ∀ f : Q, (∑ i : Fin m, ‖((A j).derivative i f : Lp K 2 μ)‖^2) ≤
      B * ‖(J (j+1)).value (G.embed f)‖^2)
    (der : ∀ j ≤ top, ∀ (i : Fin 3) (h : Lp K 2 μ), ‖(J j).derivative i h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (val : ∀ j ≤ top, ∀ h : Lp K 2 μ, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (Gy : ∀ j, ConormalChartForm F (ConormalInteriorStep.U
      (F := F) (Q := Q) (H := Lp K 2 μ) (G := G) (s j)))
    (jets : ∀ j ≤ top, ∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f h,
      ‖iteratedFDeriv ℝ i (fun y => (Gy j).val y f h) x‖ ≤ Cy * ‖f‖ * ‖h‖)
    (move : ∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, ∀ f h,
      (Gy j).val x ((J j).full ((J j).full f)) h = (Gy j).val x ((J j).full f) (J₂ j h))
    (paid : ∀ j ≤ top, PhysicalPaidRung (F := F) (Q := Q) (K := K) (G := G)
      (s j) Cr C (J j) (vel j) (Gy j) (J₂ j)
      (J (j+1)) (χ j) Z ζ κ Md) :
    ∃ P : YPadData (F := F) (Q := Q) (H := Lp K 2 μ) (n := 3)
      G Cr C K₂ top Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) Md r B c,
      P.J = J ∧ P.J₂ = J₂ ∧ P.χ = χ ∧
      ∀ j w k a δ, P.Yd j w k a δ =
        driftMass (J₂ j) ((J (j+1)).value.comp G.kinetic) (χ j) a δ k (Cr.column w) := by
  unfold PhysicalPaidRung PaidRungTerms at paid
  refine (select_paid_rungs paid).elim fun corr ready => ?_
  exact physical_source_data (G := G) (Md := Md) Cr C hZ hζ hκ norming J vel J₂ A h₁ h₂ hK₂ hCy cuts room ht tr
    small s region same form der val Gy jets move corr
    (fun j w k a δ => driftMass (J₂ j) ((J (j+1)).value.comp G.kinetic) (χ j) a δ k (Cr.column w))
    (fun _ _ _ _ _ => driftMass_nonneg _ _ _ _ _ _ _) ready.1 ready.2

end ThermalCrystals.Ground.ColumnEngine
