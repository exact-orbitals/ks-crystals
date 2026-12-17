import ThermalCrystals.Ground.TwoHoleTailPhysicalChartColumns
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootOrders
import ThermalCrystals.Ground.TwoHoleTailPhysicalStep
import ThermalCrystals.Ground.PhysicalConormalNorming
import ThermalCrystals.Ground.PhysicalConormalTower

/-! Assemble the fixed Taylor order on the literal physical gate family. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.ColumnEngine

variable {F Q H : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : AngularChartDomain F Q H 3) {Ncol : ℕ} (Cr : ConormalChartColumns G.kinetic Ncol)

/-- Project the root column while the chart's Hilbert structure is in scope. -/
abbrev PhysicalNativeRows (top : ℕ) (s : ℕ → ConormalInteriorStep G) : Prop :=
  ∀ j ≤ top, (s j).Row (Cr.column [])

/-- Keep both literal readouts in the same chart as the columns. -/
abbrev PhysicalNativeResult (K₂ top : ℕ) (Zmax ζmax κmax C₁ C₂ r B c : ℝ)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) : Prop :=
  ∃ P : XPadDataOrders G Cr K₂ top Zmax ζmax κmax 0 C₁ C₂ r B c, P.J = J ∧ P.χ = χ

private theorem native_order_of_steps {K₂ top m : ℕ}
    {Z ζ κ Zmax ζmax κmax C₁ C₂ r t B c : ℝ}
    (hZ : Z ≤ Zmax) (hζ : ζ ≤ ζmax) (hκ : κ ≤ κmax)
    (norming : ∀ f, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i, ‖G.dy i f‖^2)
    (J : ℕ → G.Mask) (vel : ∀ j, (J j).Velocity)
    (A : ∀ j, (J j).ChartForm (ball 0 r) K₂ m 0 C₁ C₂)
    {χ : ℕ → ℝ → ℝ} (cuts : PhysicalRootCutoffs top t c χ) (tr : t ≤ r) (small : t ≤ 1)
    (s : ℕ → ConormalInteriorStep G) (rows : PhysicalNativeRows G Cr top s)
    (steps : ∀ j ≤ top, (s j).J = J j ∧ (s j).vel.row = (vel j).row ∧
      (s j).U = ball 0 r ∧ (s j).Z = Z ∧ (s j).ζ = ζ ∧ (s j).κ = κ ∧
      ∀ x ∈ ball (0 : Phys) t, ∀ f h, (s j).F₀.val x f h =
        (A j).action x (G.spectator f) (G.spectator h))
    (form : ∀ j ≤ top, ∀ f, (∑ i, ‖(A j).derivative i f‖^2) ≤ B * ‖(J (j+1)).value (G.embed f)‖^2)
    (der : ∀ j ≤ top, ∀ i h, ‖(J j).derivative i h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (val : ∀ j ≤ top, ∀ h, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2) :
    PhysicalNativeResult G Cr K₂ top Zmax ζmax κmax C₁ C₂ r B c J χ := by
  obtain ⟨_, _, _, hz, hv, hk, _⟩ := steps 0 (Nat.zero_le _)
  refine ⟨physical_order_root_data (G := G) Cr ⟨(s 0).hZ.trans_eq hz, hZ⟩
    ⟨(s 0).hζ.trans_eq hv, hζ⟩ ⟨(s 0).hκ.trans_eq hk, hκ⟩ norming J vel A
    cuts tr small s ?_ form der val, rfl, rfl⟩
  intro j hj
  obtain ⟨gate, velocity, region, primary, secondary, shift, action⟩ := steps j hj
  exact ⟨gate, velocity, region, primary, secondary, shift, action, rows j hj⟩

end ThermalCrystals.Ground.ColumnEngine

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b r D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) {K L : ℕ → ℝ} (charts : HasPhysicalConormalCharts Q b r D hD K L)

local notation "S" => Λ.supercell l hl
local notation "Groot" => (conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b))

/-- The carrier derivative estimate for the actual action picked by the
chart producer, separated from the choice of native row. -/
theorem physical_order_action_dom (K₂ : ℕ)
    {g g' : Rep n} (d : FirstDerivatives S g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (d' : FirstDerivatives S g') (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π) = g' q)
    {η η' : Phys → ℝ} (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (sm' : ContDiff ℝ ∞ η') (cp' : HasCompactSupport η')
    {A cS : ℝ} (dsum : ∀ q, (∑ i, ∑ j, (d.d i j q)^2) ≤ cS^2 * (g' q)^2)
    (cut : ∀ y, |η y| ≤ A * |η' y|) :
    let ch := charts K₂ (mYb b) subset_rfl d sg η sm cp
    let J' := conormalGate Q (conormalAlpha_pos hD) (mYb b) d' sg' η' sm' cp'
    ∀ f, (∑ i, ‖ch.choose.derivative i f‖^2) ≤ (A*cS)^2 * ‖J'.value ((Groot).embed f)‖^2 := by
  intro ch J' f
  have hder := ch.choose_spec.2.2
  simp_rw [hder]
  exact conormalSpectatorDerivative_sum_dom Q (conormalAlpha_pos hD) (mYb b) d d' sg'
    (sm.continuous.memLp_top_of_hasCompactSupport cp volume) sm' cp' dsum cut f

attribute [local irreducible] graph supported embed conormalEvaluation

include charts in
set_option synthInstance.maxHeartbeats 95000 in
set_option maxHeartbeats 800000 in
/-- The native root readouts and the adjacent pad estimates suffice for
the fixed-order assembly. The two equalities identify the output gates
and scalar cutoffs at every index, including the wider rung. -/
theorem physical_native_order_data {Ncol top : ℕ} (K₂ : ℕ)
    (Cr : PhysicalChartColumns (ipF := (physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b)))
      (Groot).kinetic Ncol)
    (g : ℕ → Rep n) (d : ∀ j, FirstDerivatives S (g j))
    (sg : ∀ j (π : Equiv.Perm (Fin n)) q, g j (q ∘ π) = g j q)
    (η : ℕ → Phys → ℝ) (sm : ∀ j, ContDiff ℝ ∞ (η j)) (cp : ∀ j, HasCompactSupport (η j))
    {Z ζ Zmax ζmax κmax t c A cS B : ℝ}
    (hZ : Z ≤ Zmax) (hζ : ζ ≤ ζmax) (hκ : C+ζ^2/2 ≤ κmax)
    {χ : ℕ → ℝ → ℝ} (cuts : PhysicalRootCutoffs top t c χ)
    (tr : t ≤ r) (tb : t ≤ b) (small : t ≤ 1) (hA : 0 ≤ A)
    (hdc : (A*cS)^2 ≤ B) (hbb : A^2 ≤ B)
    (dsum : ∀ j ≤ top, ∀ q, (∑ i, ∑ k, ((d j).d i k q)^2) ≤ cS^2 * (g (j+1) q)^2)
    (dval : ∀ j ≤ top, ∀ q, |g j q| ≤ 1 * |g (j+1) q|)
    (cut : ∀ j ≤ top, ∀ y, |η j y| ≤ A * |η (j+1) y|)
    (partialCut : ∀ j ≤ top, ∀ i y, |cutoffPartial (η j) i y| ≤ A * |η (j+1) y|)
    (s : ℕ → ConormalInteriorStep Groot)
    (data : ∀ j ≤ top, (s j).PhysicalReadout
      (conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (η j) (sm j) (cp j))
      (ball 0 r) (s j).χ Z ζ C
      (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)))
    (row : PhysicalNativeRows
      (ipF := physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b)) Groot Cr top s) :
    PhysicalNativeResult (ipF := physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b))
      Groot Cr K₂ top Zmax ζmax κmax
      ((2*D)*(2*conormalJetCap K K₂+conormalJetCap L K₂)) ((2*D)*conormalJetCap L K₂) r B c
      (fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (η j) (sm j) (cp j))
      χ := by
  letI : InnerProductSpace ℂ ↥(graph (embed (conormalEvaluation Q (2*D)) (mYb b))) :=
    physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b)
  let J := fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (η j) (sm j) (cp j)
  let vel := fun j => conormalVelocity Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (η j) (sm j) (cp j)
  let ch := fun j => charts K₂ (mYb b) subset_rfl (d j) (sg j) (η j) (sm j) (cp j)
  have norming := supportedChart_norming (conormalEvaluation Q (2*D))
    (conormalEvaluation_injective Q (conormalAlpha_pos hD)) (mYb b)
  refine native_order_of_steps (ipF := physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b))
    Groot Cr hZ hζ hκ norming J vel (fun j => (ch j).choose) cuts tr small s row ?_ ?_ ?_ ?_
  · intro j hj
    have a := data j hj
    refine ⟨a.mask, a.velocity, a.region, a.primary, a.secondary, a.shift, ?_⟩
    intro x hx f h
    have hu : x ∈ (s j).U := by rw [a.region]; exact ball_subset_ball tr hx
    exact (a.action x hu f h).trans
      ((ch j).choose_spec.1 x ((mem_ball_zero_iff.mp hx).trans_le tb) _ _).symm
  · intro j hj f
    exact (physical_order_action_dom Q hD charts K₂ (d j) (sg j) (d (j+1)) (sg (j+1))
      (sm j) (cp j) (sm (j+1)) (cp (j+1)) (dsum j hj) (cut j hj) f).trans
      (mul_le_mul_of_nonneg_right hdc (sq_nonneg _))
  · intro j hj i v
    exact (conormalGate_derivative_dom Q (conormalAlpha_pos hD) (mYb b)
      (d j) (sg j) (d (j+1)) (sg (j+1)) (sm j) (cp j) (sm (j+1)) (cp (j+1))
      hA (dval j hj) (partialCut j hj) i v).trans
      (mul_le_mul_of_nonneg_right (by rw [mul_one]; exact hbb) (sq_nonneg _))
  · intro j hj v
    exact (conormalGate_value_dom Q (conormalAlpha_pos hD) (mYb b)
      (d j) (sg j) (d (j+1)) (sg (j+1)) (sm j) (cp j) (sm (j+1)) (cp (j+1))
      hA (dval j hj) (cut j hj) v).trans
      (mul_le_mul_of_nonneg_right (by rw [mul_one]; exact hbb) (sq_nonneg _))

end ThermalCrystals.Ground.GroundCell
