import ThermalCrystals.Ground.TwoHoleTailPhysicalNativeOrders
import ThermalCrystals.Ground.TwoHoleTailPhysicalYPadClaim

/-! Instantiate the paid data at the same primitive actions as the
physical root. The x family may extend past the last tested y rung. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalChartColumns ConormalInteriorStep

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section

local notation "μ" => (volume : Measure Phys)

/-- Compute both graph inputs with the instance used by the paid chart.
The physical action on the spectator space is the only scalar read needed. -/
private theorem native_y_full_of_readout {F Q K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : AngularChartDomain F Q (Lp K 2 μ) 3} {K₂ top m : ℕ}
    {Z ζ C C₁ C₂ r t b : ℝ} (J : ℕ → G.Mask)
    (A : ∀ j, (J j).ChartForm (ball 0 r) K₂ m 0 C₁ C₂)
    (s : ℕ → ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G)
    (act : Phys → Q → Q → ℂ)
    (data : ∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act)
    (tr : t ≤ r) (tb : t ≤ b)
    (read : ∀ j ≤ top, ∀ x : Phys, ‖x‖ < b → ∀ p q : Q, (A j).action x p q = act x p q) :
    ∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, (s j).F₀.val x = (A j).full x := by
  intro j hj x hx
  have hu : x ∈ (s j).U := by
    rw [(data j hj).region]
    exact ball_subset_ball tr hx
  ext f v
  exact ((data j hj).action x hu f v).trans
    (read j hj x ((mem_ball_zero_iff.mp hx).trans_le tb) (G.spectator f) (G.spectator v)).symm

end

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b r D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) {K L : ℕ → ℝ} (charts : HasPhysicalConormalCharts Q b r D hD K L)

local notation "S" => Λ.supercell l hl
local notation "Groot" => (conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b))

include charts in
theorem physical_native_y_data {Ncol top depth : ℕ} (K₂ : ℕ) (hk : 1 ≤ K₂)
    (Cr Cq : PhysicalChartColumns (ipF := (physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b)))
      (Groot).kinetic Ncol)
    (g : ℕ → Rep n) (d : ∀ j, FirstDerivatives S (g j))
    (sg : ∀ j (π : Equiv.Perm (Fin n)) q, g j (q ∘ π) = g j q)
    (η : ℕ → Phys → ℝ) (sm : ∀ j, ContDiff ℝ ∞ (η j)) (cp : ∀ j, HasCompactSupport (η j))
    {Z ζ Zmax ζmax κmax t c A cS B : ℝ}
    (hZ : Z ≤ Zmax) (hζ : ζ ≤ ζmax) (hκ : C+ζ^2/2 ≤ κmax)
    {χ : ℕ → ℝ → ℝ} (cuts : PhysicalRootCutoffs depth t c χ) (room : top ≤ depth) (ht : 0 < t)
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
    (nnK : ∀ i, 0 ≤ K i) (nnL : ∀ i, 0 ≤ L i) {Cy Md : ℝ} (hCy : 0 ≤ Cy)
    (J₂ : ℕ → (Groot).Mask) (Gy : ∀ j, ConormalChartForm (graph
      (embed (conormalEvaluation Q (2*D)) (mYb b))) (s j).U) :
    let J := fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (η j) (sm j) (cp j)
    let vel := fun j => conormalVelocity Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (η j) (sm j) (cp j)
    let C₁ := (2*D)*(2*conormalJetCap K K₂ + conormalJetCap L K₂)
    let C₂ := (2*D)*conormalJetCap L K₂
    PhysicalYPadClaim (F := ↥(graph (embed (conormalEvaluation Q (2*D)) (mYb b))))
      (ipF := physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b))
      (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' S n)
      Groot Cr Cq J vel J₂ χ s Gy K₂ top Z ζ (C+ζ^2/2) Zmax ζmax κmax C₁ C₂ Cy Md r t B c := by
  intro J vel C₁ C₂
  letI ip : InnerProductSpace ℂ ↥(graph (embed (conormalEvaluation Q (2*D)) (mYb b))) :=
    physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b)
  let ch := fun j => charts K₂ (mYb b) subset_rfl (d j) (sg j) (η j) (sm j) (cp j)
  have first := data 0 (Nat.zero_le _)
  have z : 0 ≤ Z := (s 0).hZ.trans_eq first.primary
  have v : 0 ≤ ζ := (s 0).hζ.trans_eq first.secondary
  have k : 0 ≤ C+ζ^2/2 := (s 0).hκ.trans_eq first.shift
  have norming := supportedChart_norming (conormalEvaluation Q (2*D))
    (conormalEvaluation_injective Q (conormalAlpha_pos hD)) (mYb b)
  have hK : 0 ≤ conormalJetCap K K₂ := Finset.sum_nonneg fun i _ => nnK i
  have hL : 0 ≤ conormalJetCap L K₂ := Finset.sum_nonneg fun i _ => nnL i
  have hα := (conormalAlpha_pos hD).le
  let symbol : ∀ j, (J j).ChartForm (ball 0 r) K₂ (n*3) 0 C₁ C₂ :=
    fun j => (ch j).choose
  let act : Phys → ↥(supported Q.Carrier (mYb b)) → ↥(supported Q.Carrier (mYb b)) → ℂ :=
    fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
  have onChart := native_y_full_of_readout
    (F := ↥(graph (embed (conormalEvaluation Q (2*D)) (mYb b)))) (ipF := ip)
    (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' S n)
    (G := Groot) (K₂ := K₂) (top := top) (m := n*3)
    (Z := Z) (ζ := ζ) (C := C) (C₁ := C₁) (C₂ := C₂) (r := r) (t := t) (b := b)
    J symbol s act data tr tb
  have same := onChart (fun j _ => (ch j).choose_spec.1)
  refine physical_y_pad_claim (ipF := ip) (F := ↥(graph (embed (conormalEvaluation Q (2*D)) (mYb b))))
    (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' S n) (G := Groot)
    Cr Cq ⟨z,hZ⟩ ⟨v,hζ⟩ ⟨k,hκ⟩ norming J vel J₂ symbol
    (mul_nonneg hα (add_nonneg (mul_nonneg zero_le_two hK) hL)) (mul_nonneg hα hL)
    hk hCy cuts room ht tr small s (fun j hj => (data j hj).region) same ?_ ?_ ?_ Gy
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
