import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleSourceRow
import ThermalCrystals.Ground.TwoHoleTailPhysicalPackage

/-! Pay each of the three spectator actions with its own moved
mask. Use a common mass cap only after the three estimates. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

private theorem source_sum_cap {α : Type} (l : List α) (f : α → ℝ) (A : ℝ)
    (each : ∀ s ∈ l, f s ≤ A) : (l.map f).sum ≤ (l.length:ℝ) * A := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (each s (List.mem_cons_self ..))
      (ih (fun u hu => each u (List.mem_cons_of_mem _ hu)))).trans_eq (by ring)

def physicalKernelCost (word : List ConormalGenerator) (k : ℕ) (Rb Cy : ℝ) : ℝ :=
  ((ySources word).map (ySourceConst k Rb)).sum * (Cy + 2*Cy)

theorem physicalKernelCost_nonneg (word : List ConormalGenerator) (k : ℕ) {Rb Cy : ℝ}
    (hr : 0 ≤ Rb) (hc : 0 ≤ Cy) : 0 ≤ physicalKernelCost word k Rb Cy := by
  refine mul_nonneg (List.sum_nonneg ?_) (add_nonneg hc (mul_nonneg zero_le_two hc))
  simp only [List.mem_map]
  rintro _ ⟨s, _, rfl⟩
  exact ySourceConst_nonneg k hr s

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {E : F →L[ℂ] H} {N : ℕ} {U : Set Phys}

/-- Instantiate at (Ci, Gj, Jk), (Cj, Gi, Jh) and (Cr, Ghat, Jtot).
Each cap includes the lower Taylor projections in yMass. -/
theorem physical_kernel_action_bound
    (C : ConormalChartColumns E N) (G : ConormalChartForm F U)
    (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (Z : ℝ) (word : List ConormalGenerator)
    (L D : ProductChartGraph 3 F H →L⋆[ℂ] ℂ) (read : PhysicalSourceRead C G B Z word L D)
    {k K₂ : ℕ} (order : max k 1 + word.length ≤ K₂)
    {Rb R : ℝ} (hr : 0 ≤ R) (hrb : R ≤ Rb) {O : Set Phys}
    (op : IsOpen O) (conv : Convex ℝ O) (sub : O ⊆ U)
    (ball : ∀ x ∈ O, ‖x‖ ≤ Rb) (inside : closedBall (0:Phys) R ⊆ O)
    {Cy : ℝ} (hc : 0 ≤ Cy) (J J₂ : F →L[ℂ] F)
    (jets : ∀ i ≤ K₂, ∀ x ∈ O, ∀ f w, ‖iteratedFDeriv ℝ i (fun y => G.val y f w) x‖ ≤
      Cy * ‖f‖ * ‖w‖)
    (move : ∀ x ∈ O, ∀ f w, G.val x (J (J f)) w = G.val x (J f) (J₂ w))
    {a ε δ : ℝ} (ha : 0 ≤ a) (he : ε < 1/4) (hδ : 0 < δ)
    (stage : k = 0 ∨ a = angularExponent k ε)
    (χ : ℝ → ℝ) (mem : MemLp (fun x : Phys => χ ‖x‖) ⊤ μ) (out : ∀ r > R, χ r = 0)
    {A Y : ℝ} (paid : ∀ s ∈ ySources word, yMass J₂ χ a δ ε k (C.column s.column) ≤ A)
    (cap : ((ySources word).length:ℝ)*A ≤ Y)
    (u : Lp F 2 μ) (t : ProductChartGraph 3 F H)
    (test : ⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖ * χ ‖x‖)^2 • J (J (angularTail k u x))) :
    ‖L t‖ ≤ physicalKernelCost word k Rb Cy *
      Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * χ ‖x‖) • J (angularTail k u x)‖^2) *
      Real.sqrt Y := by
  have off : ∀ᵐ x ∂μ, x ∉ U → t.1 x = 0 := by
    filter_upwards [test] with x hx hu
    have large : R < ‖x‖ :=
      lt_of_not_ge fun h => hu (sub (inside (mem_closedBall_zero_iff.mpr h)))
    rw [hx, out _ large]
    simp
  have zero : (0:Phys) ∈ O := inside (mem_closedBall_self hr)
  have hk : max k 1 ≤ K₂ := (Nat.le_add_right _ _).trans order
  have nn : 0 ≤ 2*Cy := mul_nonneg zero_le_two hc
  let S : AngularChartIncrement F O k (2*Cy) :=
    kernelIncrement G op sub zero k K₂ hk hc le_rfl jets
  have raw := ySource_bound word k (hr.trans hrb) E C op conv sub zero ball hr hrb inside G Z hc nn
    (kernel_gjets G order jets) (G.val 0) (kernel_hfr G zero hc le_rfl jets) S
    (zeroIncrement O k nn) (fun x _ => kernel_split G op sub zero k K₂ hk hc le_rfl jets nn x)
    J J₂ (kernel_frozen_move G zero J J₂ move)
    (kernel_increment_move G op sub zero k K₂ hk hc le_rfl jets nn J J₂ move)
    ha he hδ stage χ mem out u t test
  have upper := (source_sum_cap (ySources word)
    (fun s => yMass J₂ χ a δ ε k (C.column s.column)) A paid).trans cap
  rw [read.1 t off]
  exact raw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt upper)
    (mul_nonneg (physicalKernelCost_nonneg word k (hr.trans hrb) hc) (Real.sqrt_nonneg _)))

end ThermalCrystals.Ground.ColumnEngine
