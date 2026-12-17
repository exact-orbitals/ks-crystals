import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleActions
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleCharge
import ThermalCrystals.Ground.TwoHoleTailPhysicalFirstCaps

/-! The correction mass of the selected row on an admissible slot.
Use the unshifted wider root for the two-step spectator term and
the two distinct first families for the single-step terms. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace (Lp K 2 μ)]

local notation "H" => Lp K 2 μ

/-- The cap A only uses preselected constants. No energy of Cij
is used among the source bounds. -/
theorem physical_double_slot_cap (G : AngularChartDomain F Q H 3)
    {Ncol j₀ m₀ N top K₂ : ℕ} (hK₂ : m₀+2+j₀ ≤ K₂)
    (Cr Ci Cj Cij : ConormalChartColumns G.kinetic Ncol)
    (J : ℕ → G.Mask) (Jh Jk Jhk : ℕ → F →L[ℂ] F)
    {χ : ℕ → ℝ → ℝ} {t c₀ Rb : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ)
    (room : 2*N+2 ≤ top) (tr : t ≤ Rb)
    {ε δ E₀ E₁ Bd α : ℝ} (hε : 0 < ε) (he : ε < 1/4) (hδ : 0 < δ)
    (e₀ : 0 ≤ E₀) (e₁ : 0 ≤ E₁) (hBd : 0 ≤ Bd) (emb : ‖G.embed‖^2 ≤ α)
    (norming : ∀ f, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i, ‖G.dy i f‖^2)
    (dom : ∀ j ≤ 2*N+2, ∀ a f, ‖χ j a • Jh j f‖^2 ≤
      Bd * ‖χ (j+1) a • (J (j+1)).full f‖^2)
    (dom₂ : ∀ j ≤ 2*N+2, ∀ a f, ‖χ j a • Jhk j f‖^2 ≤
      Bd * ‖χ (j+1) a • (J (j+1)).full f‖^2)
    (root : PhysicalWiderRoot G J χ Cr.column j₀ m₀ N ε δ E₀)
    (other : PhysicalWiderRoot G J χ Cj.column j₀ m₀ N ε δ E₁)
    (base : PhysicalFirstPayments G J Jk χ Ci.column (G.kinetic.compLp (Cij.column []))
      j₀ m₀ N ε δ (physicalFirstCap E₁ Bd α m₀))
    (j : ℕ) (hj : j ≤ 2*N+2) (w : List ConormalGenerator) (st : ConormalStage)
    (hw : w.length ≤ j₀) (hs : st.slot ≤ m₀+2)
    {U : Set Phys} (sub : ball (0:Phys) t ⊆ U) (Gi Gj Ghat : ConormalChartForm F U)
    (Bi Bj B₀ : F →L⋆[ℂ] F →L[ℂ] ℂ) (Z c d : ℝ) (T R' : F →L[ℂ] F)
    {ζ ζmax Cy Cy₂ B : ℝ} (hζ : 0 ≤ ζ) (hz : ζ ≤ ζmax)
    (hc : 0 ≤ Cy) (hc₂ : 0 ≤ Cy₂) (hb : 0 ≤ B)
    (corr : ProductChartGraph 3 F H →L⋆[ℂ] ℂ)
    (read : PhysicalCorrectionRead Cr Ci Cj Gi Gj Ghat Bi Bj
      (physicalMixedForm B₀ c d ζ T R') Z w corr)
    (jets : ∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f v,
      ‖iteratedFDeriv ℝ i (fun y => Gi.val y f v) x‖ ≤ Cy * ‖f‖ * ‖v‖)
    (jets₂ : ∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f v,
      ‖iteratedFDeriv ℝ i (fun y => Ghat.val y f v) x‖ ≤ Cy₂ * ‖f‖ * ‖v‖)
    (V : Fin 3 → Lp F 2 μ) (wide : ∀ i, ‖V i‖^2 ≤ E₁) :
    let A := max (physicalFirstCap E₀ Bd α m₀) (physicalFirstCap E₁ Bd α m₀)
    let P := (J j).full
    let W := (J (j+1)).value.comp G.kinetic
    let slotWeight := fun r => angularWeight (st.lemA ε) δ r * χ j r
    (∀ x ∈ ball (0:Phys) t, ∀ f v, Gi.val x (P (P f)) v = Gi.val x (P f) (Jh j v)) →
    (∀ x ∈ ball (0:Phys) t, ∀ f v, Ghat.val x (P (P f)) v = Ghat.val x (P f) (Jhk j v)) →
    DriftPayment H Bj P (Jk j) W ζmax 1 B → DriftPayment H Bi P (Jh j) W ζmax 1 B →
    (∀ᵐ x ∂μ,
      let f := angularTail st.lemK (Cij.column w) x
      let v := angularTail st.lemK (Cr.column w) x
      let p := (slotWeight ‖x‖)^2 • P (P f)
      ‖(c*d) • (B₀ p (T v) - B₀ (R' p) v)‖ ≤
        32 * ‖(slotWeight ‖x‖) • P f‖ * Real.sqrt (∑ i, ‖V i x‖^2)) →
    physicalTestYd corr P (angularTail st.lemK (Cij.column w)) slotWeight ≤
      physicalDoubleCharge w st.lemK Rb Cy Cy₂ ζmax B A := by
  intro A P W slotWeight move move₂ pj pi point
  obtain ⟨Lj, Dj, Li, Di, Lij, Dij, rj, ri, rij, eq⟩ := read
  have mem : ∀ i, MemLp (fun x : Phys => χ i ‖x‖) ⊤ μ := fun i =>
    (cuts.smooth i).continuous.memLp_top_of_hasCompactSupport (cuts.compact i) μ
  have gj := physical_wider_source_caps G J χ Cj.column hε he hδ e₁ hBd emb norming
    Jh cuts.meas mem cuts.nest dom other j hj w st hw hs
  have gr := physical_wider_source_caps G J χ Cr.column hε he hδ e₀ hBd emb norming
    Jhk cuts.meas mem cuts.nest dom₂ root j hj w st hw hs
  have l₀ : physicalFirstCap E₀ Bd α m₀ ≤ A := le_max_left _ _
  have l₁ : physicalFirstCap E₁ Bd α m₀ ≤ A := le_max_right _ _
  have hA : 0 ≤ A := (physicalFirstCap_nonneg e₁ Bd α m₀).trans l₁
  have order : max st.lemK 1 + w.length ≤ K₂ := by
    have := lemK_le_slot st
    omega
  have stage := stage_hyps st hε he
  have inside := cuts.inside j (hj.trans room)
  rw [eq]
  exact physical_double_charge Cr Ci Cj Cij Gi Gj Ghat Bi Bj B₀ Z c d T R' w
    Lj Dj Li Di Lij Dij hζ hz rj ri rij order (cuts.nonneg j) (inside.le.trans tr)
    isOpen_ball (convex_ball ..) sub (fun _ hx => (mem_ball_zero_iff.mp hx).le.trans tr)
    (closedBall_subset_ball inside) hc hc₂ hb P (Jh j) (Jk j) (Jhk j) W
    jets move jets₂ move₂ pj pi stage.1 he hδ stage.2.2 (χ j)
    (cuts.smooth j) (cuts.compact j) (cuts.vanish j) hA
    (fun s h => (gj.1 s h).trans ((le_max_left _ _).trans ((le_max_right _ _).trans l₁)))
    (fun s h => (gr.1 s h).trans ((le_max_left _ _).trans ((le_max_right _ _).trans l₀)))
    ((base.2.2 j hj w st hw hs).trans l₁)
    (gj.2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans l₁)))
    V (fun i => (wide i).trans ((le_max_left _ _).trans l₁)) point

end ThermalCrystals.Ground.ColumnEngine
