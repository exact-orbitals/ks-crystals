import ThermalCrystals.Ground.TwoHoleTailPhysicalSourceData
import ThermalCrystals.Ground.TwoHoleTailPhysicalTestRatio

/-! Feed one ordinary kernel and the signed five-action correction
to the existing paid pad constructor. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns ConormalInteriorStep
open private drift_weight_mem from ThermalCrystals.Ground.TwoHoleTailPhysicalPaidDrift

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {G : AngularChartDomain F Q (Lp K 2 μ) 3} {Ncol K₂ top m : ℕ}
    {Z ζ κ Zmax ζmax κmax C₁ C₂ Cy r t B c : ℝ}

/-- Use Cr = Ci, C = Cij, Gy = Gj and J₂ = Jk. The correction
from physical_source_correction is Dj + Li + Di − (Lij + Dij).
Its mass is exact for all tests, with coefficient 1. -/
theorem physical_double_y_data (Cr C : ConormalChartColumns G.kinetic Ncol)
    (hZ : 0 ≤ Z ∧ Z ≤ Zmax) (hζ : 0 ≤ ζ ∧ ζ ≤ ζmax) (hκ : 0 ≤ κ ∧ κ ≤ κmax)
    (norming : ∀ f : F, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i : Fin 3, ‖(G.dy i f : Lp K 2 μ)‖^2)
    (J : ℕ → G.Mask) (vel : ∀ j, (J j).Velocity) (J₂ : ℕ → F →L[ℂ] F)
    (A : ∀ j, (J j).ChartForm (ball 0 r) K₂ m 0 C₁ C₂)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hK₂ : 1 ≤ K₂) (hCy : 0 ≤ Cy)
    {χ : ℕ → ℝ → ℝ} {depth : ℕ} (cuts : PhysicalRootCutoffs depth t c χ) (room : top ≤ depth)
    (ht : 0 < t) (tr : t ≤ r) (small : t ≤ 1)
    (s : ℕ → ConormalInteriorStep G) (region : ∀ j ≤ top, (s j).U = ball 0 r)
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
    (corr : ℕ → List ConormalGenerator → (ProductChartGraph 3 F (Lp K 2 μ) →L⋆[ℂ] ℂ))
    (value : ∀ j ≤ top, ∀ w, PhysicalValueAction (s j).U (corr j w))
    (equation : ∀ j ≤ top, ∀ w : List ConormalGenerator, w.length < Ncol →
      ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
        tsupport φ ⊆ (s j).U → ∀ f,
        tagFormRow G.kinetic Z ((s j).F₀.addConstant (s j).openU
          (angularTransverseForm G.kinetic G.dy (vel j).derivative ζ κ)).val (C.column w) φ
            ((J j).full ((J j).full f)) =
          ((conormalWordSources w).map (fun q =>
            C.term (s j).F₀ Z q φ ((J j).full ((J j).full f)))).sum +
          ((ySources w).map (fun q => Cr.term (Gy j) Z q φ ((J j).full ((J j).full f)))).sum +
          corr j w (realChartTensor G.kinetic hs hc ((J j).full ((J j).full f)))) :
    ∃ P : YPadData G Cr C K₂ top Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) 1 r B c,
      P.J = J ∧ P.J₂ = J₂ ∧ P.χ = χ ∧ ∀ j w k a δ, P.Yd j w k a δ =
        physicalTestYd (corr j w) (J j).full (angularTail k (C.column w))
          (fun r => angularWeight a δ r * χ j r) := by
  let Yd := fun j w k a δ => physicalTestYd (corr j w) (J j).full (angularTail k (C.column w))
    (fun r => angularWeight a δ r * χ j r)
  refine physical_source_data (G := G) (Md := 1) Cr C hZ hζ hκ norming J vel J₂ A
    h₁ h₂ hK₂ hCy cuts room ht tr small s region same form der val Gy jets move corr Yd
    (fun _ _ _ _ _ => physicalTestYd_nonneg _ _ _ _) ?_ equation
  intro j hj w k a δ hδ z hz
  let weight := fun r => angularWeight a δ r * χ j r
  have support (x : Phys) (outside : x ∉ (s j).U) : weight ‖x‖ = 0 := by
    rw [region j hj] at outside
    have lower := le_of_not_gt (fun h : ‖x‖ < r => outside (mem_ball_zero_iff.mpr h))
    have lt := (cuts.inside j (hj.trans room)).trans_le (tr.trans lower)
    unfold weight
    rw [cuts.vanish j _ lt, mul_zero]
  have mem : MemLp (fun x : Phys => weight ‖x‖) ⊤ μ :=
    drift_weight_mem (a := a) hδ (χ j) (cuts.smooth j) (cuts.compact j)
  exact physicalTestYd_pays (corr j w) (value j hj w) (J j).full (angularTail k (C.column w))
    weight mem support z hz

end ThermalCrystals.Ground.ColumnEngine
