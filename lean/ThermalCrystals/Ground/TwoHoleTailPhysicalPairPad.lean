import ThermalCrystals.Ground.TwoHoleTailPhysicalKernelData
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoublePad
import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftSource

/-! Select the mixed coefficient once per legal rung. The row,
its mass and all five correction actions retain this choice. -/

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

/-- All three kernel bounds and both drift payments apply to the
same two shifts. The word restriction belongs only to the readout. -/
def PhysicalPairPad (G : AngularChartDomain F Q (Lp K 2 μ) 3)
    (Cr Ci Cj Cij : ConormalChartColumns G.kinetic Ncol)
    (J Jh Jk Jhk : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (s : ℕ → ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G)
    (S S' T T' : F →L[ℂ] F) (Dᵢ Dⱼ : F →L⋆[ℂ] F →L[ℂ] ℂ)
    (c₁ c₂ Z ζ : ℝ) (K₂ top : ℕ) (Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut r t B c : ℝ) : Prop :=
  let Gi := fun j => yQuotientChartForm (s j).openU (s j).F₀ c₁ S S'
  let Gj := fun j => yQuotientChartForm (s j).openU (s j).F₀ c₂ T T'
  let Bi := ((c₁:ℂ)*ζ) • Dᵢ
  let Bj := ((c₂:ℂ)*ζ) • Dⱼ
  let Bij := physicalMixedForm Dᵢ c₁ c₂ ζ T T'
  ∃ Ghat : ∀ j, ConormalChartForm F (ConormalInteriorStep.U
      (F := F) (Q := Q) (H := Lp K 2 μ) (G := G) (s j)),
    ∃ P : YPadData G Ci Cij K₂ top Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) 1 r B c,
      P.J = J ∧ P.J₂ = (fun j => (Jk j).full) ∧ P.χ = χ ∧
      ∃ corr : ℕ → List ConormalGenerator → (ProductChartGraph 3 F (Lp K 2 μ) →L⋆[ℂ] ℂ),
        (∀ j w k a δ, P.Yd j w k a δ =
          physicalTestYd (corr j w) (J j).full (angularTail k (Cij.column w))
            (fun x => angularWeight a δ x * χ j x)) ∧
        (∀ j ≤ top, ∀ w : List ConormalGenerator, w.length < Ncol →
          PhysicalCorrectionRead Cr Ci Cj (Gi j) (Gj j) (Ghat j) Bi Bj Bij Z w (corr j w)) ∧
        ∀ j ≤ top,
          PhysicalKernelBound (Gi j) (J j).full (Jh j).full t K₂ Cy ∧
          PhysicalKernelBound (Gj j) (J j).full (Jk j).full t K₂ Cy ∧
          PhysicalKernelBound (Ghat j) (J j).full (Jhk j).full t K₂ Cy₂ ∧
          DriftPayment (Lp K 2 μ) Bj (J j).full (Jk j).full ((J (j+1)).value.comp G.kinetic) ζmax 1 Dcut ∧
          DriftPayment (Lp K 2 μ) Bi (J j).full (Jh j).full ((J (j+1)).value.comp G.kinetic) ζmax 1 Dcut

variable [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace (Lp K 2 μ)]

/-- No mixed action is dropped when the j-kernel is retained in
the ordinary row. Both reverse tests still act on the original root. -/
theorem physical_pair_pad (Cr : ConormalChartColumns G.kinetic Ncol)
    (hZ : Z ≤ Zmax) (hζ : ζ ≤ ζmax) (hκ : C+ζ^2/2 ≤ κmax)
    (norming : ∀ f : F, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i : Fin 3, ‖(G.dy i f : Lp K 2 μ)‖^2)
    (J : ℕ → G.Mask) (vel : ∀ j, (J j).Velocity) (Jh Jk Jhk : ℕ → G.Mask)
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
    (Dᵢ Dⱼ : F →L⋆[ℂ] F →L[ℂ] ℂ) (c₁ c₂ : ℝ) {Cy₂ Dcut : ℝ}
    (S S' T T' : F →L[ℂ] F) (L M : (Lp K 2 μ) →L[ℂ] (Lp K 2 μ))
    (hS : ∀ w, G.kinetic (S w) = L (G.kinetic w)) (hT : ∀ w, G.kinetic (T w) = M (G.kinetic w))
    (adjS : ∀ a w, ⟪G.kinetic a, G.kinetic (S w)⟫_ℂ = ⟪G.kinetic (S' a), G.kinetic w⟫_ℂ)
    (adjT : ∀ a w, ⟪G.kinetic a, G.kinetic (T w)⟫_ℂ = ⟪G.kinetic (T' a), G.kinetic w⟫_ℂ)
    (zero : ∀ j ≤ top, ∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ (s j).U →
      let a := (s j).J.full ((s j).J.full f)
      let src := (s j).physicalTestRow (Cr.column []) ψ
      src a = 0 ∧ src (S' a) = 0 ∧ src (T' a) = 0 ∧ src (S' (T' a)) = 0)
    (kernel : ∀ j ≤ top, PhysicalRungKernel G (J j) (Jh j) (Jk j) (Jhk j) ζ (C+ζ^2/2)
      c₁ c₂ S S' T T' Dᵢ Dⱼ (s j).openU (s j).F₀ t K₂ Cy Cy₂)
    (drifts : ∀ j ≤ top,
      DriftPayment (Lp K 2 μ) (((c₂:ℂ)*ζ) • Dⱼ) (J j).full (Jk j).full
        ((J (j+1)).value.comp G.kinetic) ζmax 1 Dcut ∧
      DriftPayment (Lp K 2 μ) (((c₁:ℂ)*ζ) • Dᵢ) (J j).full (Jh j).full
        ((J (j+1)).value.comp G.kinetic) ζmax 1 Dcut) :
    let Ci := Cr.quotient c₁ S L hS
    let Cj := Cr.quotient c₂ T M hT
    let Cij := Ci.quotient c₂ T M hT
    PhysicalPairPad G Cr Ci Cj Cij J Jh Jk Jhk χ s S S' T T' Dᵢ Dⱼ
      c₁ c₂ Z ζ K₂ top Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut r t B c := by
  classical
  intro Ci Cj Cij
  unfold PhysicalPairPad
  intro Gi Gj Bi Bj Bij
  let Ghat : ∀ j, ConormalChartForm F (s j).U := fun j =>
    if hj : j ≤ top then Classical.choose (kernel j hj) else (s j).F₀
  have chosen (j : ℕ) (hj : j ≤ top) : Ghat j = Classical.choose (kernel j hj) := dif_pos hj
  have facts (j : ℕ) (hj : j ≤ top) := Classical.choose_spec (kernel j hj)
  obtain ⟨P, eJ, eJ₂, eχ, corr, yd, reads⟩ := physical_double_pad (G := G) (top := top)
    Cr hZ hζ hκ norming J vel (fun j => (Jk j).full) A h₁ h₂ hK₂ hCy cuts room ht tr small
    s act data radial same form der val Gi Gj Ghat
    (fun j hj => (facts j hj).2.1.1) (fun j hj => (facts j hj).2.1.2)
    Bi Bj Bij c₁ c₂ S S' T T' L M hS hT adjS adjT zero
    (fun j hj => (facts j hj).2.2.2.1) (fun j hj => (facts j hj).2.2.2.2.1)
    (fun j hj => by rw [chosen j hj]; exact (facts j hj).2.2.2.2.2)
  refine ⟨Ghat, P, eJ, eJ₂, eχ, corr, yd, reads, ?_⟩
  intro j hj
  rw [chosen j hj]
  exact ⟨(facts j hj).1, (facts j hj).2.1, (facts j hj).2.2.1, drifts j hj⟩

end ThermalCrystals.Ground.ColumnEngine
