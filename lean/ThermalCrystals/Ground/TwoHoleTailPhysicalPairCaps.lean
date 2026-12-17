import ThermalCrystals.Ground.TwoHoleTailPhysicalAxisWide
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleCaps
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairPad
import ThermalCrystals.Ground.TwoHoleTailPhysicalMixedSlot

/-! Use the selected pad without choosing a second coefficient or
changing its mass. The ordinary source is on Ci. The correction
retains the other five actions and uses no paid energy of Cij. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns TransverseDomain ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace (Lp K 2 μ)]

local notation "H" => Lp K 2 μ

/-- The wider root at the x reserve and one uniform directional
bound suffice. The two shifts can be on different axes. The mixed
Hardy sequence is independent of the finite test and its step. -/
theorem physical_pair_caps (G : AngularChartDomain F Q H 3)
    {Ncol j₀ m₀ N top K₂ : ℕ} (hcol : j₀ < Ncol) (hK₂ : m₀+2+j₀ ≤ K₂)
    (Cr : ConormalChartColumns G.kinetic Ncol)
    (J : ℕ → G.Mask) (J₂ : Phys → ℕ → G.Mask) (S : Phys → F →L[ℂ] F)
    (η : Phys → ℝ) (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (image : ∀ h f, G.kinetic (S h f) = cutShift _ mη h (G.kinetic f))
    {χ : ℕ → ℝ → ℝ} {t c₀ Rb : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ)
    (room : 2*N+4 ≤ top) (tr : t ≤ Rb)
    {ε δ E₀ E₁ h₀ Bd α : ℝ} (hε : 0 < ε) (he : ε < 1/4) (hδ : 0 < δ)
    (e₀ : 0 ≤ E₀) (e₁ : 0 ≤ E₁) (hBd : 0 ≤ Bd) (emb : ‖G.embed‖^2 ≤ α)
    (caps : PhysicalRadialCaps G J (fun h j => (J₂ h j).full) S η mη χ top h₀ Bd α)
    (root : PhysicalWiderRoot G J χ Cr.column j₀ m₀ (N+1+conormalDepth j₀ m₀+1) ε δ E₀)
    (wide : PhysicalAxisWide G Cr J χ S j₀ m₀ N ε δ h₀ E₁)
    (step : ℕ → ℝ) (nonzero : ∀ m, step m ≠ 0)
    (short : ∀ (l : Fin 3) m, ‖step m • EuclideanSpace.single l (1:ℝ)‖ < h₀)
    (u : Fin 3) (v : ℝ) (nv : v ≠ 0) (i : Fin 3) (s : ℝ) (nz : s ≠ 0)
    (hh : ‖v • EuclideanSpace.single u (1:ℝ)‖ < h₀/2)
    (hk : ‖s • EuclideanSpace.single i (1:ℝ)‖ < h₀/2)
    (chart : ℕ → ConormalInteriorStep G)
    (region : ∀ j ≤ 2*N+2, (chart j).U = ball (0:Phys) Rb)
    (S' R : F →L[ℂ] F) (Dᵢ Dⱼ : F →L⋆[ℂ] F →L[ℂ] ℂ) (Z : ℝ)
    {ζ ζmax Cy Cy₂ B Zmax κmax C₁ C₂ Dcut : ℝ} (hζ : 0 ≤ ζ) (hz : ζ ≤ ζmax)
    (hc : 0 ≤ Cy) (hc₂ : 0 ≤ Cy₂) (hb : 0 ≤ Dcut) :
    let h := v • EuclideanSpace.single u (1:ℝ)
    let c := v⁻¹
    let k := s • EuclideanSpace.single i (1:ℝ)
    let Ci := Cr.quotient c (S h) (cutShift _ mη h) (image h)
    let Cj := Cr.quotient s⁻¹ (S k) (cutShift _ mη k) (image k)
    let Cij := Ci.quotient s⁻¹ (S k) (cutShift _ mη k) (image k)
    let A₁ := physicalFirstCap E₁ Bd α m₀
    let A := max (physicalFirstCap E₀ Bd α m₀) A₁
    PhysicalPairPad G Cr Ci Cj Cij J (J₂ h) (J₂ k) (J₂ (h+k)) χ chart
      (S h) S' (S k) R Dᵢ Dⱼ c s⁻¹ Z ζ K₂ (2*N+4) Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Rb t B c₀ →
    (∀ j ≤ 2*N+2, PhysicalMixedSlot G J χ j₀ m₀ N j ε δ E₁ step S (S k) R Dᵢ c s⁻¹) →
    ∃ (P : YPadData G Ci Cij K₂ (2*N+4) Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) 1 Rb B c₀),
      P.J = J ∧ P.J₂ = (fun j => (J₂ k j).full) ∧ P.χ = χ ∧
      PhysicalFirstPayments G P.J P.J₂ P.χ Ci.column (G.kinetic.compLp (Cij.column []))
        j₀ m₀ N ε δ A₁ ∧
      ∀ j ≤ 2*N+2, ∀ (w : List ConormalGenerator) (st : ConormalStage),
        w.length ≤ j₀ → st.slot ≤ m₀+2 →
        P.Yd j w st.lemK (st.lemA ε) δ ≤ physicalDoubleCharge w st.lemK Rb Cy Cy₂ ζmax Dcut A := by
  intro h c k Ci Cj Cij A₁ A pair mixed
  unfold PhysicalPairPad at pair
  obtain ⟨Ghat, P, eJ, eJ₂, eχ, corr, yd, reads, bounds⟩ := pair
  have hi : ‖h‖ < h₀/2 := hh
  have hj : ‖k‖ < h₀/2 := hk
  have wi : PhysicalWiderRoot G J χ Ci.column j₀ m₀ (N+1) ε δ E₁ :=
    wide u v nv (by linarith only [hh, norm_nonneg (v • EuclideanSpace.single u (1:ℝ))])
  have wj : PhysicalWiderRoot G J χ Cj.column j₀ m₀ (N+1) ε δ E₁ :=
    wide i s nz (by linarith only [hk, norm_nonneg (s • EuclideanSpace.single i (1:ℝ))])
  have w₀ : PhysicalWiderRoot G J χ Cr.column j₀ m₀ N ε δ E₀ :=
    fun j hl => root j (by omega)
  have sub (j : ℕ) (hj : j ≤ 2*N+2) : ball (0:Phys) t ⊆ (chart j).U := by
    rw [region j hj]
    exact ball_subset_ball tr
  let Gi := fun j => yQuotientChartForm (chart j).openU (chart j).F₀ c (S h) S'
  let Gj := fun j => yQuotientChartForm (chart j).openU (chart j).F₀ s⁻¹ (S k) R
  refine ⟨P, eJ, eJ₂, eχ, ?_⟩
  refine physical_double_caps G hcol hK₂ Cr J (fun z j => (J₂ z j).full) S η mη image
    cuts room tr hε he hδ e₀ e₁ hBd emb caps w₀ h c i s nz hi hj R (fun j => (chart j).U) sub
    Gi Gj Ghat (((c:ℂ)*ζ) • Dᵢ) ((((s⁻¹:ℝ):ℂ)*ζ) • Dⱼ) Dᵢ Z hζ hz hc hc₂ hb
    wi wj P eJ eJ₂ eχ corr yd reads ?_ ?_
  · intro j legal
    obtain ⟨first, _, both, pay⟩ := bounds j (by omega)
    exact ⟨first.1, both.1, first.2, both.2, pay⟩
  · intro j legal w st hw hs
    exact mixed j legal Cr (fun l m => wide l (step m) (nonzero m) (short l m))
      w st hw hs (stage_hyps st hε he).1 (Cij.column w)

end ThermalCrystals.Ground.ColumnEngine
