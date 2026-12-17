import ThermalCrystals.Ground.TwoHoleTailPhysicalFirstCaps
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleCharge
import ThermalCrystals.Ground.TwoHoleTailAssemblyYLayer

/-! Apply the paid engine once per pair of finite shifts. The first
quotient Ci is quantified after the uniform constant, so it may vary
with the inner step in physical_double_limit. -/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- The two inputs are the ordinary payments on the actual Cij
and the signed correction mass from the five remaining actions.
The conclusion is at the unchanged output gate of the pad family. -/
theorem physical_finite_second_sections (j₀ m₀ N K₂ : ℕ) (room : conormalDepth j₀ m₀ ≤ N)
    {ε Zmax ζmax κmax C₁ C₂ Cy Rb B c A : ℝ} (Cy₂ Dcut : ℝ)
    (hε : 0 < ε) (he : ε < 1/4)
    (hZ : 0 ≤ Zmax) (hζ : 0 ≤ ζmax) (hκ : 0 ≤ κmax)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hCy : 0 ≤ Cy)
    (hK₂ : m₀+2+j₀ ≤ K₂) (hB : 0 ≤ B) (hc : 0 ≤ c) (hRb : 0 ≤ Rb) (hA : 0 ≤ A) :
    ∃ Csecond ≥ (0:ℝ),
    ∀ {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
      (G : AngularChartDomain F Q (Lp K 2 μ) 3) {Ncol : ℕ}
      (Ci Cij : ConormalChartColumns G.kinetic Ncol), j₀ < Ncol →
      ∀ (P : YPadData G Ci Cij K₂ (2*N+4) Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) 1 Rb B c)
        {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ A₁ ≤ A,
      PhysicalFirstPayments G P.J P.J₂ P.χ Ci.column (G.kinetic.compLp (Cij.column []))
        j₀ m₀ N ε δ A₁ →
      (∀ j ≤ 2*N+2, ∀ (w : List ConormalGenerator) (st : ConormalStage),
        w.length ≤ j₀ → st.slot ≤ m₀+2 →
        P.Yd j w st.lemK (st.lemA ε) δ ≤ physicalDoubleCharge w st.lemK Rb Cy Cy₂ ζmax Dcut A) →
      ∀ (w : List ConormalGenerator) (st : ConormalStage), w.length ≤ j₀ → st.slot ≤ m₀+2 →
        (P.xSet ε δ w st 0).Nonempty ∧ P.xEnergy ε δ w st 0 ≤ Csecond := by
  obtain ⟨M, hM, charge⟩ := physical_uniform_double_charge j₀ m₀ Rb Cy Cy₂ ζmax Dcut hA
  obtain ⟨Kpad, hk, solve⟩ := yword_pad_assembly 3 j₀ m₀ N K₂ hε he hZ hζ hκ (le_refl (0:ℝ))
    hc₁ hc₂ (add_nonneg hc₁ hc₂) hCy (mul_nonneg zero_le_two hCy) zero_le_one hK₂ hB hc hRb
  have pos := hA.trans hM
  have budget : 0 ≤ padBound Kpad M (conormalDepth j₀ m₀) :=
    (mul_nonneg hk (add_nonneg zero_le_one pos)).trans
      (padBound_mono Kpad M (Nat.zero_le (conormalDepth j₀ m₀)))
  refine ⟨_, budget, ?_⟩
  intro F Q K _ _ _ _ _ _ _ _ _ _ _ _ G Ncol Ci Cij legal P δ hδ small A₁ h₁ pay extra w st hw hs
  have cap := h₁.trans hM
  have admissible : (ConormalIndex.mk w [] st).admissible j₀ m₀ := ⟨hw, by simp, hs⟩
  have rank := ConormalIndex.rank_lt_depth admissible
  have enough : 0 + 2 * (ConormalIndex.mk w [] st).rank m₀ ≤ 2 * (N+1) := by omega
  have result := solve G Ci Cij legal P hδ small M pos
    (fun j hj f b hb hf hm le => (pay.1 j hj f b hb hf hm le).trans
      (mul_le_mul_of_nonneg_left cap hb))
    (fun j hj v z hv hz s mem => (pay.2.1 j hj v z hv hz s mem).trans cap)
    (fun j hj v z hv hz => (extra j hj v z hv hz).trans (charge v z hv hz))
    w st 0 hw hs enough
  exact ⟨result.1, result.2.trans (padBound_mono Kpad M rank.le)⟩

end ThermalCrystals.Ground.ColumnEngine
