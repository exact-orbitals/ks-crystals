import ThermalCrystals.Ground.TwoHoleTailPhysicalFirstSections
import ThermalCrystals.Ground.TwoHoleTailPhysicalRadialCaps

/-! Pay every finite first quotient at the same output and wider rungs. The
bound is chosen before the chart and the steps. The literal pad
identities are what the physical first row must return. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

/-- One result for Ci, Cj and the three families used in the mixed
slot. Use the physical_ground_y_data constructor at last = 2*Ny+4.
The additional first rung is reserved before the x assembly. -/
theorem physical_first_shift_family (j₀ m₀ N K₂ : ℕ)
    {ε Zmax ζmax κmax C₁ C₂ Cy Md Rb B c E₀ Bd α : ℝ}
    (hε : 0 < ε) (he : ε < 1/4)
    (hZ : 0 ≤ Zmax) (hζ : 0 ≤ ζmax) (hκ : 0 ≤ κmax)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hCy : 0 ≤ Cy)
    (hMd : 0 ≤ Md) (hK₂ : m₀+2+j₀ ≤ K₂) (hB : 0 ≤ B) (hc : 0 ≤ c) (hRb : 0 ≤ Rb)
    (hE₀ : 0 ≤ E₀) :
    let Ny := N+1 + conormalDepth j₀ m₀
    ∃ E₁ ≥ (0:ℝ),
    ∀ {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
      (G : AngularChartDomain F Q (Lp K 2 μ) 3) {Ncol top : ℕ}
      (Cr : ConormalChartColumns G.kinetic Ncol), j₀ < Ncol → 2*Ny+4+1 ≤ top →
    ∀ (J : ℕ → G.Mask) (J₂ : Phys → ℕ → F →L[ℂ] F) (χ : ℕ → ℝ → ℝ)
      (S : Phys → F →L[ℂ] F) (η : Phys → ℝ) (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
      (image : ∀ h f, G.kinetic (S h f) = cutShift _ mη h (G.kinetic f))
      {h₀ δ : ℝ}, 0 < δ → δ ≤ 1 →
      PhysicalRadialCaps G J J₂ S η mη χ top h₀ Bd α →
      PhysicalWiderRoot G J χ Cr.column j₀ m₀ (Ny+1) ε δ E₀ →
    ∀ (i : Fin 3) (t : ℝ), t ≠ 0 → ‖t • EuclideanSpace.single i (1:ℝ)‖ < h₀ →
      let h := t • EuclideanSpace.single i (1:ℝ)
      let C := Cr.quotient t⁻¹ (S h) (cutShift _ mη h) (image h)
      (∃ P : YPadData G Cr C K₂ (2*Ny+4) Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) Md Rb B c,
        P.J = J ∧ P.J₂ = J₂ h ∧ P.χ = χ ∧
        ∀ j w k a d, P.Yd j w k a d =
          driftMass (J₂ h j) ((J (j+1)).value.comp G.kinetic) (χ j) a d k (Cr.column w)) →
      PhysicalOutputRungs G J χ C.column j₀ m₀ (N+1) ε δ E₁ := by
  intro Ny
  obtain ⟨K₁, hk, solve⟩ := physical_first_wider_sections j₀ m₀ (N+1) K₂
    hε he hZ hζ hκ (le_refl (0:ℝ)) hc₁ hc₂ (add_nonneg hc₁ hc₂) hCy
    (mul_nonneg zero_le_two hCy) hMd hK₂ hB hc hRb
  let M := physicalFirstCap E₀ Bd α m₀
  have hM : 0 ≤ M := physicalFirstCap_nonneg hE₀ Bd α m₀
  have pos : 0 ≤ padBound K₁ M (conormalDepth j₀ m₀) :=
    (mul_nonneg hk (add_nonneg zero_le_one hM)).trans
      (padBound_mono K₁ M (Nat.zero_le (conormalDepth j₀ m₀)))
  refine ⟨_, pos, ?_⟩
  intro F Q K _ _ _ _ _ _ _ _ _ _ _ _ G Ncol top Cr legal room J J₂ χ S η mη image
    h₀ δ hδ small caps root i t nz ht h C data
  obtain ⟨P, masks, shifted, cuts, paid⟩ := data
  have pay : PhysicalFirstPayments G P.J P.J₂ P.χ Cr.column (G.kinetic.compLp (C.column []))
      j₀ m₀ Ny ε δ M := by
    rw [masks, shifted, cuts]
    exact caps.2.2 i t nz ht (N := Ny) (by omega) hε he hδ hE₀ Cr root
  have wide := solve G Cr C legal P (fun j _ w k a d => by
    rw [masks, shifted, cuts]
    exact paid j w k a d) hδ small M hM pay
  rw [masks, cuts] at wide
  exact wide

end ThermalCrystals.Ground.ColumnEngine
