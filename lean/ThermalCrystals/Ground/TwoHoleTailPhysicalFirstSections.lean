import ThermalCrystals.Ground.TwoHoleTailPhysicalFirstCaps
import ThermalCrystals.Ground.TwoHoleTailAssemblyYLayer
import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputRungs

/-! First-y energies at the output and wider rungs. The only payments on the right
are the empty quotient mass and the two sources of the x-root. -/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

/-- Reserve the first-y rank before fixing the cell. At the last wider
rung the two extra pays are still inside the first-y assembly. -/
theorem physical_first_wider_sections (j₀ m₀ N K₂ : ℕ)
    {ε Zmax ζmax κmax σmax C₁ C₂ C₀ Cy Cq Md Rb B c : ℝ}
    (hε : 0 < ε) (he : ε < 1/4)
    (hZmax : 0 ≤ Zmax) (hζmax : 0 ≤ ζmax) (hκmax : 0 ≤ κmax) (hσmax : 0 ≤ σmax)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hC₀ : 0 ≤ C₀) (hCy : 0 ≤ Cy) (hCq : 0 ≤ Cq)
    (hMd : 0 ≤ Md) (hK₂ : m₀+2+j₀ ≤ K₂) (hB : 0 ≤ B) (hc : 0 ≤ c) (hRb : 0 ≤ Rb) :
    let Ny := N + conormalDepth j₀ m₀
    ∃ K₁ ≥ (0:ℝ),
    ∀ {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
      (G : AngularChartDomain F Q (Lp K 2 μ) 3) {Ncol : ℕ}
      (Cr C : ConormalChartColumns G.kinetic Ncol), j₀ < Ncol →
      ∀ (P : YPadData G Cr C K₂ (2*Ny+4) Zmax ζmax κmax σmax C₁ C₂ C₀ Cy Cq Md Rb B c),
      (∀ j ≤ 2*Ny+2, ∀ w k a δ, P.Yd j w k a δ =
        driftMass (P.J₂ j) ((P.J (j+1)).value.comp G.kinetic) (P.χ j) a δ k (Cr.column w)) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ M ≥ (0:ℝ),
      PhysicalFirstPayments G P.J P.J₂ P.χ Cr.column (G.kinetic.compLp (C.column [])) j₀ m₀ Ny ε δ M →
      PhysicalOutputRungs G P.J P.χ C.column j₀ m₀ N ε δ
        (padBound K₁ M (conormalDepth j₀ m₀)) := by
  intro Ny
  obtain ⟨K₁, hk, solve⟩ := yword_pad_assembly 3 j₀ m₀ Ny K₂ hε he hZmax hζmax hκmax hσmax
    hc₁ hc₂ hC₀ hCy hCq hMd hK₂ hB hc hRb
  refine ⟨K₁, hk, ?_⟩
  intro F Q K _ _ _ _ _ _ _ _ _ _ _ _ G Ncol Cr C hN P yd δ hδ small M hM pay
  have result := solve G Cr C hN P hδ small M hM pay.1 pay.2.1
    (fun j hj w st hw hst => by
      rw [yd j hj]
      exact pay.2.2 j hj w st hw hst)
  intro j hj w st hw hst
  have had : (ConormalIndex.mk w [] st).admissible j₀ m₀ := ⟨hw, by simp, hst⟩
  have hr := ConormalIndex.rank_lt_depth had
  have atRung := result w st j hw hst (by dsimp [Ny]; omega)
  exact physical_root_section_of_inf G (P.J j) (P.χ j) (C.column w)
    (k := st.lemK) (a := st.lemA ε) (δ := δ) atRung.1 (atRung.2.trans (padBound_mono K₁ M hr.le))

end ThermalCrystals.Ground.ColumnEngine
