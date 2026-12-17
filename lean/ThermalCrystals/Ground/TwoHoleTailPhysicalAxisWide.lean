import ThermalCrystals.Ground.TwoHoleTailPhysicalFirstFamily

/-! The same bound controls each of the two axes and the three
families used in the mixed Hardy estimate. The first-pad argument
is the all-shifts result of the selected-root construction. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

def PhysicalAxisWide {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 μ) 3) {Ncol : ℕ}
    (Cr : ConormalChartColumns G.kinetic Ncol) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (S : Phys → F →L[ℂ] F) (j₀ m₀ N : ℕ) (ε δ h₀ E₁ : ℝ) : Prop :=
  ∀ (i : Fin 3) (t : ℝ), t ≠ 0 → ‖t • EuclideanSpace.single i (1:ℝ)‖ < h₀ →
    let h := t • EuclideanSpace.single i (1:ℝ)
    PhysicalWiderRoot G J χ (fun w => t⁻¹ • ((S h).compLp (Cr.column w) - Cr.column w))
      j₀ m₀ (N+1) ε δ E₁

/-- Include the output sections without changing the sequence of shifts. -/
def PhysicalAxisRungs {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 μ) 3) {Ncol : ℕ}
    (Cr : ConormalChartColumns G.kinetic Ncol) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (S : Phys → F →L[ℂ] F) (j₀ m₀ N : ℕ) (ε δ h₀ E₁ : ℝ) : Prop :=
  ∀ (i : Fin 3) (t : ℝ), t ≠ 0 → ‖t • EuclideanSpace.single i (1:ℝ)‖ < h₀ →
    let h := t • EuclideanSpace.single i (1:ℝ)
    PhysicalOutputRungs G J χ (fun w => t⁻¹ • ((S h).compLp (Cr.column w) - Cr.column w))
      j₀ m₀ (N+1) ε δ E₁

theorem PhysicalAxisRungs.wider {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : AngularChartDomain F Q (Lp K 2 μ) 3} {Ncol : ℕ}
    {Cr : ConormalChartColumns G.kinetic Ncol} {J : ℕ → G.Mask} {χ : ℕ → ℝ → ℝ}
    {S : Phys → F →L[ℂ] F} {j₀ m₀ N : ℕ} {ε δ h₀ E₁ : ℝ}
    (paid : PhysicalAxisRungs G Cr J χ S j₀ m₀ N ε δ h₀ E₁) :
    PhysicalAxisWide G Cr J χ S j₀ m₀ N ε δ h₀ E₁ :=
  fun i t nz ht => PhysicalOutputRungs.wider (paid i t nz ht)

theorem physical_axis_scale (i : Fin 3) (t : ℝ) (nz : t ≠ 0) :
    |t⁻¹| * ‖t • EuclideanSpace.single i (1:ℝ)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
  exact (inv_mul_cancel₀ (abs_pos.mpr nz).ne').le

theorem physical_axis_wide (j₀ m₀ N K₂ : ℕ)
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
      (∀ (h : Phys) (a : ℝ), ‖h‖ < h₀ → |a| * ‖h‖ ≤ 1 →
        let C := Cr.quotient a (S h) (cutShift _ mη h) (image h)
        ∃ P : YPadData G Cr C K₂ (2*Ny+4) Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) Md Rb B c,
          P.J = J ∧ P.J₂ = J₂ h ∧ P.χ = χ ∧
          ∀ j w k a d, P.Yd j w k a d =
            driftMass (J₂ h j) ((J (j+1)).value.comp G.kinetic) (χ j) a d k (Cr.column w)) →
      PhysicalAxisRungs G Cr J χ S j₀ m₀ N ε δ h₀ E₁ := by
  intro Ny
  obtain ⟨E₁, hE₁, solve⟩ := physical_first_shift_family (Bd := Bd) (α := α)
    j₀ m₀ N K₂ hε he hZ hζ hκ hc₁ hc₂ hCy hMd hK₂ hB hc hRb hE₀
  refine ⟨E₁, hE₁, ?_⟩
  intro F Q K _ _ _ _ _ _ _ _ _ _ _ _ G Ncol top Cr legal room J J₂ χ S η mη image
    h₀ δ hδ small caps root pads
  unfold PhysicalAxisRungs
  intro i t nz ht
  exact solve G Cr legal room J J₂ χ S η mη image hδ small caps root i t nz ht
    (pads _ t⁻¹ ht (physical_axis_scale i t nz))

end ThermalCrystals.Ground.ColumnEngine
