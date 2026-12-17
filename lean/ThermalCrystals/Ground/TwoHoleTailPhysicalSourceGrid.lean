import ThermalCrystals.Ground.TwoHoleTailPhysicalFiniteGrid
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairCaps

/-! From the same unshifted wider family and the two pad constructors
to both inputs of physical_paired_chart. The mixed Hardy slot concerns
the same reverse shift and drift as the paired row. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns TransverseDomain

local notation "μ" => (volume : Measure Phys)

section slots

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

def PhysicalPairSlots (G : AngularChartDomain F Q H 3) {Ncol : ℕ}
    (Cr Ci Cj Cij : ConormalChartColumns G.kinetic Ncol)
    (J : ℕ → G.Mask) (J₂ : Phys → ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (s : ℕ → ConormalInteriorStep G) (S : Phys → F →L[ℂ] F) (step : ℕ → ℝ)
    (h k : Phys) (u v Z ζ : ℝ) (j₀ m₀ N K₂ : ℕ)
    (ε E₁ Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Rb t B c : ℝ) : Prop :=
  ∃ (S' R : F →L[ℂ] F) (Dᵢ Dⱼ : F →L⋆[ℂ] F →L[ℂ] ℂ),
    PhysicalPairPad G Cr Ci Cj Cij J (J₂ h) (J₂ k) (J₂ (h+k)) χ s
      (S h) S' (S k) R Dᵢ Dⱼ u v Z ζ K₂ (2*N+4) Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Rb t B c ∧
    ∀ δ : ℝ, 0 < δ → ∀ j ≤ 2*N+2,
      PhysicalMixedSlot G J χ j₀ m₀ N j ε δ E₁ step S (S k) R Dᵢ u v

theorem physical_grid_axis_base (G : AngularChartDomain F Q H 3) {Ncol j₀ m₀ N : ℕ}
    {Cr : ConormalChartColumns G.kinetic Ncol} {J : ℕ → G.Mask} {χ : ℕ → ℝ → ℝ}
    {S : Phys → F →L[ℂ] F} {ε h₀ E₁ : ℝ}
    (wide : PhysicalAxisWide G Cr J χ S j₀ m₀ N ε 1 h₀ E₁)
    (step : ℕ → ℝ) (nz : ∀ m, step m ≠ 0) (i : Fin 3)
    (short : ∀ m, ‖step m • EuclideanSpace.single i (1:ℝ)‖ < h₀)
    (w : List ConormalGenerator) (hw : w.length ≤ j₀) :
    PhysicalAxisBase G (J 1) (χ 1) (Cr.column w)
      (fun m => S (step m • EuclideanSpace.single i 1)) step E₁ :=
  fun m => wide i (step m) (nz m) (short m) 0 (Nat.zero_le _) w .base hw
    (by simp [ConormalStage.slot])

/-- At the first wider gate keep the paid section of every legal
word and the paid sections of its finite first-axis quotients. The
same step sequence, family, stage and regularizer are used throughout. -/
def PhysicalLowerSections (G : AngularChartDomain F Q H 3) (J : G.Mask)
    (χ : ℝ → ℝ) (col : List ConormalGenerator → Lp F 2 μ)
    (S : Phys → F →L[ℂ] F) (step : ℕ → ℝ) (j₀ m₀ : ℕ) (ε E₀ E₁ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (w : List ConormalGenerator) (st : ConormalStage),
    w.length ≤ j₀ → st.slot ≤ m₀+2 →
    PhysicalRootSection G J χ (col w) st.lemK (st.lemA ε) δ E₀ ∧
    ∀ (i : Fin 3) (m : ℕ),
      let h := step m • EuclideanSpace.single i (1:ℝ)
      PhysicalRootSection G J χ ((step m)⁻¹ • ((S h).compLp (col w) - col w))
        st.lemK (st.lemA ε) δ E₁

/-- Keep both radii. The source and the output are read from the
same columns, steps and energy bounds for every regularizer. -/
theorem physical_output_lower_sections (G : AngularChartDomain F Q H 3)
    {Ncol j₀ m₀ N Ny : ℕ} {ε h₀ E₀ E₁ : ℝ} (Cr : ConormalChartColumns G.kinetic Ncol)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (S : Phys → F →L[ℂ] F) (step : ℕ → ℝ)
    (nz : ∀ m, step m ≠ 0)
    (half : ∀ (i : Fin 3) m, ‖step m • EuclideanSpace.single i (1:ℝ)‖ < h₀/2)
    (root : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → PhysicalOutputRungs G J χ Cr.column j₀ m₀ Ny ε δ E₀)
    (axis : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → PhysicalAxisRungs G Cr J χ S j₀ m₀ N ε δ h₀ E₁) :
    ∀ j ≤ 1, PhysicalLowerSections G (J j) (χ j) Cr.column S step j₀ m₀ ε E₀ E₁ := by
  intro j hj δ hd small w st hw hs
  refine ⟨root δ hd small j (by omega) w st hw hs, ?_⟩
  intro i m
  have short : ‖step m • EuclideanSpace.single i (1:ℝ)‖ < h₀ := by
    linarith only [half i m, norm_nonneg (step m • EuclideanSpace.single i (1:ℝ))]
  exact axis δ hd small i (step m) (nz m) short j (by omega) w st hw hs

end slots

/-- Both caps precede the choice of the cell. The first family is paid
at Ny and the second at N. The full mixed bound is requested only at the
shorter legal stages, with each displacement less than half a rung. -/
theorem physical_source_grid_retained (j₀ m₀ N K₂ : ℕ) (depth : conormalDepth j₀ m₀ ≤ N)
    {ε Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Md Rb B c E₀ Bd α : ℝ}
    (hε : 0 < ε) (he : ε < 1/4)
    (hZ : 0 ≤ Zmax) (hζ : 0 ≤ ζmax) (hκ : 0 ≤ κmax)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hCy : 0 ≤ Cy)
    (hMd : 0 ≤ Md) (hK₂ : m₀+2+j₀ ≤ K₂) (hB : 0 ≤ B) (hc : 0 ≤ c) (hRb : 0 ≤ Rb)
    (hE₀ : 0 ≤ E₀) (hBd : 0 ≤ Bd) (hCy₂ : 0 ≤ Cy₂) (hDcut : 0 ≤ Dcut) :
    let Ny := N+1 + conormalDepth j₀ m₀
    ∃ E₁ ≥ (0:ℝ), ∃ Csecond ≥ (0:ℝ),
    ∀ {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
      (G : AngularChartDomain F Q (Lp K 2 μ) 3) {Ncol top : ℕ}
      (Cr : ConormalChartColumns G.kinetic Ncol), j₀ < Ncol → 2*Ny+4+1 ≤ top →
    ∀ (J : ℕ → G.Mask) (J₂ : Phys → ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
      (S : Phys → F →L[ℂ] F) (η : Phys → ℝ) (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
      (image : ∀ h f, G.kinetic (S h f) = cutShift _ mη h (G.kinetic f))
      {h₀ t : ℝ} (s : ℕ → ConormalInteriorStep G) (Z ζ : ℝ), 0 ≤ ζ → ζ ≤ ζmax →
      PhysicalRootCutoffs top t c χ → t ≤ Rb → (∀ j ≤ 2*N+2, (s j).U = ball (0:Phys) Rb) →
      ‖G.embed‖^2 ≤ α →
      PhysicalRadialCaps G J (fun h j => (J₂ h j).full) S η mη χ top h₀ Bd α →
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → PhysicalWiderRoot G J χ Cr.column j₀ m₀ (Ny+1) ε δ E₀) →
      (∀ (h : Phys) (u : ℝ), ‖h‖ < h₀ → |u| * ‖h‖ ≤ 1 →
        let Ci := Cr.quotient u (S h) (cutShift _ mη h) (image h)
        ∃ P : YPadData G Cr Ci K₂ (2*Ny+4) Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) Md Rb B c,
          P.J = J ∧ P.J₂ = (fun j => (J₂ h j).full) ∧ P.χ = χ ∧
          ∀ j w k a d, P.Yd j w k a d =
            driftMass (J₂ h j).full ((J (j+1)).value.comp G.kinetic) (χ j) a d k (Cr.column w)) →
    ∀ step : ℕ → ℝ, (∀ m, step m ≠ 0) →
      (∀ (i : Fin 3) m, ‖step m • EuclideanSpace.single i (1:ℝ)‖ < h₀/2) →
      (∀ (h k : Phys), ‖h‖ < h₀/2 → ‖k‖ < h₀/2 → ∀ u v : ℝ,
        |u| * ‖h‖ ≤ 1 → |v| * ‖k‖ ≤ 1 →
        let Ci := Cr.quotient u (S h) (cutShift _ mη h) (image h)
        let Cj := Cr.quotient v (S k) (cutShift _ mη k) (image k)
        let Cij := Ci.quotient v (S k) (cutShift _ mη k) (image k)
        PhysicalPairSlots G Cr Ci Cj Cij J J₂ χ s S step h k u v Z ζ j₀ m₀ N K₂
          ε E₁ Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Rb t B c) →
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → PhysicalAxisRungs G Cr J χ S j₀ m₀ N ε δ h₀ E₁) ∧
    ∀ w : List ConormalGenerator, w.length ≤ j₀ → ∀ i : Fin 3,
      PhysicalAxisBase G (J 1) (χ 1) (Cr.column w)
        (fun m => S (step m • EuclideanSpace.single i 1)) step E₁ ∧
      PhysicalPaidGrid G.fibre (J 0).value (χ 0) (G.kinetic.compLp (Cr.column w))
        mη step i m₀ ε Csecond := by
  intro Ny
  obtain ⟨E₁, e₁, first⟩ := physical_axis_wide (Bd := Bd) (α := α) j₀ m₀ N K₂
    hε he hZ hζ hκ hc₁ hc₂ hCy hMd hK₂ hB hc hRb hE₀
  let A₁ := physicalFirstCap E₁ Bd α m₀
  let A := max (physicalFirstCap E₀ Bd α m₀) A₁
  have h₁ : A₁ ≤ A := le_max_right _ _
  have hA : 0 ≤ A := (physicalFirstCap_nonneg e₁ Bd α m₀).trans h₁
  obtain ⟨Csecond, hC, grid⟩ := physical_finite_grid j₀ m₀ N K₂ depth Cy₂ Dcut
    hε he hZ hζ hκ hc₁ hc₂ hCy hK₂ hB hc hRb hA
  refine ⟨E₁, e₁, Csecond, hC, ?_⟩
  intro F Q K _ _ _ _ _ _ _ _ _ _ _ _ G Ncol top Cr legal room J J₂ χ S η mη image
    h₀ t s Z ζ zpos zle cuts tr region emb caps root pads step nz half pairs
  have wide (δ : ℝ) (hd : 0 < δ) (small : δ ≤ 1) :
      PhysicalAxisRungs G Cr J χ S j₀ m₀ N ε δ h₀ E₁ :=
    first G Cr legal room J (fun h j => (J₂ h j).full) χ S η mη image hd small caps
      (root δ hd small) pads
  have short (i : Fin 3) (m : ℕ) : ‖step m • EuclideanSpace.single i (1:ℝ)‖ < h₀ := by
    linarith only [half i m, norm_nonneg (step m • EuclideanSpace.single i (1:ℝ))]
  have depth₂ : 2*N+4 ≤ top := by
    change 2*(N+1+conormalDepth j₀ m₀)+4+1 ≤ top at room
    omega
  have paid : ∀ w : List ConormalGenerator, w.length ≤ j₀ → ∀ i : Fin 3,
      PhysicalPaidGrid G.fibre (J 0).value (χ 0) (G.kinetic.compLp (Cr.column w))
        mη step i m₀ ε Csecond := by
    refine grid G Cr legal J J₂ χ S η mη image step A₁ h₁ ?_
    intro δ hd small i j m n h k Ci Cij
    obtain ⟨S', R, Dᵢ, Dⱼ, pair, mixed⟩ := pairs h k (half i m) (half j n)
      (step m)⁻¹ (step n)⁻¹ (physical_axis_scale i _ (nz m)) (physical_axis_scale j _ (nz n))
    unfold PhysicalPairPayment
    exact physical_pair_caps G legal hK₂ Cr J J₂ S η mη image cuts depth₂
      tr hε he hd hE₀ e₁ hBd emb caps (root δ hd small) (wide δ hd small).wider step nz short
      i (step m) (nz m) j (step n) (nz n) (half i m) (half j n) s region S' R Dᵢ Dⱼ Z
      zpos zle hCy hCy₂ hDcut pair (mixed δ hd)
  refine ⟨wide, ?_⟩
  exact fun w hw i => ⟨physical_grid_axis_base G (wide 1 zero_lt_one le_rfl).wider
    step nz i (short i) w hw, paid w hw i⟩

end ThermalCrystals.Ground.ColumnEngine
