import ThermalCrystals.Ground.TwoHoleTailPhysicalFiniteSections
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedChart

/-! Turn the output of physical_pair_caps into the uniform grid for
the two weak limits. The finite first family is allowed to vary with
the inner index. All entries use the same chart, word and output mask. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain

local notation "μ" => (volume : Measure Phys)

section payment

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

/-- The actual output of the finite cap proof, including the displaced
test mask. The engine has just one correction payment. -/
def PhysicalPairPayment (G : AngularChartDomain F Q H 3) {Ncol : ℕ}
    (Ci Cij : ConormalChartColumns G.kinetic Ncol) (J Jk : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (j₀ m₀ N K₂ : ℕ) (ε δ Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Rb B c A₁ A : ℝ) : Prop :=
  ∃ P : YPadData G Ci Cij K₂ (2*N+4) Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) 1 Rb B c,
    P.J = J ∧ P.J₂ = (fun j => (Jk j).full) ∧ P.χ = χ ∧
    PhysicalFirstPayments G P.J P.J₂ P.χ Ci.column (G.kinetic.compLp (Cij.column []))
      j₀ m₀ N ε δ A₁ ∧
    ∀ j ≤ 2*N+2, ∀ (w : List ConormalGenerator) (st : ConormalStage),
      w.length ≤ j₀ → st.slot ≤ m₀+2 →
      P.Yd j w st.lemK (st.lemA ε) δ ≤ physicalDoubleCharge w st.lemK Rb Cy Cy₂ ζmax Dcut A

/-- Convert the energy of an actual chosen pad before replacing the
kinetic column by the two cut operators. -/
private theorem grid_value [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace Q]
    [TopologicalSpace.SeparableSpace H] (G : AngularChartDomain F Q H 3) {Ncol K₂ N : ℕ}
    {Ci Cij : ConormalChartColumns G.kinetic Ncol}
    {Zmax ζmax κmax C₁ C₂ Cy Rb B c ε δ C : ℝ}
    (P : YPadData G Ci Cij K₂ N Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) 1 Rb B c)
    (w : List ConormalGenerator) (st : ConormalStage)
    (cap : (P.xSet ε δ w st 0).Nonempty ∧ P.xEnergy ε δ w st 0 ≤ C) :
    PhysicalPaidValue G.fibre st.lemK (st.lemA ε) δ (P.J 0).value (P.χ 0)
      (G.kinetic.compLp (Cij.column w)) C :=
  ⟨ConormalChartColumns.slotForm (P.J 0) st.lemK (st.lemA ε) δ (P.χ 0) (Cij.column w), cap⟩

end payment

/-- Choose the cap before the cell, then run the finite solver on
each pair independently. The step sequence is unrestricted here since
the two estimates already contain all the shift dependence. -/
theorem physical_finite_grid (j₀ m₀ N K₂ : ℕ) (room : conormalDepth j₀ m₀ ≤ N)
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
      (Cr : ConormalChartColumns G.kinetic Ncol), j₀ < Ncol →
    ∀ (J : ℕ → G.Mask) (J₂ : Phys → ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
      (S : Phys → F →L[ℂ] F) (η : Phys → ℝ) (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
      (image : ∀ h f, G.kinetic (S h f) = cutShift _ mη h (G.kinetic f))
      (step : ℕ → ℝ) (A₁ : ℝ), A₁ ≤ A →
    (∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (i j : Fin 3) (m n : ℕ),
      let h := step m • EuclideanSpace.single i (1:ℝ)
      let k := step n • EuclideanSpace.single j (1:ℝ)
      let Ci := Cr.quotient (step m)⁻¹ (S h) (cutShift _ mη h) (image h)
      let Cij := Ci.quotient (step n)⁻¹ (S k) (cutShift _ mη k) (image k)
      PhysicalPairPayment G Ci Cij J (J₂ k) χ j₀ m₀ N K₂ ε δ
        Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Rb B c A₁ A) →
    ∀ w : List ConormalGenerator, w.length ≤ j₀ → ∀ i : Fin 3,
      PhysicalPaidGrid G.fibre (J 0).value (χ 0) (G.kinetic.compLp (Cr.column w))
        mη step i m₀ ε Csecond := by
  obtain ⟨Csecond, pos, solve⟩ := physical_finite_second_sections j₀ m₀ N K₂ room Cy₂ Dcut
    hε he hZ hζ hκ hc₁ hc₂ hCy hK₂ hB hc hRb hA
  refine ⟨Csecond, pos, ?_⟩
  intro F Q K _ _ _ _ _ _ _ _ _ _ _ _ G Ncol Cr legal J J₂ χ S η mη image step A₁ h₁ pay w hw i
  unfold PhysicalPaidGrid
  intro j δ hδ small st hs m n
  let h := step m • EuclideanSpace.single i (1:ℝ)
  let k := step n • EuclideanSpace.single j (1:ℝ)
  let Ci := Cr.quotient (step m)⁻¹ (S h) (cutShift _ mη h) (image h)
  let Cij := Ci.quotient (step n)⁻¹ (S k) (cutShift _ mη k) (image k)
  have pair : PhysicalPairPayment G Ci Cij J (J₂ k) χ j₀ m₀ N K₂ ε δ
      Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Rb B c A₁ A := pay δ hδ small i j m n
  unfold PhysicalPairPayment at pair
  obtain ⟨P, masks, _, cuts, ordinary, correction⟩ := pair
  have cap := solve G Ci Cij legal P hδ small A₁ h₁ ordinary correction w st hw hs
  have val := grid_value G P w st cap
  have kinetic : G.kinetic.compLp (Cij.column w) =
      (physicalAxisOp (K := K) mη step j n).compLp
        ((physicalAxisOp (K := K) mη step i m).compLp (G.kinetic.compLp (Cr.column w))) :=
    physical_double_kinetic Cr (S h) (S k) (cutShift _ mη h) (cutShift _ mη k)
      (image h) (image k) (step m) (step n) w
  rw [masks, cuts, kinetic] at val
  exact val

end ThermalCrystals.Ground.ColumnEngine
