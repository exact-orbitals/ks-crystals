import ThermalCrystals.Ground.TwoHoleTailPhysicalAnnulusPaid
import ThermalCrystals.Ground.TwoHoleTailPhysicalAnnulusSum
import ThermalCrystals.Ground.TwoHoleTailPhysicalRetainedWeak
import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticRows
import ThermalCrystals.Ground.TwoHoleTailPhysicalSourceGrid

/-! Read one row at the last legal weighted slot. The local graphs
are the ones of the kinetic dilation statement. The word map can
be supplied by the separate T3 bundle with all three equations by
reflexivity. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volX" => (volume : Measure Phys)
local notation "Slots" => Unit ⊕ (Fin 3 ⊕ (Fin 3 × Fin 3))
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]

local notation "H" => Lp K 2 volX

/-- Recover the last field of the paired read on the supplied
graph. Injectivity identifies it before the weighted stage is read. -/
theorem physical_annulus_double (G : AngularChartDomain F Q H 3)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (B : H →L[ℂ] H)
    (U V : Lp F 2 volX) (i j : Fin 3) {η : Phys → ℝ}
    (mη : MemLp (fun y => (η y : ℂ)) ⊤ volX) (step : ℕ → ℝ)
    {k m₀ : ℕ} {t ε E₁ C : ℝ}
    (paid : PhysicalPairedSections G J χ B U i mη step m₀ ε E₁ C)
    (read : ∀ᵐ x ∂volX, (G.kinetic.compLp V) x = χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp U) x))
    (slot : (ConormalStage.weighted k).slot ≤ m₀+2)
    (ha : 0 ≤ angularExponent k ε) (ht : 0 < t) (unit : t ≤ 1)
    (core : ∀ r : ℝ, r ≤ 2*t → χ 0 r = 1) :
    (∫ x in {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t},
      ‖(J 0).value.compLp (angularTail k (B.compLp ((G.dy j).compLp V))) x‖^2) ≤
      4*(5:ℝ)^(angularExponent k ε) * (5*(5*(C+1)+1)) * t^3 * t^(2*((k:ℝ)-ε)) := by
  obtain ⟨Z, _, got, sections⟩ := paid
  have same : Z = V := by
    apply Lp.ext
    filter_upwards [got, read, G.kinetic.coeFn_compLp Z, G.kinetic.coeFn_compLp V]
      with x hz hv ez ev
    apply (G.embed_inj.comp G.spec_inj : Function.Injective G.kinetic)
    change G.kinetic (Z x) = G.kinetic (V x)
    rw [← ez, ← ev, hz, hv]
  subst Z
  obtain ⟨D, vec, mask, cut, energy⟩ := (sections j t ht unit (.weighted k) slot).2.2.2
  exact physical_annulus_paid (k := k) (ε := ε) D vec mask cut ha ht core energy

/-- Use the same column function for both lower payments and the
paired graph. The empty word and its dilation use this same lemma. -/
theorem physical_annulus_row
    (word : Slots → List (Fin 3)) (zero : word (.inl ()) = [])
    (axis : ∀ i, word (.inr (.inl i)) = [i])
    (pair : ∀ i j, word (.inr (.inr (i,j))) = [j,i])
    (G : AngularChartDomain F Q H 3) {top j₀ m₀ : ℕ} {b r ε E₀ E₁ C : ℝ}
    (p₀ : PhysicalPairScales top b r) (hε : 0 < ε) (he : ε < 1/4)
    (J : ℕ → G.Mask) (B : H →L[ℂ] H) {η : Phys → ℝ}
    (mη : MemLp (fun y => (η y : ℂ)) ⊤ volX)
    (S : Phys → F →L[ℂ] F) (col : List ConormalGenerator → Lp F 2 volX)
    (contract : ∀ z, ‖(J 0).value z‖ ≤ ‖(J 1).value z‖)
    (weak : PhysicalRetainedWeak G (J 1).value S p₀.step)
    (lower : PhysicalLowerSections G (J 1) (p₀.χ 1) col S p₀.step j₀ m₀ ε E₀ E₁)
    (w : List ConormalGenerator) (hw : w.length ≤ j₀)
    (paid : ∀ i, PhysicalPairedSections G J p₀.χ B (col w) i mη p₀.step m₀ ε E₁ C)
    (V : Fin 3 → Lp F 2 volX)
    (read : ∀ i, ∀ᵐ x ∂volX, (G.kinetic.compLp (V i)) x =
      p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (col w)) x))
    {t : ℝ} (ht : 0 < t) (unit : t ≤ 1) (room : 2*t ≤ r/(2*((top:ℝ)+2))) :
    let k := m₀+1
    let u := fun j => physicalKineticWord G (J 0).value B k (col w) V (word j)
    let cost := fun E : ℝ => 4*(5:ℝ)^(angularExponent k ε) * E * t^3 * t^(2*((k:ℝ)-ε))
    (∫⁻ x in {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}, ENNReal.ofReal (∑ j, ‖u j x‖^2)) ≤
      ENNReal.ofReal (cost E₀ + 3*cost E₁ + 9*cost (5*(5*(C+1)+1))) := by
  intro k u cost
  have ha : 0 ≤ angularExponent k ε := (stage_hyps (.weighted k) hε he).1
  have legal : (ConormalStage.weighted k).slot ≤ m₀+2 := le_rfl
  have lo := lower t ht unit w (.weighted k) hw legal
  have core (j : ℕ) (s : ℝ) (hs : s ≤ 2*t) : p₀.χ j s = 1 :=
    p₀.cuts.core j s (hs.trans room)
  let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
  refine physical_annulus_sum A u (A := cost E₀) (B := cost E₁) (C := cost (5*(5*(C+1)+1))) ?_ ?_ ?_
  · unfold u
    rw [zero]
    exact (physical_annulus_gate A (J 0).value (J 1).value contract
      (angularTail k (G.kinetic.compLp (col w)))).trans
      (physical_annulus_root G (J 1) (p₀.χ 1) (col w) ha ht (core 1) lo.1)
  · intro i
    unfold u
    rw [axis i]
    let q := fun m : ℕ =>
      let h := p₀.step m • EuclideanSpace.single i (1:ℝ)
      (p₀.step m)⁻¹ • ((S h).compLp (col w) - col w)
    exact physical_annulus_axis G (J 1) (p₀.χ 1) (J 0).value contract q
      ((G.dy i).compLp (col w)) ha ht (core 1) (lo.2 i) (weak (col w) i k)
  · intro i j
    unfold u
    rw [pair i j]
    exact physical_annulus_double G J p₀.χ B (col w) (V i) i j mη p₀.step
      (paid i) (read i) legal ha ht unit (core 0)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
