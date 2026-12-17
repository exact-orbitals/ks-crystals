import ThermalCrystals.Ground.TwoHoleTailPhysicalFiniteCaps
import ThermalCrystals.Ground.TwoHoleTailPhysicalGatedCut
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootRungs

/-! A common shift estimate for every finite first family. The value
of the next radial gate is unchanged by replacing the cut quotient
by its plain counterpart. No support hypothesis on the input column
or unmasked graph limit of a differentiated word is needed. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

/-- The first component also pays the moved masks with h and h+k.
The last component is the base and the two single-shift source
payments on the actual quotient. Use Cr or a finite Ci as C. -/
def PhysicalRadialCaps (G : AngularChartDomain F Q H 3)
    (J : ℕ → G.Mask) (J₂ : Phys → ℕ → F →L[ℂ] F)
    (S : Phys → F →L[ℂ] F) (η : Phys → ℝ)
    (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ) (χ : ℕ → ℝ → ℝ)
    (top : ℕ) (h₀ Bd α : ℝ) : Prop :=
  (∀ h : Phys, ‖h‖ < h₀ → ∀ j ≤ top, ∀ r f, ‖χ j r • J₂ h j f‖^2 ≤
    Bd * ‖χ (j+1) r • (J (j+1)).full f‖^2) ∧
  (∀ j ≤ top, ∀ (i : Fin 3) (t : ℝ) u,
    (J j).value (physicalCutOp (cutShift _ mη (t • EuclideanSpace.single i 1)) t u) =
      (J j).value (yQuot i t u)) ∧
  ∀ (i : Fin 3) (t : ℝ), t ≠ 0 → ‖t • EuclideanSpace.single i (1:ℝ)‖ < h₀ →
    ∀ {j₀ m₀ N Ncol : ℕ}, 2*N+3 ≤ top → ∀ {ε δ E : ℝ},
      0 < ε → ε < 1/4 → 0 < δ → 0 ≤ E →
    ∀ C : ConormalChartColumns G.kinetic Ncol,
      PhysicalWiderRoot G J χ C.column j₀ m₀ (N+1) ε δ E →
      let h := t • EuclideanSpace.single i (1:ℝ)
      PhysicalFirstPayments G J (J₂ h) χ C.column (physicalCutImage G.kinetic (S h) t (C.column []))
        j₀ m₀ N ε δ (physicalFirstCap E Bd α m₀)

theorem physical_radial_caps [TopologicalSpace.SeparableSpace F] (G : AngularChartDomain F Q H 3)
    (J : ℕ → G.Mask) (J₂ : Phys → ℕ → F →L[ℂ] F)
    (S : Phys → F →L[ℂ] F) (η : Phys → ℝ) (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (image : ∀ h f, G.kinetic (S h f) = cutShift _ mη h (G.kinetic f))
    {χ : ℕ → ℝ → ℝ} {top : ℕ} {r c b h₀ Bd α : ℝ}
    (cuts : PhysicalRootCutoffs top r c χ) (hh₀ : 0 < h₀) (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (T : ℕ → K →L[ℂ] K)
    (read : ∀ j u, ⇑((J j).value u) =ᵐ[μ] fun y => rootRadialCut h₀ j y • T j (u y))
    (norming : ∀ f, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ j, ‖G.dy j f‖^2)
    (plain : ∀ (i : Fin 3) (t : ℝ), t ≠ 0 → ∀ z : Lp F 2 μ,
      ∫ x, ‖yQuot i t ((G.kinetic.compLp z) x)‖^2 ≤ ‖z‖^2)
    (gate : ∀ (i : Fin 3) (t : ℝ), ‖t • EuclideanSpace.single i (1:ℝ)‖ < h₀ →
      ∀ j v, ‖(J j).value (yQuot i t v)‖ ≤ ‖yQuot i t ((J (j+1)).value v)‖)
    (hBd : 0 ≤ Bd) (emb : ‖G.embed‖^2 ≤ α)
    (dom : ∀ h : Phys, ‖h‖ < h₀ → ∀ j ≤ top, ∀ a f, ‖χ j a • J₂ h j f‖^2 ≤
      Bd * ‖χ (j+1) a • (J (j+1)).full f‖^2) :
    PhysicalRadialCaps G J J₂ S η mη χ top h₀ Bd α := by
  have hb : 0 < b := by
    have pos : 0 < (2*(top:ℝ)+2)*h₀ := by positivity
    linarith
  have agree (j : ℕ) (hj : j ≤ top) (i : Fin 3) (t : ℝ) (u : H) :
      (J j).value (physicalCutOp (cutShift _ mη (t • EuclideanSpace.single i 1)) t u) =
        (J j).value (yQuot i t u) := by
    refine physical_inner_cut_read (J j).value (rootRadialCut h₀ j) η mη (T j) (read j) ?_ i t u
    intro y hy
    have inside := physical_radial_root_support hh₀ room j hj (subset_tsupport _ hy)
    exact flat (closedBall_subset_ball (by linarith : b/4 < b/2) inside)
  refine ⟨dom, agree, ?_⟩
  intro i t nz small j₀ m₀ N Ncol lim ε δ E hε he hδ hE C wide h
  exact physical_finite_second_caps G J (J₂ h) cuts C (N := N) i t (S h)
    (cutShift _ mη h) (image h) (fun j hj => agree (j+1) (by omega) i t)
    norming (plain i t nz) (gate i t small) hε he hδ hE hBd emb
    (fun j hj => dom h small j (by omega)) wide

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
