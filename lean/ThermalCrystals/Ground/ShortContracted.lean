import ThermalCrystals.Ground.ShortHarmonics
import ThermalCrystals.Ground.ShortEvenTransfer
import ThermalCrystals.Ground.ShortScalarRow

/-! Contract degree q+1 before separating the receiver trace from the radial gain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin
open private JOrigin.radial_reading from ThermalCrystals.Ground.ShortScalarRow

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "Idx" => Fin (2*(T.q+1)+1)

/-- The detector and its first-tag derivatives may be tested together.
The resulting limits hold on the entire smaller chart, including the axis. -/
theorem contracted_rows {s L U : ℝ} {φ : ℕ → ℕ} {I : Type} [Finite I]
    {X : I → ∀ n, T.TestColumn (φ n)} (b : Fin (2*T.q+1))
    (lift : T.liftEnergy s L φ) (fixed : ∀ i, ∀ᶠ n in atTop, T.axisTest s U (φ n) (X i n)) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧
    ∃ (u : I → ℕ → Idx → Chart (T.q+1) → ℂ)
      (π : I → Fin 3 → Phys → ℂ) (ρ : I → Fin 3 → Chart T.q → ℂ),
    (∀ i n a, ContinuousOn (u i n a) (ball 0 L) ∧
      u i n a =ᵐ[volume.restrict (ball 0 L)]
        (T.seq.ensemble (φ (θ n))).twoHoleTestedScalar (T.two (φ (θ n))) c R
          (T.q+1) a (X i (θ n))) ∧
    ∀ i j, Continuous (π i j) ∧ Continuous (ρ i j) ∧ CentredGain (ρ i j) ∧
      (∀ y, ρ i j (0,y) = 0) ∧
      ∀ z ∈ ball (0 : Chart T.q) L,
        Tendsto (fun n => ∑ a : Idx, (theoremJ_gradCoeff T.q a b j : ℂ) *
          radialTransfer (T.q+1) T.q (u i n a) z) atTop
          (𝓝 ((Real.exp (-((Z / ((T.q:ℝ)+2)) * ‖z.1‖)) : ℂ) * (π i j z.2 + ρ i j z))) := by
  obtain ⟨θ,hθ,u,W,rep,conv⟩ := T.harmonic_rows (X := X) lift fixed
  let κ := twoHoleKappa Z (T.q+1)
  let G := @formGauge (T.q+1) κ (M.charge T.p.1)
  have radial (i : I) (a : Idx) :
      TagRadialOn (fun z => G z * MixedSobolev.representative (W i a) z) (ball 0 L) := by
    intro x x' y mem eq
    refine tendsto_nhds_unique (conv i a (x,y)) ((conv i a (x',y)).congr' ?_)
    refine Eventually.of_forall fun n => Eq.symm (JOrigin.radial_reading ?_ (rep i n a).1
      (rep i n a).2.symm x x' y mem eq)
    intro v v' w _ e
    simp only [GroundCell.twoHoleTestedScalar,e]
  let cf := fun (j : Fin 3) (a : Idx) => (theoremJ_gradCoeff T.q a b j : ℂ)
  let V := fun i j => ∑ a : Idx, cf j a • W i a
  have eval (i : I) (j : Fin 3) (z : Chart (T.q+1)) :
      G z * MixedSobolev.representative (V i j) z =
        ∑ a : Idx, cf j a * (G z * MixedSobolev.representative (W i a) z) := by
    simp only [V,MixedSobolev.representative,inner_sum,inner_smul_right,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm ..
  have rad (i : I) (j : Fin 3) :
      TagRadialOn (fun z => G z * MixedSobolev.representative (V i j) z) (ball 0 L) := by
    intro x x' y mem eq
    dsimp only
    rw [eval,eval]
    exact Finset.sum_congr rfl fun a _ => congrArg (cf j a * ·) (radial i a x x' y mem eq)
  choose π ρ cp cr gain zero limit using fun i j => even_transfer (V i j) (rad i j)
  refine ⟨θ,hθ,u,π,ρ,rep,fun i j => ⟨cp i j,cr i j,gain i j,zero i j,?_⟩⟩
  intro z hz
  have hk : κ = Z / ((T.q:ℝ)+2) := by unfold κ twoHoleKappa; push_cast; ring
  rw [← hk,← limit i j z hz]
  unfold radialTransfer
  let w := (‖z.1‖ • chartUnit (T.q+1), z.2)
  change Tendsto _ atTop (𝓝 (G w * MixedSobolev.representative (V i j) w))
  rw [eval]
  exact tendsto_finsetSum Finset.univ fun a _ => (conv i a w).const_mul (cf j a)

end ThermalCrystals.Ground.CFinalGDRetained
