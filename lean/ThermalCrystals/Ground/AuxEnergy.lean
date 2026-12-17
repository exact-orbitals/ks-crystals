import ThermalCrystals.Ground.AuxAxis
import ThermalCrystals.Ground.AuxProbe
import ThermalCrystals.Ground.AuxSplit

/-! A common scalar jet for the auxiliary frozen form and its receiver probes. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport GateKinetic JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- Choose the mixed jet before the tolerance. The trace bound from the
outer mask then supplies the smallness needed for each receiver probe. -/
def auxCell (green : T.TestGreen) (s L H D CT K r : ℝ) (η : NeutralSmear)
    (j : ℕ) (x : T.TestColumn j) (d : ℕ) (b : Fin (2*d+1)) : Prop :=
  ∃ J : List (Fin (2*d+3)) → List (Fin 3) → Chart d → ℂ,
    IsMixedSobolevJet (d+3) 2 J ∧
    mixedJetNormSq J (d+3) 2 ≤ ((|D|+1)*H)^2 * CT^2 ∧
    (T.auxFrozen green s j x d b =ᵐ[volume.restrict (ball 0 L)]
      fun z => formGauge (twoHoleKappa Z d) (M.charge T.p.1) z * J [] [] z) ∧
    ∀ ε : ℝ, (∀ y : Phys, ‖y‖ < L →
      let E := T.seq.ensemble j
      ‖E.twoHolePhysicalSmoothMask c R (2*s)
        (E.twoHoleSecondTrace (T.two j) c R Z (M.charge T.p.1) s d b y)‖ ≤ ε) →
      T.auxProbeAt s L H D CT K r ε η d j
        (fun y => (Real.exp (-(M.charge T.p.1) * ‖y‖) : ℂ) * mixedPointValue J 0 y)

/-- After discarding a finite prefix, every strict refinement has the
frozen scalar energy. This allows the same refinement for all harmonics. -/
theorem aux_energy (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0:ℝ), ∀ s > (0:ℝ), s ≤ s₀ →
    ∃ a > (0:ℝ), ∃ t₀ > (0:ℝ), ∃ r₀ > (0:ℝ),
    ∀ {η : NeutralSmear} {t r : ℝ}, GreenSmear t η.profile → t ≤ t₀ → 0 < r → r ≤ r₀ →
    ∀ {K L : ℝ}, 1 ≤ K → 0 < L → L ≤ a → ∀ {φ : ℕ → ℕ}, StrictMono φ →
    ∀ {green : T.TestGreen} {H D CT ρ : ℝ} {x : ∀ n, T.TestColumn (φ n)}
      {d : ℕ} {b : Fin (2*d+1)}, d ≤ T.q → L ≤ ρ →
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k ≤ T.q, ∀ (i : Fin (2*k+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s k i y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ ε ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ ε) →
    (∀ᶠ n in atTop, T.auxCell green s L H D CT K r η (φ n) (x n) d b) →
    ∃ N : ℕ, ∀ θ : ℕ → ℕ, StrictMono θ → (∀ n, N ≤ θ n) →
      TestedForm L (fun n => T.auxFrozen green s (φ (θ n)) (x (θ n)) d b) := by
  obtain ⟨s₀,hs₀,run⟩ := T.aux_probe mult
  refine ⟨s₀,hs₀,?_⟩
  intro s hs cut
  obtain ⟨a,ha,t₀,ht₀,r₀,hr₀,probe⟩ := run s hs cut
  refine ⟨a,ha,t₀,ht₀,r₀,hr₀,?_⟩
  intro η t r hη ht hr small K L hK hL fit φ mono green H D CT ρ x d b hd inc low cells
  unfold auxCell at cells
  obtain ⟨N,tail⟩ := eventually_atTop.mp cells
  refine ⟨N,?_⟩
  intro θ step late
  choose J reg cap read axis using fun n => tail (θ n) (late n)
  let f := fun n (y : Phys) => (Real.exp (-(M.charge T.p.1) * ‖y‖) : ℂ) * mixedPointValue (J n) 0 y
  have data (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, T.auxProbeAt s L H D CT K r ε η d (φ (θ n)) (f n) := by
    filter_upwards [step.tendsto_atTop.eventually (low ε hε)] with n hn
    exact axis n ε fun y hy => (hn d hd b y (hy.trans_le inc)).1
  have lim := probe hη ht hr small hK hL fit (mono.comp step) (f := f) data
  apply formEnergy.tested
  exact ⟨twoHoleKappa Z d,(M.charge T.p.1),((|D|+1)*H)^2 * CT^2,J,reg,cap,read,
    aux_axis_mass (d := d) (M.charge T.p.1) J reg cap lim⟩

end ThermalCrystals.Ground.CFinalGDRetained
