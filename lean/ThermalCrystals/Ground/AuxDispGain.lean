import ThermalCrystals.Ground.AuxCombine
import ThermalCrystals.Ground.AuxExpand
import ThermalCrystals.Ground.AuxModeGain
import ThermalCrystals.Ground.AuxMotion
import ThermalCrystals.Ground.AuxSphere

/-! The two physical increments on one supported auxiliary test. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Only the first-tag polynomial needs a further subsequence. The
receiver estimate passes to that same subsequence. -/
theorem aux_disp_gain (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ →
    ∃ a > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
    ∀ {η : NeutralSmear} {t r : ℝ}, GreenSmear t η.profile → t ≤ t₀ → 0 < r → r ≤ r₀ →
    ∀ {K U L ρ D : ℝ} {green : T.TestGreen} {φ : ℕ → ℕ} {x : ∀ n, T.TestColumn (φ n)}
      {d : ℕ} (b : Fin (2*d+1)), d ≤ T.q → 0 < L → L ≤ a → L ≤ ρ → StrictMono φ →
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ e ≤ T.q, ∀ (i : Fin (2*e+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s e i y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ ε ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ ε) →
    T.liftEnergy s L φ → 0 ≤ D →
    (∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      T.sphereMass s (φ n) z ≤ ENNReal.ofReal D) →
    (∀ᶠ n in atTop, T.axisTest s U (φ n) (x n) ∧
      ∀ᵐ p ∂columnMeasure' S(φ n) N(φ n), x n p ≠ 0 → T.auxPlateau η r s K (φ n) p) →
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ AuxGain L (fun n => T.auxDisp green s (φ (θ n)) (x (θ n)) d b) := by
  obtain ⟨s₁,hs₁,expand⟩ := T.aux_expand mult
  obtain ⟨s₂,hs₂,move⟩ := T.aux_motion mult
  refine ⟨min s₁ s₂,lt_min hs₁ hs₂,?_⟩
  intro s hs small
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp small
  obtain ⟨a,ha,t₁,ht₁,r₁,hr₁,first⟩ := expand s hs h₁
  obtain ⟨t₂,ht₂,r₂,hr₂,second⟩ := move s hs h₂
  have sep : 0 < ‖R-c‖ / 2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr T.pair.ne_centre))
  refine ⟨min a (‖R-c‖ / 2 / 2),lt_min ha (half_pos sep),
    min t₁ t₂,lt_min ht₁ ht₂,min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro η t r hη ht hr cut K U L ρ D green φ x d b hd hL le fit mono low lift hD mass tests
  obtain ⟨ta,tb⟩ := le_min_iff.mp ht
  obtain ⟨ra,rb⟩ := le_min_iff.mp cut
  obtain ⟨la,lb⟩ := le_min_iff.mp le
  have motion := second (η := η) hη tb hr rb (green := green) (φ := φ) (x := x) (d := d)
    b hd hL fit mono low lift tests
  obtain ⟨Cm,_,gates⟩ := first (η := η) hη ta hr ra K
  obtain ⟨γ,gate,polynomial⟩ := gates green
  obtain ⟨H,_,expandAt⟩ := polynomial hL la d hd b
  let F := fun n => (T.seq.ensemble (φ n)).twoHoleTestedBSource
    (T.two (φ n)) (green (φ n)) c R s d b (x n)
  have error : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ‖F n z - T.auxModes green (φ n) (x n) Cm (γ (φ n)) d b (T.q+8) z‖ ≤
        H * U * D * ‖z.1‖^9 := by
    filter_upwards [tests,mass,mono.tendsto_atTop.eventually expandAt] with n hx hm he
    filter_upwards [he hx.1 hx.2,T.aux_sphere d hm] with z hz bound
    exact hz.2 D hD bound
  obtain ⟨θ,hθ,gain⟩ := T.aux_mode_gain (green := green) (Cm := Cm)
    (φ := φ) (x := x) (f := F) (D := H * U * D)
    hd mono (lb.trans_lt (half_lt_self sep)) fit low hs hL lift (tests.mono fun _ h => h.1)
    (fun n => γ (φ n)) (mono.tendsto_atTop.eventually gate) b error
  exact ⟨θ,hθ,(motion.subseq hθ).add gain⟩

end ThermalCrystals.Ground.CFinalGDRetained
