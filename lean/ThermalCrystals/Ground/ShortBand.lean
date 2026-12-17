import ThermalCrystals.Ground.BandSum
import ThermalCrystals.Ground.OneBandLimit
import ThermalCrystals.Ground.HighGain
import ThermalCrystals.Ground.HighHarmonic
import ThermalCrystals.Ground.LowHarmonic
import ThermalCrystals.Ground.BandPair

/-! All Taylor orders beyond one belong to row four. After dividing by
the quadratic power, the only terms without a further quadratic factor
have degree at most q. Their axes already vanish on the selected ball. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport JOrigin

namespace JOrigin.Band
variable {q : ℕ} {L : ℝ} {f g : ℕ → Chart q → ℂ}

theorem eventuallyEq (hf : Band L f) (eq : ∀ᶠ n in atTop, ∀ z, f n z = g n z) : Band L g := by
  intro δ hδ
  obtain ⟨θ,hθ,u,cu,gu,lu⟩ := hf δ hδ
  refine ⟨θ,hθ,u,cu,gu,?_⟩
  filter_upwards [lu] with z hz
  exact hz.congr' (((hδ.comp hθ).tendsto_atTop.eventually eq).mono fun _ h => h z)

theorem weight (hf : Band L f) (c : ℂ) (m : ℕ) :
    Band L (fun n z => c * ((‖z.1‖^m : ℝ) : ℂ) * f n z) := by
  intro δ hδ
  obtain ⟨θ,hθ,u,cu,gu,lu⟩ := hf δ hδ
  refine ⟨θ,hθ,fun z => c * (((‖z.1‖^m : ℝ) : ℂ) * u z),
    continuousOn_const.mul (ContinuousOn.mul (by fun_prop) cu),
    (gu.power m).const_mul c,?_⟩
  filter_upwards [lu] with z hz
  convert hz.const_mul (c * ((‖z.1‖^m : ℝ) : ℂ)) using 2
  ring

theorem pair (hf : Band L f) (p : ℕ → Phys → ℂ) (v : Phys → ℂ)
    {C : ℝ} (nn : 0 ≤ C) (cv : Continuous v) (step : ∀ y, ‖v y - v 0‖ ≤ C * ‖y‖)
    (lim : ∀ y, ‖y‖ ≤ L → Tendsto (fun n => p n y) atTop (𝓝 (v y))) :
    Band L (fun n z => p n z.2 * f n z) := by
  intro δ hδ
  obtain ⟨θ,hθ,u,cu,gu,lu⟩ := hf δ hδ
  refine ⟨θ,hθ,fun z => v z.2 * u z,(cv.comp continuous_snd).continuousOn.mul cu,
    gu.pair v nn step,?_⟩
  filter_upwards [lu,ae_restrict_mem measurableSet_ball] with z hz mem
  rw [mul_left_comm]
  exact ((lim z.2 ((norm_snd_le z).trans (mem_ball_zero_iff.mp mem).le)).comp
    (hδ.comp hθ).tendsto_atTop).mul hz

end JOrigin.Band

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- A low harmonic has a centred limit after extracting the quadratic factor.
For higher harmonics the two remaining powers supply the centred gain. -/
theorem harmonic_band (target : ℕ) {s L ρ D : ℝ} {φ : ℕ → ℕ} {e : ℕ}
    (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ)
    (wide : e ≤ 2*T.q+8) (i : Fin (2*e+1)) (w : ℝ) (k : ℕ)
    (two : 2 ≤ k) (many : e > T.q → 4 ≤ k)
    (X : ∀ n, T.TestColumn (φ n)) (fixed : ∀ᶠ n in atTop, T.axisTest s D (φ n) (X n)) :
    Band L (fun n (z : Chart target) => ((w * ‖z.1‖^k : ℝ) : ℂ) * inner ℂ (X n)
      ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R e i ‖z.1‖ z.2)) := by
  let V := fun n (z : Chart target) =>
    (T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R e i ‖z.1‖ z.2
  suffices raw : ∃ m : ℕ, m ≤ k ∧ Band L
      (fun n z => ((‖z.1‖^m : ℝ) : ℂ) * inner ℂ (X n) (V n z)) by
    obtain ⟨m,hm,bm⟩ := raw
    refine (bm.weight w (k-m)).congr fun n z => ?_
    rw [← mul_assoc, mul_assoc (w : ℂ), ← Complex.ofReal_mul, ← pow_add,
      Nat.sub_add_cancel hm, ← Complex.ofReal_mul]
  have sub (δ : ℕ → ℕ) (hδ : StrictMono δ) : T.liftEnergy s L (φ ∘ δ) := by
    intro d hd a
    obtain ⟨D,h⟩ := lift d hd a
    exact ⟨D,hδ.tendsto_atTop.eventually h⟩
  by_cases small : e ≤ T.q
  · refine ⟨2,two,?_⟩
    intro δ hδ
    obtain ⟨θ,hθ,g,cg,gg,lg⟩ := T.low_harmonic target (X := fun n => X (δ n)) small fit
      (fun ε hε => hδ.tendsto_atTop.eventually (low ε hε)) hs hL (sub δ hδ)
      (hδ.tendsto_atTop.eventually fixed) i
    refine ⟨θ,hθ,g,cg,gg,?_⟩
    filter_upwards [lg] with z hz
    exact hz.const_mul _
  · refine ⟨4,many (by omega),?_⟩
    intro δ hδ
    obtain ⟨θ,hθ,W,lg⟩ := T.high_harmonic target (X := fun n => X (δ n)) wide (sub δ hδ)
      (hδ.tendsto_atTop.eventually fixed) i
    have gain := high_gain target (twoHoleKappa Z e) (M.charge T.p.1) W
    refine ⟨θ,hθ,_,gain.1.continuousOn,gain.2,?_⟩
    filter_upwards [lg] with z hz
    rw [← mul_assoc, ← Complex.ofReal_mul, ← pow_add]
    exact hz.const_mul _

def restModes (green : T.TestGreen) (j : ℕ) (x : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) : ℂ :=
  positiveModes T.q b ‖z.1‖ (T.q+8)
    (fun t ι e i => if t = 1 then 0 else T.measuredModes green j x z t ι e i)

/-- Extract a single centred coefficient for the finite remainder. Both
the tagged and untagged tests use the same physical lift. -/
theorem finite_band {green : T.TestGreen} {s L ρ B U C : ℝ} {φ : ℕ → ℕ}
    {x : ∀ n, T.TestColumn (φ n)}
    (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ)
    (test : ∀ᶠ n in atTop, T.axisTest s U (φ n) (x n))
    (taylor : ∀ᶠ n in atTop, ∀ t, 1 ≤ t → t ≤ T.q + 8 → ∀ ι : Fin t → Fin 3,
      (⇑(T.lowerTest green s (φ n) (x n) t ι) =ᵐ[columnMeasure' S(φ n) N(φ n)]
        fun p => (T.lowerCoeff green (φ n) t ι p.2.2.2 : ℂ) * x n p) ∧
      T.axisTest s (B*U) (φ n) (T.lowerTest green s (φ n) (x n) t ι))
    (b : Fin (2*T.q+1)) (G : (j : ℕ) → (Fin j → Fin 3) → Phys → ℂ)
    (nn : 0 ≤ C) (cG : ∀ j ι, Continuous (G j ι))
    (lG : ∀ j ι y, ‖G j ι y - G j ι 0‖ ≤ C * ‖y‖)
    (lim : ∀ j : ℕ, 1 ≤ j → j ≤ T.q+8 → ∀ (ι : Fin j → Fin 3) (y : Phys), ‖y‖ ≤ L →
      Tendsto (fun n => (pairCoeff (S(φ n).lift (green (φ n)).value) (R-c) y j ι : ℂ))
        atTop (𝓝 (G j ι y))) :
    Band L (fun n => T.restModes green (φ n) (x n) b) := by
  classical
  unfold restModes positiveModes
  refine Band.sum _ fun j hj => Band.sum _ fun ι _ =>
    Band.sum _ fun e he => Band.sum _ fun i _ => ?_
  rw [Finset.mem_range] at hj he
  by_cases keep : T.q+2 ≤ j+e
  case neg =>
    simp only [ite_eq_right keep]
    exact Band.zero
  simp only [ite_eq_left keep]
  by_cases one : j = 1
  · simp only [ite_eq_left one, mul_zero]
    exact Band.zero
  simp only [ite_eq_right one]
  by_cases odd : Odd (j+T.q+e)
  · simp only [theoremJ_coupling_eq_zero b ι i (Or.inr (Or.inr odd)),mul_zero,zero_mul,
      Complex.ofReal_zero]
    exact Band.zero
  have pos : 1 ≤ j := by omega
  have up : j ≤ T.q+8 := by omega
  have wide : e ≤ 2*T.q+8 := by omega
  let k := j+e-T.q
  have many : e > T.q → 4 ≤ k := by
    intro h
    unfold k
    by_contra hlt
    apply odd
    exact ⟨T.q+1,by omega⟩
  let V := fun n (z : Chart T.q) =>
    (T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R e i ‖z.1‖ z.2
  let w := (j.factorial : ℝ)⁻¹ * theoremJ_coupling T.q b ι e i
  let a := fun z : Chart T.q => ((w * ‖z.1‖^k : ℝ) : ℂ)
  have term {D : ℝ} (X : ∀ n, T.TestColumn (φ n))
      (fixed : ∀ᶠ n in atTop, T.axisTest s D (φ n) (X n)) :
      Band L (fun n z => a z * inner ℂ (X n) (V n z)) :=
    T.harmonic_band T.q fit low hs hL lift wide i w k (by unfold k; omega) many X fixed
  let p := fun n y => (pairCoeff (S(φ n).lift (green (φ n)).value) (R-c) y j ι : ℂ)
  have tagged := term (fun n => T.lowerTest green s (φ n) (x n) j ι)
    (D := B*U) (taylor.mono fun _ h => (h j pos up ι).2)
  have bare := (term x test).pair p (G j ι) nn (cG j ι) (lG j ι) (lim j pos up ι)
  refine (tagged.add bare).eventuallyEq ?_
  filter_upwards [taylor] with n hn z
  rw [T.inner_lowerTest (hn j pos up ι).1]
  unfold measuredModes
  simp only [ite_eq_right (show j ≠ 0 by omega),mul_add]
  rw [mul_left_comm (p n z.2) (a z)]
  rfl

end CFinalGDRetained
end ThermalCrystals.Ground
