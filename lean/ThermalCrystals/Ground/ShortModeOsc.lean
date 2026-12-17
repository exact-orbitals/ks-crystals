import ThermalCrystals.Ground.ShortPositiveOsc
import ThermalCrystals.Ground.ShortModeBound
import ThermalCrystals.Ground.ShortPairCap
import ThermalCrystals.Ground.ShortPairDiff

/-! Column variation suffices for the entire positive angular band.
The Taylor word and the two tests do not enter the physical input. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin
open private JOrigin.ae_receiver_sphere from ThermalCrystals.Ground.ShortPairDiff

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Variation from a bounded reference column at the same primary radius.
No point value of the raw column on the axis is required. -/
def modeVariation (s L : ℝ) (φ : ℕ → ℕ) : Prop :=
  ∀ e ≤ 2*T.q+8, ∀ i : Fin (2*e+1), ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop,
    ∃ w : PartialWaveSpace T.q → ℝ → T.TestColumn (φ n),
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
        let E := T.seq.ensemble (φ n)
        let v := E.twoHoleHarmonicCoeff (T.two (φ n)) c R e i ‖z.1‖ z.2
        ‖w z.1 (‖z.2‖)‖ ≤ D ∧ ‖E.twoHolePhysicalSmoothMask c R (2*s) v - w z.1 (‖z.2‖)‖ ≤ D * ‖z.2‖^(1/2:ℝ)

theorem mode_osc {green : T.TestGreen} {s L B U : ℝ} {φ : ℕ → ℕ}
    {x : ∀ n, T.TestColumn (φ n)}
    (hL : 0 < L) (cut : L < ‖R-c‖ / 2) (mono : StrictMono φ)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (b : Fin (2*T.q+1))
    (variation : T.modeVariation s L φ)
    (test : ∀ᶠ n in atTop, T.axisTest s U (φ n) (x n))
    (taylor : ∀ᶠ n in atTop, ∀ t, 1 ≤ t → t ≤ T.q + 8 → ∀ ι : Fin t → Fin 3,
      (⇑(T.lowerTest green s (φ n) (x n) t ι) =ᵐ[columnMeasure' S(φ n) N(φ n)]
        fun p => (T.lowerCoeff green (φ n) t ι p.2.2.2 : ℂ) * x n p) ∧
      T.axisTest s (B*U) (φ n) (T.lowerTest green s (φ n) (x n) t ι)) :
    ReceiverDifference L (fun n z => positiveModes T.q b ‖z.1‖ (T.q+8)
      (T.measuredModes green (φ n) (x n) z)) := by
  obtain ⟨K,hK,cap⟩ := T.lower_pair_cap (T.q+8) green mono hL cut
  refine positive_osc b (T.q+8) (fun n => T.measuredModes green (φ n) (x n)) ?_
  intro t ht α e he _ i _
  by_cases zero : t = 0
  · refine ⟨0,le_rfl,Eventually.of_forall fun n => Eventually.of_forall fun z =>
      ⟨0,Eventually.of_forall fun ω => ?_⟩⟩
    simp [measuredModes,zero]
  obtain ⟨D,hD,columns⟩ := variation e (by omega) i
  refine ⟨(B+K)*U*D,by positivity,?_⟩
  filter_upwards [test,taylor,cap,columns] with n hx htay hpair hw
  obtain ⟨w,approx⟩ := hw
  have hpos := Nat.one_le_iff_ne_zero.mpr zero
  obtain ⟨act,hu⟩ := htay t hpos ht α
  let u := T.lowerTest green s (φ n) (x n) t α
  let E := T.seq.ensemble (φ n)
  let g := fun y => (pairCoeff (S(φ n).lift (green (φ n)).value) (R-c) y t α : ℂ)
  have sliced := JOrigin.ae_receiver_sphere ((ae_restrict_iff' measurableSet_ball).mp approx)
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae sliced] with z hz hs
  refine ⟨inner ℂ u (w z.1 (‖z.2‖)) + g 0 * inner ℂ (x n) (w z.1 (‖z.2‖)),?_⟩
  filter_upwards [hs] with ω hω
  let y := ‖z.2‖ • (ω : Phys)
  let v := E.twoHoleHarmonicCoeff (T.two (φ n)) c R e i ‖z.1‖ y
  have normY : ‖y‖ = ‖z.2‖ := by
    unfold y
    rw [norm_smul,norm_norm,norm_eq_of_mem_sphere ω,mul_one]
  have mem := theoremJ_sphere_point_mem_ball hz ω
  obtain ⟨bw,diff⟩ := hω mem
  change ‖w z.1 (‖y‖)‖ ≤ D at bw
  obtain ⟨ga,gb⟩ := hpair t hpos ht α y (by
    rw [normY]
    exact (norm_snd_le z).trans (mem_ball_zero_iff.mp hz).le)
  change ‖(if t = 0 then 0 else testedSymbol (x n) v
    (fun p => T.lowerCoeff green (φ n) t α p.2.2.2) + g y * inner ℂ (x n) v) -
    (inner ℂ u (w z.1 (‖z.2‖)) + g 0 * inner ℂ (x n) (w z.1 (‖z.2‖)))‖ ≤ _
  have first : testedSymbol (x n) v (fun p => T.lowerCoeff green (φ n) t α p.2.2.2) =
      inner ℂ u v := (T.inner_lowerTest act v).symm
  rw [if_neg zero,first,← T.inner_mask hu v,← T.inner_mask hx v,← normY]
  exact tested_mode_bound hB hU hD hK (norm_nonneg y) hu.1 hx.1 bw diff ga gb

end ThermalCrystals.Ground.CFinalGDRetained
