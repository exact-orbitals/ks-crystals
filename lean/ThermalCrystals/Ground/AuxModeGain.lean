import ThermalCrystals.Ground.AuxBand
import ThermalCrystals.Ground.AuxB

/-! Transfer the centred limit of the auxiliary polynomial through its
ninth-order error on the same subsequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport JOrigin

/-- Cancel the quadratic factor away from the null axis. The finite
volume estimates then hold simultaneously on a single conull set. -/
private theorem mode_gain_of_band {d : ℕ} {L D : ℝ} {f P : ℕ → Chart d → ℂ}
    (band : Band L (fun n z => ((‖z.1‖^2 : ℝ) : ℂ) * P n z))
    (cap : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ‖f n z - P n z‖ ≤ D * ‖z.1‖ ^ 9) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ AuxGain L (f ∘ θ) := by
  obtain ⟨θ,hθ,g,_,gain,lim⟩ := band id strictMono_id
  obtain ⟨N,late⟩ := eventually_atTop.mp (hθ.tendsto_atTop.eventually cap)
  have off : ∀ᵐ z : Chart d ∂volume, z.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne (0 : Dim (2*d+1)))
  refine ⟨θ,hθ,aux_gain_of_nine (D := D) gain ?_⟩
  filter_upwards [lim,ae_restrict_of_ae off,
    ae_all_iff.mpr fun n : {m : ℕ // N ≤ m} => late n.val n.property] with z hz hn he
  have nz : ((‖z.1‖^2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  have h : Tendsto (fun n => P (θ n) z) atTop (𝓝 (g z)) := by
    have cancel {c w : ℂ} {u : ℕ → ℂ} (hc : c ≠ 0)
        (h : Tendsto (fun n => c * u n) atTop (𝓝 (c * w))) :
        Tendsto u atTop (𝓝 w) := by
      have out := h.const_mul c⁻¹
      rw [inv_mul_cancel_left₀ hc] at out
      exact out.congr' (Eventually.of_forall fun n => inv_mul_cancel_left₀ hc (u n))
    exact cancel nz hz
  intro δ hδ
  filter_upwards [Metric.tendsto_nhds.mp h δ hδ,eventually_ge_atTop N] with n hl hn'
  rw [← dist_eq_norm]
  refine (dist_triangle _ (P (θ n) z) _).trans (add_le_add ?_ hl.le)
  rw [dist_eq_norm]
  exact he ⟨n,hn'⟩

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Select all pair coefficients first and then the finitely many masked
harmonics. The actual source needs only a bound on the remaining error. -/
theorem aux_mode_gain {green : T.TestGreen} {s L ρ U D Cm : ℝ} {φ : ℕ → ℕ}
    {x : ∀ n, T.TestColumn (φ n)} {d : ℕ} {f : ℕ → Chart d → ℂ}
    (hd : d ≤ T.q) (mono : StrictMono φ) (cut : L < ‖R-c‖ / 2)
    (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ)
    (test : ∀ᶠ n in atTop, T.axisTest s U (φ n) (x n))
    (γ : ∀ n t, (Fin t → Fin 3) → SectorConfig N(φ n) → ℝ)
    (gate : ∀ᶠ n in atTop, ∀ t ι, BddSymbol (fun p : ColumnIndex' N(φ n) => γ n t ι p.2.2.2) ∧
      ∀ q, |γ n t ι q| ≤ 1)
    (b : Fin (2*d+1))
    (cap : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ‖f n z - T.auxModes green (φ n) (x n) Cm (γ n) d b (T.q+8) z‖ ≤ D * ‖z.1‖ ^ 9) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ AuxGain L (f ∘ θ) := by
  obtain ⟨χ,hχ,G,C,nn,cG,lG,lim⟩ := T.wide_pair_field (T.q+8) green mono hL cut
  have sub : T.liftEnergy s L (φ ∘ χ) := by
    intro e he i
    obtain ⟨B,h⟩ := lift e he i
    exact ⟨B,hχ.tendsto_atTop.eventually h⟩
  have band := T.aux_band (green := green) (Cm := Cm) (φ := φ ∘ χ)
    (x := fun n => x (χ n)) (m := T.q+8) hd le_rfl fit
    (fun ε hε => hχ.tendsto_atTop.eventually (low ε hε)) hs hL sub
    (hχ.tendsto_atTop.eventually test) (fun n => γ (χ n))
    (hχ.tendsto_atTop.eventually gate) b G nn cG lG lim
  obtain ⟨θ,hθ,gain⟩ := mode_gain_of_band (f := f ∘ χ) (D := D) band
    (hχ.tendsto_atTop.eventually cap)
  exact ⟨χ ∘ θ,hχ.comp hθ,gain⟩

end CFinalGDRetained
end ThermalCrystals.Ground
