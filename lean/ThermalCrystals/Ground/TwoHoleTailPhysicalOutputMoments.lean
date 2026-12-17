import ThermalCrystals.Ground.TwoHoleTailMomentBridge
import ThermalCrystals.Ground.TwoHoleTailPads

/-! A single moment at the finest physical scale pays all five
output depths and every wider rung, with the same threshold. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary ColumnEngine GateKinetic Transport

local notation "μ" => (volume : Measure Phys)

private theorem output_rung_scale (δ : ℝ) {i j top : ℕ} (hi : i ≤ 4) (hj : j ≤ top) :
    8 * (δ / (2:ℝ)^i) / 2^j =
      2^(top+4-(i+j)) * fieldLadderRadius (8*δ / 2^(top+4)) 0 := by
  have power : (2:ℝ)^(top+4) = 2^(top+4-(i+j)) * (2^i * 2^j) := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega : i+j ≤ top+4)]
  unfold fieldLadderRadius
  rw [pow_zero, div_one, power]
  field_simp <;> ring

/-- No weight or depth is chosen before the mass cap. The count
budget is increased by the actual number of rung increments. -/
theorem physical_output_moments {Λ : Lattice} (M : NeutralMotif Λ)
    {c R : Phys} (hne : c ≠ R) (top : ℕ) :
    ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ a > (0 : ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ (qmax : ℝ), 0 ≤ qmax → ∀ r_obs : ℝ, r_obs < a →
    ∃ Cm ≥ (0 : ℝ), ∃ L : ℕ, ∀ l, L ≤ l → ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q*l^3) (_ : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
      (i : ℕ) (p q : ℝ), i ≤ 4 → 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ qmax →
      ∀ j ≤ top, ∀ r s : ℝ, r < a/2 → s ≤ a/2 →
      let Z := twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)
      let ζ := twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) R)
      ∫⁻ z in closedBall (0:Phys) r ×ˢ ball (0:Phys) s,
        ‖twoHoleColumnMult (Λ.supercell l hl)
          (Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q + (j : ℝ)/2) (δ/(2:ℝ)^i) j)
          (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ∂(Measure.prod μ μ) ≤ ENNReal.ofReal Cm := by
  obtain ⟨δ₀, pos, mom⟩ := twoHole_base_mass_cap M hne 4
  refine ⟨δ₀, pos, ?_⟩
  intro δ hd small
  have eight : (8:ℝ) ≤ 2^(top+4) := by
    calc
      (8:ℝ) = 2^(3:ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
  have scale : 8*δ / (2:ℝ)^(top+4) ≤ δ₀ := by
    apply le_trans _ small
    rw [div_le_iff₀ (by positivity), mul_comm δ]
    exact mul_le_mul_of_nonneg_right eight hd.le
  obtain ⟨a, ha, cap⟩ := mom _ (by positivity : 0 < 8*δ / (2:ℝ)^(top+4)) scale
  refine ⟨a, ha, ?_⟩
  intro η ρ hη hρ qmax hqmax r_obs hro
  obtain ⟨Cm, hCm, L, bound⟩ :=
    cap η hη hρ (2*qmax + (top : ℝ)) 0 (by positivity) (by decide) r_obs hro
  refine ⟨Cm, hCm, L, ?_⟩
  intro l hlL hl Γ hn gr i p q hi hp0 hp2 hq0 hq j hj r s hr hs Z ζ
  have hj' : (j : ℝ) ≤ top := by exact_mod_cast hj
  have bnd := bound l hlL hl Γ hn gr (top+4-(i+j)) p (q + (j : ℝ)/2) hp0 hp2
    (by positivity) (by linarith) (a/2) s le_rfl hs
  rw [Measure.volume_eq_prod] at bnd
  rw [twoHoleGateRep, output_rung_scale δ hi hj]
  refine le_trans ?_ bnd
  exact lintegral_mono_set (fun _ hz => ⟨closedBall_subset_ball hr hz.1, hz.2⟩)

end ThermalCrystals.Ground.GroundCell
