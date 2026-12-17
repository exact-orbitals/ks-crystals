import ThermalCrystals.Ground.ShortReceiverAxis

/-! Specialize the uniform degree lift to a single physical mask. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)

/-- The output of `ColdGain.uniformDegreeLift` at the retained centres,
with both initial radii equal to the retained radius. -/
def degreeSupply : Prop :=
  ∀ d : ℕ,
    let R := crystalNucleus M T.p
    let Z := centreCharge M c
    let ζ : ℝ := M.charge T.p.1
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ x > (0:ℝ), x ≤ T.r ∧ ∃ y > (0:ℝ), y ≤ T.r ∧
    ∃ ρ₀ > (0:ℝ), ∃ o > (0:ℝ), ∀ (μ : NeutralSmear) {ρ : ℝ},
      GreenSmear ρ μ.profile → ρ ≤ ρ₀ →
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ l ≥ N,
    ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (i : Fin (2*d+1)),
      ∀ wt : TwoHoleWeightW1, ∃ V, TopZeroChartJet (d := d) (d+3) C x y (fun z =>
        E.twoHolePhysicalSmoothMask c R (2*δ)
          (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) wt
            (E.twoHoleLiftedMode hn c R Z ζ d i z))) V

local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- Choose the common chart and smear radius before the smear. The unit
weight leaves the physical column unchanged at every chart point. -/
theorem lift_scale (source : T.degreeSupply) (e : ℕ) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ → ∃ a > (0 : ℝ),
    ∀ (η : NeutralSmear) {t : ℝ}, GreenSmear t η.profile → t ≤ a →
    ∃ B ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ (i : Fin (2*e+1)) {L : ℝ}, L ≤ a →
    ∃ J, TopZeroChartJet (d := e) (e+3) B L L (fun z =>
      (T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s)
        ((T.seq.ensemble j).twoHoleLiftedMode (T.two j) c R Z (M.charge T.p.1) e i z)) J := by
  obtain ⟨s₀,hs₀,scale⟩ := source e
  refine ⟨s₀,hs₀,?_⟩
  intro s hs small
  obtain ⟨x,hx,_,y,hy,_,ρ₀,hρ₀,o,_,cells⟩ := scale s hs small
  refine ⟨min (min x y) ρ₀,lt_min (lt_min hx hy) hρ₀,?_⟩
  intro η t hη ht
  obtain ⟨N,B,hB,charts⟩ := cells η hη (ht.trans (min_le_right ..))
  refine ⟨B,hB,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop N] with j hj
  have unit (v : T.TestColumn j) :
      (T.seq.ensemble j).twoHoleWeightW1Mul η c R Z (M.charge T.p.1) (o+t) .one v = v := by
    simp only [GroundCell.twoHoleWeightW1Mul,GroundCell.twoHoleWeightMul,
      TwoHoleWeightW1.exponents,Real.rpow_zero,mul_one]
    apply Lp.ext
    have eq := spectatorMul'_coe
      (g := fun _ : ColumnIndex' (M.q * T.seq.size j ^ 3 - 2) => (1 : ℝ))
      measurable_const (B := 1) (fun _ => by simp) v
    filter_upwards [eq] with p hp
    simpa only [Complex.ofReal_one,one_mul] using hp
  intro i L hL
  obtain ⟨lx,ly⟩ := le_min_iff.mp (hL.trans (min_le_left ..))
  obtain ⟨J,jet,cap,radial,base⟩ :=
    charts _ hj (T.seq.size_pos j) (T.seq.ensemble j) (T.two j) i .one
  refine ⟨J,jet,cap,radial,?_⟩
  filter_upwards [base] with z hz h₁ h₂
  have eq := hz (ball_subset_ball lx h₁) (ball_subset_ball ly h₂)
  rw [unit] at eq
  exact eq

end ThermalCrystals.Ground.CFinalGDRetained
