module

public import ThermalCrystals.Ground.ColumnPointTraceDensity
public import ThermalCrystals.Ground.SobolevLocalization
public import ThermalCrystals.Ground.HilbertSobolevJet

/-! Fractional Fourier regularity with a smooth cutoff centred at one nucleus gives a Hölder modulus
of the selected spectator density uniformly in the nucleus, supercell and radius. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

/-! ## One nucleus -/

/-- **Per-nucleus premise.** For one nucleus `p`: if `χ = 1` on the chart ball of radius
`r₀` about `crystalNucleus M p`, the localised coefficients are physically `H^t` summable and
`n ‖z‖²_{H^t,phys} ≤ B`, then the density has the Hölder modulus at that nucleus (`c = R_p`,
`r = 0`) with constant `C B`. `C` depends only on `(Λ, t, γ)`. -/
theorem nuclearHolder_columnPointDensity_nucleus (Λ : Lattice) {t γ : ℝ} (ht : 3 / 2 < t)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγt : γ < t - 3 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1)
      (p : (_ : M.Site) × (Fin 3 → ℤ)) (χ : Cell → ℝ) (v : ColumnSpace (Λ.supercell l hl) n)
      (r₀ B : ℝ),
      (∀ y : Phys, ‖y‖ ≤ r₀ → χ (reducePosition (Λ.supercell l hl) (crystalNucleus M p + y)) = 1) →
      Summable (fun k => supercellFourierWeight (Λ.supercell l hl) k ^ t *
        ‖columnSpectatorCoeff (Λ.supercell l hl) hn χ v k‖ ^ 2) →
      (n : ℝ) * supercellSobolevNormSq (Λ.supercell l hl) t
        (columnSpectatorCoeff (Λ.supercell l hl) hn χ v) ≤ B →
      NuclearHolder M (Λ.supercell l hl) (crystalNucleus M p) 0
        (columnPointDensity (Λ.supercell l hl) hn χ v) (C * B) γ r₀ := by
  obtain ⟨C, hC0, hH⟩ := nuclearHolder_columnPointDensity Λ ht hγ0 hγ1 hγt
  refine ⟨C, hC0, fun M {l} hl {n m} hn p χ v r₀ B hχ1 hzs hB => ?_⟩
  refine hH M hl hn χ v (crystalNucleus M p) 0 r₀ B (fun q hq y hy => ?_) hzs hB
  have hpq : crystalNucleus M q = crystalNucleus M p :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hq)
  rw [hpq]
  exact hχ1 y hy

/-! ## The fixed bump and its translates -/

/-- The fixed bump: smooth on `Phys`, equal to `1` on `closedBall 0 (3 r₀ / 2)`, support
`ball 0 (2 r₀)`, values in `[0, 1]`. -/
def nucleusBump {r₀ : ℝ} (hr₀ : 0 < r₀) : ContDiffBump (0 : Phys) :=
  ⟨3 * r₀ / 2, 2 * r₀, by positivity, by linarith⟩

/-- The one-bump cutoff about `x₀`: the fixed bump translated to `x₀`, read on the torus through
the chart centred at `x₀`. -/
def nucleusCutoff (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (x₀ : Phys) : Cell → ℝ :=
  fun θ => nucleusBump hr₀ (chartPoint S x₀ θ - x₀)

variable {r₀ : ℝ} (hr₀ : 0 < r₀)

/-- The cutoff is measurable. -/
theorem measurable_nucleusCutoff (S : Lattice) (x₀ : Phys) :
    Measurable (nucleusCutoff S hr₀ x₀) :=
  (nucleusBump hr₀).continuous.measurable.comp ((measurable_chartPoint S x₀).sub_const x₀)

/-- The cutoff takes values in `[0, 1]`. -/
theorem nucleusCutoff_mem_Icc (S : Lattice) (x₀ : Phys) (θ : Cell) :
    nucleusCutoff S hr₀ x₀ θ ∈ Icc (0 : ℝ) 1 :=
  ⟨(nucleusBump hr₀).nonneg, (nucleusBump hr₀).le_one⟩

/-- The cutoff is bounded by `1`, for every lattice and centre. -/
theorem abs_nucleusCutoff_le_one (S : Lattice) (x₀ : Phys) (θ : Cell) :
    |nucleusCutoff S hr₀ x₀ θ| ≤ 1 := by
  obtain ⟨h0, h1⟩ := nucleusCutoff_mem_Icc hr₀ S x₀ θ
  rw [abs_of_nonneg h0]
  exact h1

variable {S : Lattice}

/-- Under `ChartFits S r₀` the cutoff is `1` at the projection of every point within `3 r₀ / 2`
of the centre. -/
theorem nucleusCutoff_reducePosition (hfit : ChartFits S r₀) (x₀ x : Phys)
    (hx : ‖x - x₀‖ ≤ 3 * r₀ / 2) : nucleusCutoff S hr₀ x₀ (reducePosition S x) = 1 := by
  unfold nucleusCutoff
  rw [chartPoint_reducePosition_of_le_two_mul hfit (by linarith)]
  refine (nucleusBump hr₀).one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right]
  exact hx

/-- Under `ChartFits S r₀` the cutoff is `1` at `reducePosition S (x₀ + y)` for `‖y‖ ≤ 3 r₀ / 2`. -/
theorem nucleusCutoff_nucleus_add (hfit : ChartFits S r₀) (x₀ y : Phys)
    (hy : ‖y‖ ≤ 3 * r₀ / 2) :
    nucleusCutoff S hr₀ x₀ (reducePosition S (x₀ + y)) = 1 :=
  nucleusCutoff_reducePosition hr₀ hfit x₀ (x₀ + y) (by rwa [add_sub_cancel_left])

/-- The projection of an open ball is open in the torus. -/
theorem isOpen_reducePosition_image_ball (S : Lattice) (x₀ : Phys) (r : ℝ) :
    IsOpen (reducePosition S '' ball x₀ r) :=
  (greenProjection_openQuotient S).isOpenMap _ isOpen_ball

/-- Under `ChartFits S r₀` the cutoff is `1` on the open set
`reducePosition S '' ball x₀ (3 r₀ / 2)`. -/
theorem nucleusCutoff_eq_one_on_ball (hfit : ChartFits S r₀) (x₀ : Phys) :
    ∀ θ ∈ reducePosition S '' ball x₀ (3 * r₀ / 2), nucleusCutoff S hr₀ x₀ θ = 1 := by
  rintro _ ⟨x, hx, rfl⟩
  exact nucleusCutoff_reducePosition hr₀ hfit x₀ x (mem_ball_iff_norm.mp hx).le

include hr₀ in
/-- The chart ball of radius `r₀` lies in the open set where the cutoff is `1`. -/
theorem reducePosition_image_closedBall_subset_ball (S : Lattice) (x₀ : Phys) :
    reducePosition S '' closedBall x₀ r₀ ⊆ reducePosition S '' ball x₀ (3 * r₀ / 2) :=
  image_mono (closedBall_subset_ball (by linarith))

/-! ## The per-nucleus premise with the one-bump cutoff -/

/-- **Per-nucleus premise, one-bump cutoff.** Under `ChartFits S r₀`, for every nucleus `p`
the cutoff `χ_p = nucleusCutoff S hr₀ (crystalNucleus M p)` is `1` on the chart ball of radius
`r₀` about `p`, so if `n ‖z_p‖²_{H^t,phys} ≤ B` the density `columnPointDensity S hn χ_p v`
has the modulus at `p` with constant `C B`. `C` depends only on `(Λ, t, γ)`: it is the same
for every nucleus, supercell, column and radius, so `∀ p, B_p ≤ B` gives one constant `C B`. -/
theorem nuclearHolder_nucleusCutoff (Λ : Lattice) {t γ : ℝ} (ht : 3 / 2 < t)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγt : γ < t - 3 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1)
      (v : ColumnSpace (Λ.supercell l hl) n) {r₀ : ℝ} (hr₀ : 0 < r₀) (B : ℝ),
      ChartFits (Λ.supercell l hl) r₀ →
      ∀ p : (_ : M.Site) × (Fin 3 → ℤ),
      Summable (fun k => supercellFourierWeight (Λ.supercell l hl) k ^ t *
        ‖columnSpectatorCoeff (Λ.supercell l hl) hn
          (nucleusCutoff (Λ.supercell l hl) hr₀ (crystalNucleus M p)) v k‖ ^ 2) →
      (n : ℝ) * supercellSobolevNormSq (Λ.supercell l hl) t
        (columnSpectatorCoeff (Λ.supercell l hl) hn
          (nucleusCutoff (Λ.supercell l hl) hr₀ (crystalNucleus M p)) v) ≤ B →
      NuclearHolder M (Λ.supercell l hl) (crystalNucleus M p) 0
        (columnPointDensity (Λ.supercell l hl) hn
          (nucleusCutoff (Λ.supercell l hl) hr₀ (crystalNucleus M p)) v) (C * B) γ r₀ := by
  obtain ⟨C, hC0, hH⟩ := nuclearHolder_columnPointDensity_nucleus Λ ht hγ0 hγ1 hγt
  refine ⟨C, hC0, fun M {l} hl {n m} hn v {r₀} hr₀ B hfit p hzs hB => ?_⟩
  refine hH M hl hn p _ v r₀ B (fun y hy => ?_) hzs hB
  exact nucleusCutoff_nucleus_add hr₀ hfit _ y (by linarith)

end Transport

end ThermalCrystals.Ground
