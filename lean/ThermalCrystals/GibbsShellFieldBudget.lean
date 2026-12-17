import ThermalCrystals.RestoredWardField

/-! # Summing restored work over physical count shells -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary

namespace CountShell
def scale (j : ℕ) : ℝ := 2 ^ j
def width (h₀ : ℝ) (j : ℕ) : ℝ := h₀ / (scale j * Real.sqrt (scale j))
def event {N : ℕ} (U : Set Cell) (j : ℕ) : Set (SectorConfig N) :=
  {x | 1 + taggedCount U x ∈ Ico (scale j) (2 * scale j)}

theorem measurable_event {N : ℕ} {U : Set Cell} (hU : MeasurableSet U) (j : ℕ) :
    MeasurableSet (event (N := N) U j) :=
  (measurable_const.add (measurable_taggedCount hU)) measurableSet_Ico

theorem disjoint_events {N : ℕ} (U : Set Cell) :
    Pairwise (fun i j => Disjoint (event (N := N) U i) (event U j)) := by
  apply Pairwise.of_lt
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have h : 2 * scale i ≤ scale j := by
    rw [scale, scale, mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hij
  exact (not_lt_of_ge (h.trans hj.1)) hi.2

theorem cover {N : ℕ} (U : Set Cell) : (⋃ j, event (N := N) U j) = univ := by
  apply eq_univ_of_forall
  intro x
  have hn : 0 ≤ taggedCount U x := Nat.cast_nonneg _
  obtain ⟨j,lo,hi⟩ := exists_nat_pow_near (by linarith : 1 ≤ 1 + taggedCount U x)
    (by norm_num : (1:ℝ) < 2)
  exact mem_iUnion.mpr ⟨j, lo, by simpa [scale, pow_succ, mul_comm] using hi⟩

private theorem width_bounds {h₀ : ℝ} (ht : 0 < h₀) (j : ℕ) :
    0 < width h₀ j ∧ width h₀ j ≤ h₀ ∧ (scale j)^3 * (width h₀ j)^2 = h₀^2 := by
  let K := scale j
  have hk : 1 ≤ K := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hkp : 0 < K := zero_lt_one.trans_le hk
  have hs : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hk
  change 0 < h₀ / (K*Real.sqrt K) ∧ _ ∧ K^3*(h₀/(K*Real.sqrt K))^2 = h₀^2
  refine ⟨by positivity, div_le_self ht.le (one_le_mul_of_one_le_of_one_le hk hs), ?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt hkp.le]
  field_simp

end CountShell

open WardShell
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Padded restored squared work, with each cube's actual physical input
and an anchor that may depend on the cube, entire configuration and tag. -/
def GibbsCell.restoredWork (B : GibbsCell M β l hl) (η : NeutralSmear)
    (a : Fin 3 → ℝ) (R h : ℝ) (z : Index → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → Phys)
    (x : SectorConfig (M.q*l^3)) : ℝ :=
  let S := Λ.supercell l hl
  ∑ c ∈ labels R h, ∑ i, (theta S (toCell a) h c (x i).1)^2 *
    (restoredMove η.profile (fullSmearChart B η x a) (restoredSelf S B.green η)
      (inputPoint S (toCell a) (x i).1) (z c x i))^2

/-- With the physical scale h=h₀/K^(3/2), the squared K weight and the
local tag count cancel before integration. All shells together use one
unweighted local field expectation and one volume-independent self term. -/
theorem sum_truncated_restored_work (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0 : ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (J : ℕ) (a : Fin 3 → ℝ) (R h₀ : ℝ) (O : Set Phys)
      (z : ℕ → Index → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → Phys),
      let S := Λ.supercell l hl
      let b := toCell a
      let h := CountShell.width h₀
      let U := patch S b R h₀
      let A := CountShell.event (N := M.q*l^3) U
      IsCompact O → 0 < h₀ →
      (∀ j, ∀ c ∈ labels R (h j), ∀ v ∈ Metric.closedBall (center (h j) c) (4*h j),
        ∀ t ∈ tsupport η.profile, v-t ∈ O) →
      (∀ j, ∀ x ∈ A j, ∀ c ∈ labels R (h j), ∀ i, theta S b (h j) c (x i).1 ≠ 0 →
        z j c x i ∈ Metric.closedBall (center (h j) c) (4*h j)) →
      (∑' j, ENNReal.ofReal ((CountShell.scale j)^2) *
        ∫⁻ x in A j, ENNReal.ofReal (B.restoredWork η a R (h j) (z j) x)
          ∂B.truncatedConfigurationLaw J) ≤
        ENNReal.ofReal (32000*h₀^2*smearMass η.profile) *
          (∫⁻ x, ENNReal.ofReal (fieldEnergy O (fullSmearChart B η x a)) ∂B.configurationLaw)
          + ENNReal.ofReal (250*C*h₀^4) := by
  obtain ⟨C,hC,work⟩ := truncated_restored_ward_work Λ η
  refine ⟨C,hC,?_⟩
  intro M l hl β B J a R h₀ O z S b h U A hO ht collar anchors
  let E := fun x => fieldEnergy O (fullSmearChart B η x a)
  let F := fun x => ENNReal.ofReal (32000*h₀^2*smearMass η.profile*E x + 250*C*h₀^4)
  have hm : 0 ≤ smearMass η.profile := integral_nonneg fun _ => sq_nonneg _
  have he x : 0 ≤ E x := integral_nonneg fun _ => sq_nonneg _
  have mA (j) : MeasurableSet (A j) := CountShell.measurable_event (measurable_patch ..) j
  have each (j) : ENNReal.ofReal ((CountShell.scale j)^2) *
      (∫⁻ x in A j, ENNReal.ofReal (B.restoredWork η a R (h j) (z j) x)
        ∂B.truncatedConfigurationLaw J) ≤ ∫⁻ x in A j, F x ∂B.configurationLaw := by
    obtain ⟨hh, hh₀, hc⟩ := CountShell.width_bounds ht j
    have est := work M l hl β B J a R (h j) h₀ O (A j) (z j) hO (mA j) hh hh₀ (collar j) (anchors j)
    apply (mul_le_mul_right est (ENNReal.ofReal ((CountShell.scale j)^2))).trans
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' (mA j)
    intro x hx
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    let K := CountShell.scale j
    have hn : WardPilot.patchN U x ≤ 2*K := by
      have ht' := hx.2
      change 1 + WardPilot.patchN U x < 2*K at ht'
      linarith
    change K^2 * (125 * WardPilot.patchN U x *
      (128*(h j)^2*smearMass η.profile*E x + C*(h j)^4)) ≤ _
    have hw : (h j)^2 ≤ h₀^2 := pow_le_pow_left₀ hh.le hh₀ 2
    have expn : K^3 * (h j)^2 = h₀^2 := hc
    calc
      _ ≤ K^2 * (125*(2*K)*(128*(h j)^2*smearMass η.profile*E x + C*(h j)^4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn (by norm_num)) (by have := he x; positivity)) (sq_nonneg _)
      _ = 32000*(K^3*(h j)^2)*smearMass η.profile*E x + 250*C*(K^3*(h j)^2)*(h j)^2 := by ring
      _ ≤ _ := by
        rw [expn]
        have hlast := mul_le_mul_of_nonneg_left hw (show 0 ≤ 250*C*h₀^2 by positivity)
        nlinarith only [hlast]
  calc
    _ ≤ ∑' j, ∫⁻ x in A j, F x ∂B.configurationLaw := tsum_le_tsum each
    _ = ∫⁻ x, F x ∂B.configurationLaw := by
      rw [← lintegral_iUnion mA (CountShell.disjoint_events U)]
      rw [CountShell.cover, Measure.restrict_univ]
    _ = _ := by
      have split (x) : F x = ENNReal.ofReal (32000*h₀^2*smearMass η.profile) * ENNReal.ofReal (E x)
          + ENNReal.ofReal (250*C*h₀^4) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by have := he x; positivity) (by positivity)]
      simp_rw [split]
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp [E]

end ThermalCrystals.PhysicalBoundary
