import ThermalCrystals.Ground.OneHoleJetRowLower

/-! # Signed regular form on the full observation subball

Use Prop N at the nucleus and at the displaced point. Two fixed
separation scales suffice. The common exceptional set precedes the
choice of spectator vector. No continuity limit costs any chart radius.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

variable {Λ : Lattice}

private theorem displaced_separation {M : NeutralMotif Λ} {c y : Phys} {ρ_c Z a : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (ha : a ≤ ρ_c) (lo : a/24 ≤ ‖y-c‖)
    (hi : ‖y-c‖ ≤ a) : ChartSeparated M y (a/24) := by
  intro p
  right
  rcases hc.separated p with h | h
  · rwa [h]
  have e := norm_add_le (c-y) (y-crystalNucleus M p)
  rw [sub_add_sub_cancel, norm_sub_rev c y] at e
  linarith [hc.radius_pos]

/-- A tag anywhere in the original subball costs just the squared mass
of a spectator column supported outside the observation ball. -/
theorem oneHole_lift_displaced_lower (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z r_obs : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hr : 0 < r_obs)
    (fit : r_obs/4 ≤ ρ_c) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ l (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
      ∀ᵐ y : Phys, ‖y-c‖ ≤ r_obs/4 →
        ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
        HasHole (Λ.supercell l hl) c r_obs v →
        -C * ‖v‖^2 ≤ E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
          Z / ‖y-c‖ * ‖v‖^2 := by
  let a := r_obs/4
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < a/24 := by positivity
  obtain ⟨D,hD,propN⟩ := holeLower_nuclear_form_lower_form
  obtain ⟨L₁,near⟩ := propN (Λ := Λ) ha
  obtain ⟨L₂,away⟩ := propN (Λ := Λ) hb
  have h₁ : 0 ≤ D / a^2 := by positivity
  have h₂ : 0 ≤ D / (a/24)^2 := by positivity
  refine ⟨D / a^2 + D / (a/24)^2, max L₁ L₂, add_nonneg h₁ h₂, ?_⟩
  intro l hl hL E
  filter_upwards [near l hl ((le_max_left _ _).trans hL) E,
    away l hl ((le_max_right _ _).trans hL) E] with y hn hf hy v hv hole
  by_cases h : ‖y-c‖ < a/24
  · have sep : ChartSeparated M c a := hc.separated.mono (by change r_obs/4 ≤ _; linarith)
    have bound := hn c sep h v hv
    have size : 2*a ≤ r_obs := by unfold a; linarith
    rw [countForm_eq_norm_sq_of_no_spectator _ v (holeLower_hasHole_mono hole size),
      ← hc.charge_eq] at bound
    linarith only [bound, mul_nonneg h₂ (sq_nonneg ‖v‖)]
  · have sep := displaced_separation hc fit (le_of_not_gt h) hy
    have bound := hf y sep (by rw [sub_self,norm_zero]; positivity) v hv
    have shift := hasHole_shift hole (show ‖y-c‖ ≤ r_obs/2 by linarith)
    have size : 2*(a/24) ≤ r_obs/2 := by unfold a; linarith
    rw [countForm_eq_norm_sq_of_no_spectator _ v (holeLower_hasHole_mono shift size),
      sub_self,norm_zero,div_zero,zero_mul,add_zero] at bound
    have hz := mul_nonneg (div_nonneg hc.charge_nonneg (norm_nonneg (y-c))) (sq_nonneg ‖v‖)
    linarith only [bound, hz, mul_nonneg h₁ (sq_nonneg ‖v‖)]

private theorem displaced_hole {l : ℕ} (hl : 1 ≤ l) {n : ℕ} (c : Phys)
    {r δ : ℝ} (hfit : ‖toCoordCLM Λ‖ * r < 2 * δ)
    {v : ColumnSpace (Λ.supercell l hl) n}
    (hv : OneHoleFormDomain (cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) v) :
    HasHole (Λ.supercell l hl) c r v := by
  let S := Λ.supercell l hl
  have sub := radialCoreBall_subset_oneHoleBall hl (c := c) hfit
  filter_upwards [hv.exterior] with p hp ne
  have supp : p ∈ oneHoleSupport (cellPoint S c) (δ / (l : ℝ)) n :=
    not_not.mp (fun h => ne (hp h))
  have out (i : Fin n) : (p.2.2 i).1 ∉ radialCoreBall S c r := by
    intro hi
    have lt := mem_ball.mp (sub hi)
    rw [dist_comm] at lt
    exact (not_lt_of_ge (supp i)) lt
  classical
  unfold taggedCount regionTagCount
  have empty : (Finset.univ.filter fun i : Fin n => (p.2.2 i).1 ∈ radialCoreBall S c r) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ => out i
  rw [empty]
  simp

/-- The same bound in the exact regular form of the quarter-width row.
The vector is the image of a single half-width gate. -/
theorem oneHole_lift_regular_lower (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z r_obs δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hr : 0 < r_obs)
    (fit : r_obs/4 ≤ ρ_c) (hfit : ‖toCoordCLM Λ‖ * r_obs < δ) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ l (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
      let S := Λ.supercell l hl
      let z := cellPoint S c
      ∀ᵐ x : Phys, ‖x‖ ≤ r_obs/4 →
        ∀ v : ColumnSpace S (spectators M l), OneHoleFormDomain z (δ/2/(l:ℝ)) v →
        -C * ‖v‖^2 ≤ E.oneHoleRegularForm g z (twoHoleSiteCharge M l hl z) x v := by
  obtain ⟨C,L₁,hC,lower⟩ := oneHole_lift_displaced_lower M c hc hr fit
  obtain ⟨L₂,inj⟩ := exists_supercell_injectivity_gt Λ r_obs
  refine ⟨C,max L₁ L₂,hC,?_⟩
  intro l hl hL E g S z
  letI := M.fintypeSite
  have raw : ∀ᵐ x : Phys, nuclearPotential M l hl g.value (cellPoint S (c+x)) =
      nuclearPotential M l hl E.cell.green (cellPoint S (c+x)) := by
    have eq : ∀ᵐ x : Phys, ∀ (j : Fin 3 → Fin l) (s : M.Site),
        g.value (cellPoint S (c+x) - nucleusCell M l hl j s) =
        E.cell.green (cellPoint S (c+x) - nucleusCell M l hl j s) := by
      refine ae_all_iff.2 fun j => ae_all_iff.2 fun s => ?_
      exact (quasiMeasurePreserving_greenProjection_sub S c
        (nucleusCell M l hl j s)).ae_eq_comp g.ae_eq
    filter_upwards [eq] with x hx
    unfold nuclearPotential
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
    exact congrArg (M.charge s * ·) (hx j s)
  have pos := (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae
    (lower l hl ((le_max_left _ _).trans hL) E)
  have off : ∀ᵐ x : Phys, x ≠ 0 := by
    exact (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : Phys))).mono fun x hx => hx
  filter_upwards [raw,pos,off] with x rep low ne hx v hv
  have small : x ∈ ball 0 (greenInjectivityRadius S) :=
    mem_ball_zero_iff.mpr ((show ‖x‖ < r_obs by linarith).trans
      (inj l hl ((le_max_right _ _).trans hL)))
  have hole := displaced_hole hl c (show ‖toCoordCLM Λ‖ * r_obs < 2*(δ/2) by linarith) hv
  have sub : c + x - c = x := by abel
  have dom := hv.toSpectatorFormDomain E (cellPoint S (c+x)) z _
  have bound := low (by rw [sub]; exact hx) v dom hole
  have charge : Z = twoHoleSiteCharge M l hl z := by
    rw [hc.charge_eq,centreCharge_eq_siteCharge M l hl c]
    rfl
  rw [sub,charge] at bound
  have add : cellPoint S (c+x) = z + greenProjection S x := cellPoint_add S c x
  have nuc : oneHoleNuclearPart M l hl g z x =
      nuclearPotential M l hl E.cell.green (cellPoint S (c+x)) -
        twoHoleSiteCharge M l hl z * ‖x‖⁻¹ := by
    refine (oneHoleNuclearPart_eq_oneTag M l hl g c x).trans ?_
    rw [oneTagNuclearPart,
      twoHolePoleCorrection_offSite g small ne,← rep,add] <;> rfl
  rw [E.oneHoleRegularForm_eq_holeForm g z _ x hv, nuc, ← add,
    holeForm_eq_spectatorForm_add E _ v dom]
  rw [div_eq_mul_inv] at bound
  change -C * ‖v‖^2 ≤ E.spectatorForm (cellPoint S (c+x)) v +
    twoHoleSiteCharge M l hl z * ‖x‖⁻¹ * ‖v‖^2 at bound
  linarith only [bound]

end ThermalCrystals.Ground
