module

public import ThermalCrystals.SectorTranslateKinetic
public import ThermalCrystals.Ground.SelectedSpectatorLower
public import ThermalCrystals.Ground.NucleiInBall
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.CellMeasure
public import ThermalCrystals.L2Norm

/-! # The nuclear attraction of one confined particle

The nuclear potential is bounded by a constant plus the Coulomb poles of the nuclei near
the point. A particle that stays in a fixed ball meets boundedly many of them, so the
Hardy inequality absorbs its attraction into a quarter of its gradient, with one constant
for every supercell.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport FieldWeightedJets


variable {Λ : Lattice}

/-- **Buffered `L²` gradient vanishing.** If an `H¹` vector `Φ` satisfies `Φ (sectorDisplace ... x)
= 0` for a.e. `x ∈ Ω` for every small displacement `|r| < ε` (`0 < ε`, `Ω` measurable), then
`hardySectorGradient S Φ i d` also vanishes for a.e. `x ∈ Ω`. -/
theorem hardySectorGradient_eq_zero_of_buffered_vanish {N : ℕ} (S : Lattice)
    (Φ : SpaceSpinL2 S N) (hΦ : sectorMemH1 S Φ) (i : Fin N) (d : Fin 3)
    {Ω : Set (SectorConfig N)} (hΩ : MeasurableSet Ω) {ε : ℝ} (hε : 0 < ε)
    (hbuf : ∀ r : ℝ, |r| < ε →
      ∀ᵐ x ∂fermionConfigMeasure S N, x ∈ Ω →
        Φ (sectorDisplace S (sectorAxis i d r) x) = 0) :
    ∀ᵐ x ∂fermionConfigMeasure S N, x ∈ Ω → hardySectorGradient S Φ i d x = 0 := by
  classical
  let a : SectorConfig N → ℝ := Ω.indicator (fun _ => (1 : ℝ))
  have ma : Measurable a := measurable_const.indicator hΩ
  have ha : ∀ x, |a x| ≤ 1 := fun x => by
    by_cases hx : x ∈ Ω <;> simp [a, hx]
  let L : SpaceSpinL2 S N →L[ℝ] SpaceSpinL2 S N :=
    (weightCLM S a ma 1 ha).restrictScalars ℝ
  have hder1 : HasDerivAt
      (fun r : ℝ => L (sectorTranslate S (sectorAxis i d r) Φ))
      (L (hardySectorGradient S Φ i d)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_sectorTranslate S Φ hΦ i d)
  have hev : (fun r : ℝ => L (sectorTranslate S (sectorAxis i d r) Φ)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => (0 : SpaceSpinL2 S N) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with r hr
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    have pres := sectorDisplace_preserving (N := N) S (sectorAxis i d r)
    apply Lp.ext
    filter_upwards [weightMul_ae S a ma 1 ha (sectorTranslate S (sectorAxis i d r) Φ),
      Lp.coeFn_compMeasurePreserving Φ pres,
      Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N),
      hbuf r hr] with x hw htr hz hvan
    change (weightMul S a ma 1 ha (sectorTranslate S (sectorAxis i d r) Φ)) x = _
    rw [hw, hz, Pi.zero_apply]
    change (a x : ℂ) *
      (Lp.compMeasurePreserving (sectorDisplace S (sectorAxis i d r)) pres Φ) x = 0
    rw [htr, Function.comp_apply]
    by_cases hx : x ∈ Ω
    · rw [hvan hx, mul_zero]
    · simp [a, hx]
  have hder2 : HasDerivAt
      (fun r : ℝ => L (sectorTranslate S (sectorAxis i d r) Φ))
      (0 : SpaceSpinL2 S N) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : SpaceSpinL2 S N)).congr_of_eventuallyEq hev
  have hzero : weightMul S a ma 1 ha (hardySectorGradient S Φ i d) = 0 :=
    hder1.unique hder2
  have hzero_ae : ⇑(weightMul S a ma 1 ha (hardySectorGradient S Φ i d))
      =ᵐ[fermionConfigMeasure S N] ⇑(0 : SpaceSpinL2 S N) := by rw [hzero]
  filter_upwards [weightMul_ae S a ma 1 ha (hardySectorGradient S Φ i d),
    hzero_ae, Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N)] with x hw heq hz hx
  have h1 : (a x : ℂ) * hardySectorGradient S Φ i d x = 0 := by
    rw [← hw, heq, hz, Pi.zero_apply]
  simpa [a, hx] using h1

/-- The number of nuclei in a ball of fixed radius is bounded over all centres. -/
theorem nucleiBall_card_le (M : NeutralMotif Λ) (r : ℝ) :
    ∃ m : ℕ, ∀ c, (nucleiBall M c r).card ≤ m := by
  classical
  obtain ⟨D, hD⟩ := (isCompact_Icc.image (continuous_fromCoord Λ) :
    IsCompact (fromCoord Λ '' Icc (0 : Fin 3 → ℝ) 1)).isBounded.exists_norm_le
  refine ⟨(nucleiBall M 0 (r + D)).card, fun c => ?_⟩
  obtain ⟨t, ht, n, rfl⟩ := exists_cube_add_latticeVector (Λ := Λ) c
  refine Finset.card_le_card_of_injOn (fun p => ⟨p.1, p.2 - n⟩) (fun p hp => ?_) ?_
  · have hp' := mem_nucleiBall.1 (Finset.mem_coe.1 hp)
    refine Finset.mem_coe.2 (mem_nucleiBall.2 ?_)
    have e : crystalNucleus M ⟨p.1, p.2 - n⟩ - 0 =
        (crystalNucleus M p - (fromCoord Λ t + greenLatticeVector Λ n)) + fromCoord Λ t := by
      have : fromCoord Λ (fun i => (p.2 i : ℝ)) =
          fromCoord Λ (fun i => ((p.2 - n) i : ℝ)) + fromCoord Λ (fun i => (n i : ℝ)) := by
        rw [← fromCoord_add]
        congr 1
        funext i
        simp
      unfold crystalNucleus greenLatticeVector
      rw [this]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hp' (hD _ ⟨t, ht, rfl⟩))
  · rintro ⟨s, v⟩ - ⟨s', v'⟩ - h
    simp only [Sigma.mk.injEq, heq_eq_eq, sub_left_inj] at h
    simp [h.1, h.2]

/-- The nuclear potential is at most a constant plus the poles of the nuclei near the point. -/
theorem nuclearPotential_le_poles (M : NeutralMotif Λ) :
    ∃ a > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (y : Phys),
        (∀ p, crystalNucleus M p ≠ y) →
        ∀ J : Finset ((_ : M.Site) × (Fin 3 → ℤ)),
          (∀ p, ‖crystalNucleus M p - y‖ < a → p ∈ J) →
          nuclearPotential M l hl Ĝ.value (reducePosition (Λ.supercell l hl) y) ≤
            B + ∑ p ∈ J, M.charge p.1 / ‖y - crystalNucleus M p‖ := by
  obtain ⟨a, ha, sep⟩ := exists_nuclei_separated M
  have ha' : 0 < a / 4 := by positivity
  obtain ⟨B₁, hB₁, V₁⟩ := nuclearPotential_near_centre M ha
  obtain ⟨B₂, hB₂, V₂⟩ := nuclearPotential_near_centre M ha'
  refine ⟨a / 4, ha', B₁ + B₂, by positivity, fun l hl G hG Ĝ y hy J hJ => ?_⟩
  have nn (p) : 0 ≤ M.charge p.1 / ‖y - crystalNucleus M p‖ :=
    div_nonneg (M.charge_pos _).le (norm_nonneg _)
  by_cases near : ∃ p, ‖y - crystalNucleus M p‖ < a / 4
  · obtain ⟨p, hp⟩ := near
    have h := (abs_le.1 (V₁ (sep p) l hl hG Ĝ y hy hp)).2
    rw [centreCharge_crystalNucleus] at h
    have := Finset.single_le_sum (fun q _ => nn q) (hJ p (by rwa [norm_sub_rev]))
    linarith
  · push Not at near
    have own : ChartSeparated M y (a / 4) := fun p => Or.inr (near p)
    have h := (abs_le.1 (V₂ own l hl hG Ĝ y hy (by rw [sub_self, norm_zero]; positivity))).2
    rw [sub_self, norm_zero, div_zero] at h
    have := Finset.sum_nonneg fun q (_ : q ∈ J) => nn q
    linarith

/-- An `H¹` vector that vanishes unless one particle lies in a ball vanishes together with
the gradient of that particle on a shell outside the ball. -/
theorem shell_vanish_of_ball {S : Lattice} {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hfit : ChartFits S (2 * ρ)) (y₀ : Phys) (i : Fin N) (u : SpaceSpinL2 S N)
    (hu : sectorMemH1 S u)
    (h : ∀ᵐ x ∂fermionConfigMeasure S N, (x i).1 ∉ torusBall S y₀ ρ → u x = 0) :
    ∀ᵐ x ∂fermionConfigMeasure S N, ∀ y : Phys, S.lift id y = (x i).1 →
      5 / 4 * ρ ≤ ‖y - y₀‖ → ‖y - y₀‖ ≤ 5 / 4 * ρ + ρ / 4 →
      u x = 0 ∧ ∀ d, hardySectorGradient S u i d x = 0 := by
  have off {x : SectorConfig N} {y : Phys} (e : S.lift id y = (x i).1) (h₁ : ρ < ‖y - y₀‖)
      (h₂ : ‖y - y₀‖ ≤ 2 * ρ) : (x i).1 ∉ torusBall S y₀ ρ := by
    rw [← e, mem_radialCoreBall_iff_chartPoint hfit (by linarith)]
    change ¬‖chartPoint S y₀ (reducePosition S y) - y₀‖ ≤ ρ
    rw [chartPoint_reducePosition S y₀ _ hfit y h₂, not_le]
    exact h₁
  let K : Set Phys := {y | 5 / 4 * ρ ≤ ‖y - y₀‖ ∧ ‖y - y₀‖ ≤ 5 / 4 * ρ + ρ / 4}
  have hK : IsCompact K := by
    refine (isCompact_closedBall y₀ (5 / 4 * ρ + ρ / 4)).of_isClosed_subset ?_ fun y hy => ?_
    · have hc : Continuous fun y : Phys => ‖y - y₀‖ := by fun_prop
      exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    · rw [mem_closedBall, dist_eq_norm]
      exact hy.2
  let Ω : Set (SectorConfig N) := {x | (x i).1 ∈ greenProjection S '' K}
  have hΩ : MeasurableSet Ω := (measurable_fst.comp (measurable_pi_apply i))
    (hK.image (continuous_reducePosition S)).isClosed.measurableSet
  have grad (d : Fin 3) : ∀ᵐ x ∂fermionConfigMeasure S N,
      x ∈ Ω → hardySectorGradient S u i d x = 0 := by
    refine hardySectorGradient_eq_zero_of_buffered_vanish S u hu i d hΩ
      (show 0 < ρ / 8 by positivity) fun r hr => ?_
    have pres := sectorDisplace_preserving (N := N) S (sectorAxis i d r)
    filter_upwards [pres.quasiMeasurePreserving.ae h] with x hx hxΩ
    obtain ⟨y, ⟨h₁, h₂⟩, e⟩ := hxΩ
    let v : Phys := r • EuclideanSpace.single d (1 : ℝ)
    have hv : ‖v‖ = |r| := by
      simp [v, norm_smul, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    have e' : S.lift id (v + y) = (sectorDisplace S (sectorAxis i d r) x i).1 := by
      change greenProjection S (v + y) = toCell (toCoord S (sectorAxis i d r i)) + (x i).1
      rw [greenProjection_add, e]
      simp [sectorAxis, v]
      rfl
    have hd : |‖v + y - y₀‖ - ‖y - y₀‖| ≤ |r| := by
      have := abs_norm_sub_norm_le (v + y - y₀) (y - y₀)
      rwa [show v + y - y₀ - (y - y₀) = v by abel, hv] at this
    rw [abs_le] at hd
    exact hx (off e' (by linarith) (by linarith))
  filter_upwards [h, ae_all_iff.2 grad] with x hx hg y e h₁ h₂
  exact ⟨hx (off e (by linarith) (by linarith)), fun d => hg d ⟨y, ⟨h₁, h₂⟩, e⟩⟩

/-- **Absorption of the nuclear attraction.** The attraction of one particle confined to a
fixed ball is at most a quarter of its squared gradient plus a multiple of the mass. -/
theorem nuclear_attraction_le (M : NeutralMotif Λ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l), ChartFits (Λ.supercell l hl) (2 * ρ) →
      ∀ (E : GroundCell M l hl) (y₀ : Phys) {N : ℕ} (i : Fin N)
        (u : SpaceSpinL2 (Λ.supercell l hl) N), sectorMemH1 (Λ.supercell l hl) u →
        (∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) N,
          (x i).1 ∉ torusBall (Λ.supercell l hl) y₀ ρ → u x = 0) →
        ∫ x, nuclearPotential M l hl E.cell.green (x i).1 * ‖u x‖ ^ 2
            ∂fermionConfigMeasure (Λ.supercell l hl) N ≤
          (1 / 4 : ℝ) * ∑ d : Fin 3, ‖hardySectorGradient (Λ.supercell l hl) u i d‖ ^ 2 +
            C * ‖u‖ ^ 2 := by
  classical
  let _ := M.fintypeSite
  obtain ⟨a, ha, B, hB, poles⟩ := nuclearPotential_le_poles M
  obtain ⟨m, hm⟩ := nucleiBall_card_le M (5 / 4 * ρ + a)
  obtain ⟨r, hr, chart⟩ := supercell_chart_radius Λ
  have charge (s : M.Site) : 0 ≤ M.charge s ∧ M.charge s ≤ ∑ s, M.charge s :=
    ⟨(M.charge_pos s).le,
      Finset.single_le_sum (fun s _ => (M.charge_pos s).le) (Finset.mem_univ s)⟩
  obtain ⟨C, hC, hardy⟩ := shell_pole_hardy r hr m (∑ s, M.charge s) m.cast_nonneg
    (Finset.sum_nonneg fun s _ => (charge s).1)
  refine ⟨C + B, by positivity, fun l hl hfit E y₀ N i u hu hball => ?_⟩
  let S := Λ.supercell l hl
  let μ := fermionConfigMeasure S N
  obtain ⟨g, hg⟩ := E.exists_greenLocalRepresentative
  let V := nuclearPotential M l hl E.cell.green
  -- The potential above its bounded part, set to zero at the nuclei.
  let T : Cell → ℝ := fun θ => if ∃ p, reducePosition S (crystalNucleus M p) = θ then 0
    else nuclearPotential M l hl g.value θ - B
  have cover : ∀ y ∈ closedBall y₀ (5 / 4 * ρ), T (S.lift id y) ≤
      ∑ p ∈ nucleiBall M y₀ (5 / 4 * ρ + a), M.charge p.1 / ‖y - crystalNucleus M p‖ := by
    intro y hy
    change T (reducePosition S y) ≤ _
    by_cases h : ∃ p, reducePosition S (crystalNucleus M p) = reducePosition S y
    · simp only [T, ite_eq_left h]
      exact Finset.sum_nonneg fun p _ => div_nonneg (charge p.1).1 (norm_nonneg _)
    · simp only [T, ite_eq_right h]
      have := poles l hl E.cell.green_eq g y (fun p e => h ⟨p, by rw [e]⟩)
        (nucleiBall M y₀ (5 / 4 * ρ + a)) fun p hp => mem_nucleiBall.2 (by
          rw [mem_closedBall, dist_eq_norm] at hy
          have := norm_sub_le_norm_sub_add_norm_sub (crystalNucleus M p) y y₀
          linarith)
      linarith
  have value : ∀ᵐ x ∂μ, V (x i).1 ≤ T (x i).1 + B := by
    have phys : ∀ᵐ y : Phys, V (reducePosition S y) ≤ T (reducePosition S y) + B := by
      filter_upwards [E.ae_greenRep_nucleus,
        ae_all_iff.2 fun p => (quasiMeasurePreserving_greenProjection_sub S 0
          (reducePosition S (crystalNucleus M p))).ae (measure_eq_zero_iff_ae_notMem.1
            μcell_singleton_zero)] with y rep off
      have h : ¬∃ p, reducePosition S (crystalNucleus M p) = reducePosition S y := fun ⟨p, hp⟩ =>
        off p (by
          rw [zero_add, mem_singleton_iff, sub_eq_zero]
          exact hp.symm)
      have e : V (reducePosition S y) = nuclearPotential M l hl g.value (reducePosition S y) := by
        change nuclearPotential _ _ _ _ _ = _
        unfold nuclearPotential
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hg]
        exact congrArg _ (rep j s).symm
      simp only [T, ite_eq_right h, e]
      linarith
    have tag := ae_tag_of_ae_phys S phys
    filter_upwards [(Measure.quasiMeasurePreserving_eval
      (μ := fun _ : Fin N => spaceSpinMeasure S) i).ae tag] with x hx
    obtain ⟨y, e, h⟩ := hx
    rw [e] at h
    exact h
  have key := hardy S u hu i y₀ (5 / 4 * ρ) (ρ / 4) (by positivity) (by positivity)
    (chart l hl) (shell_vanish_of_ball hρ hfit y₀ i u hu hball) _ (crystalNucleus M)
    (fun p => M.charge p.1) (by exact_mod_cast hm y₀) (fun p _ => charge p.1) T cover
  have sq (w : SpaceSpinL2 S N) : Integrable (fun x => ‖w x‖ ^ 2) μ :=
    (Lp.memLp w).integrable_norm_pow (by norm_num)
  have norm (w : SpaceSpinL2 S N) : ∫ x, ‖w x‖ ^ 2 ∂μ = ‖w‖ ^ 2 := integral_norm_sq_Lp w
  let U := torusBall S y₀ (5 / 4 * ρ)
  have part (w : SpaceSpinL2 S N) :
      ∫ x, U.indicator (fun _ => (1 : ℝ)) (x i).1 * ‖w x‖ ^ 2 ∂μ ≤ ‖w‖ ^ 2 := by
    rw [← norm w]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg
      (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)) (sq w)
      (ae_of_all _ fun x => ?_)
    exact mul_le_of_le_one_left (sq_nonneg _) (indicator_le_self' (fun _ _ => zero_le_one) _)
  have rhs : 0 ≤ (1 / 4 : ℝ) * ∑ d : Fin 3, ‖hardySectorGradient S u i d‖ ^ 2 := by positivity
  by_cases hV : Integrable (fun x => V (x i).1 * ‖u x‖ ^ 2) μ
  · have hW : Integrable (fun x => V (x i).1 * ‖u x‖ ^ 2 - B * ‖u x‖ ^ 2) μ :=
      hV.sub ((sq u).const_mul B)
    have low : ∫ x, (V (x i).1 * ‖u x‖ ^ 2 - B * ‖u x‖ ^ 2) ∂μ ≤
        (1 / 4 : ℝ) * ∑ d : Fin 3, ‖hardySectorGradient S u i d‖ ^ 2 + C * ‖u‖ ^ 2 := by
      have hP : Integrable (fun x => max (V (x i).1 * ‖u x‖ ^ 2 - B * ‖u x‖ ^ 2) 0) μ :=
        hW.pos_part
      refine (integral_mono hW hP fun x => le_max_left _ _).trans ?_
      rw [integral_eq_lintegral_of_nonneg_ae (f := fun x =>
        max (V (x i).1 * ‖u x‖ ^ 2 - B * ‖u x‖ ^ 2) 0) (ae_of_all _ fun x => le_max_right _ _)
        hP.aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (add_nonneg rhs (by positivity)) ?_
      refine (lintegral_mono_ae ?_).trans (key.trans (ENNReal.ofReal_le_ofReal ?_))
      · filter_upwards [value, hball] with x hx hb
        by_cases h : (x i).1 ∈ U
        · rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [indicator_of_mem h, one_mul]
          nlinarith [sq_nonneg ‖u x‖]
        · have : u x = 0 := hb fun h' => h (image_mono
            (closedBall_subset_closedBall (by linarith)) h')
          simp [this]
      · exact add_le_add (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun d _ => part _) (by norm_num))
          (mul_le_mul_of_nonneg_left (part u) hC)
    rw [integral_sub hV ((sq u).const_mul B), integral_const_mul, norm u] at low
    change ∫ x, V (x i).1 * ‖u x‖ ^ 2 ∂μ ≤ _
    linarith
  · change ∫ x, V (x i).1 * ‖u x‖ ^ 2 ∂μ ≤ _
    rw [integral_undef hV]
    exact add_nonneg rhs (by positivity)

end ThermalCrystals.Ground
