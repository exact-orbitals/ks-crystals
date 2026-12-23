module

public import ThermalCrystals.Ground.ColumnWithHoleForm
public import ThermalCrystals.Ground.AnnulusOrbital
public import ThermalCrystals.Ground.EmptyShellPartition
public import ThermalCrystals.GibbsFarFieldTagged
public import ThermalCrystals.FinitePoleHardy
public import ThermalCrystals.CountCalibratedSlater
public import ThermalCrystals.Ground.ChartSourceField
public import ThermalCrystals.CellMeasure

/-!
# An orbital near the hole

A normalized radial orbital supported in an annulus around the hole. Inserting one electron in it
costs a bounded energy, uniformly in the supercell.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier Transport LocalEnergy RadialCountCutoff Crowding
open Spectator TaggedHessian ShellExcision

/-- The smeared potential of the nuclei of the supercell is the sum of their smeared Green
functions. -/
theorem smearedPotential_nuclei {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (η : NeutralSmear) (z : Cell) :
    letI := M.fintypeSite
    (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * smearPotential (Λ.supercell l hl) G η.profile (z - nucleusCell M l hl j a)) =
      smearedPotential (Λ.supercell l hl) G η (clampedCharges M l hl) z := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  change _ = smearedPotential S G η (clampedCharges M l hl) z
  unfold smearedPotential smearedCharge
  have hG_int : Integrable G (cellMeasure S) := hG.1.smul_measure ENNReal.ofReal_ne_top
  have hper_cont : Continuous (periodizedSmear S η.profile) :=
    continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  let F_ja (j : Fin 3 → Fin l) (a : M.Site) (y : Cell) : ℝ :=
    G y * (M.charge a * periodizedSmear S η.profile (z - y - nucleusCell M l hl j a))
  have hF_ja_int (j : Fin 3 → Fin l) (a : M.Site) : Integrable (F_ja j a) (cellMeasure S) := by
    have hc : Continuous (fun y : Cell =>
        M.charge a * periodizedSmear S η.profile (z - y - nucleusCell M l hl j a)) :=
      (hper_cont.comp ((continuous_const.sub continuous_id).sub continuous_const)).const_mul _
    obtain ⟨Mp, hMp⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hG_int.mul_bdd hc.aestronglyMeasurable (ae_of_all _ fun y => hMp y (mem_univ y))
  have hclamped_sum (y : Cell) :
      G y * ((clampedCharges M l hl).map
        fun q => q.1 * periodizedSmear S η.profile ((z - y) - q.2)).sum =
        ∑ j : Fin 3 → Fin l, ∑ a : M.Site, F_ja j a y := by
    have hs : ((clampedCharges M l hl).map
        fun q => q.1 * periodizedSmear S η.profile ((z - y) - q.2)).sum =
        ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          M.charge a * periodizedSmear S η.profile ((z - y) - nucleusCell M l hl j a) := by
      simp [clampedCharges, nucleusCell, Finset.sum_map_toList, Fintype.sum_prod_type,
        Function.comp_def]
    rw [hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  simp_rw [hclamped_sum]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hF_ja_int j a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun a _ => hF_ja_int j a]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpull_c : (∫ y, F_ja j a y ∂cellMeasure S) =
      M.charge a * ∫ y, G y * periodizedSmear S η.profile
        (z - y - nucleusCell M l hl j a) ∂cellMeasure S := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [F_ja]; ring)
  rw [hpull_c]
  refine congrArg (M.charge a * ·) ?_
  let R := nucleusCell M l hl j a
  unfold smearPotential greenConvolution
  change (∫ ζ, G (z - R - ζ) * greenPeriodize S η.profile ζ ∂cellMeasure S) = _
  rw [integral_cellMeasure_eq_mul, integral_cellMeasure_eq_mul]
  refine congrArg (S.vol * ·) ?_
  have hmp : MeasurePreserving (MeasurableEquiv.subLeft (z - R)) μcell μcell := by
    change MeasurePreserving (fun y : Cell => z - R - y) μcell μcell
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left μcell (z - R)).comp (Measure.measurePreserving_neg μcell)
  rw [← hmp.integral_comp' (fun y => G y * periodizedSmear S η.profile (z - y - R))]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  change G (z - R - ζ) * greenPeriodize S η.profile ζ =
    G (z - R - ζ) * periodizedSmear S η.profile (z - (z - R - ζ) - R)
  rw [greenPeriodize_eq_periodizedSmear]
  have h1 : z - (z - R - ζ) - R = ζ := by abel
  rw [h1]

/-- **An orbital near the hole.** For every `b > 0` there is a smooth radial function `ψ` with `∫
ψ² = 1`, supported in a closed set inside the ball of radius `b / 32`, and a constant `C` such
that inserting an electron in the orbital with density `ψ²` about any point `z₀` into a state `u`
of the other electrons costs at most `C ‖u‖²` more than the Coulomb energy of `u` in the presence
of an electron held at `z₀`. The function and the constant depend only on the crystal and on `b`.
-/
theorem exists_orbital_near_hole {Λ : Lattice} (M : NeutralMotif Λ) {b : ℝ} (hb : 0 < b) :
    ∃ (A_pkt : Set Phys) (ψ_pkt : Phys → ℝ) (C_ins : ℝ),
      0 ≤ C_ins ∧
      IsClosed A_pkt ∧
      A_pkt ⊆ ball (0 : Phys) (b / 32) ∧
      ContDiff ℝ ∞ ψ_pkt ∧
      (∀ x y : Phys, ‖x‖ = ‖y‖ → ψ_pkt x = ψ_pkt y) ∧
      Function.support ψ_pkt ⊆ A_pkt ∧
      (∫ x, ψ_pkt x ^ 2) = 1 ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
        IsPeriodicGreen (Λ.supercell l hl) G →
        ∀ (z₀ : Cell) {f : OneMode (Λ.supercell l hl)}
          (_ : IsRadialOrbital (Λ.supercell l hl) z₀ (b / 32) (fun x => ψ_pkt x ^ 2) f)
          (H : sectorMemH2 (Λ.supercell l hl) (oneElectron (Λ.supercell l hl) f)),
          (inner ℂ f (kineticOrbital (Λ.supercell l hl) f H)).re =
            (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ x, (cutoffPartial ψ_pkt j x) ^ 2 →
          ∀ (u : SpaceSpinL2 (Λ.supercell l hl) (spectators M l)),
            sectorMemH2 (Λ.supercell l hl) u →
            ∀ (Y : SpaceSpinL2 (Λ.supercell l hl) (spectators M l + 1)),
              (Y =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (spectators M l + 1)]
                fun q => (coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) : ℂ) *
                  insertMode (Λ.supercell l hl) (spectators M l) f u q) →
              (inner ℂ f (kineticOrbital (Λ.supercell l hl) f H)).re * ‖u‖ ^ 2 +
                  (inner ℂ (insertMode (Λ.supercell l hl) (spectators M l) f u) Y).re ≤
                (∫ q, jetHoleCoulomb M l hl G z₀ q * ‖u q‖ ^ 2
                    ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) +
                  C_ins * ‖u‖ ^ 2 := by
  classical
  let _ := M.fintypeSite
  let r_p : ℝ := b / 32
  have hr_p : 0 < r_p := by dsimp [r_p]; positivity
  let s : ℝ := b / 64
  let w : ℝ := b / 256
  have hw : 0 < w := by dsimp [w]; positivity
  have hsw : w < s := by dsimp [w, s]; linarith
  let A_pkt : Set Phys := {x : Phys | |‖x‖ - s| ≤ w}
  have hA_closed : IsClosed A_pkt :=
    isClosed_le (continuous_norm.sub continuous_const).abs continuous_const
  have hA_sub : A_pkt ⊆ ball (0 : Phys) r_p := by
    intro x hx
    change |‖x‖ - s| ≤ w at hx
    rw [mem_ball_zero_iff]
    dsimp [s, w, r_p] at hx ⊢
    linarith [(abs_le.mp hx).2]
  let u₀ : Phys → ℝ := annulusBump 0 s w
  have hu₀_sm : ContDiff ℝ ∞ u₀ := annulusBump_smooth 0 hw hsw
  have hu₀_supp : Function.support u₀ ⊆ A_pkt := by
    intro x hx
    by_contra hoff
    exact hx (annulusBump_zero 0 hw (by
      simpa only [sub_zero] using (not_le.mp (show ¬ |‖x‖ - s| ≤ w from hoff)).le))
  have hu₀_cp : HasCompactSupport u₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) r_p)
      (hu₀_supp.trans (hA_sub.trans ball_subset_closedBall))
  have hu₀_sq_int : Integrable (fun x => u₀ x ^ 2) volume :=
    (show Continuous (fun x => u₀ x ^ 2) from hu₀_sm.continuous.pow 2).integrable_of_hasCompactSupport
      (show HasCompactSupport ((fun t : ℝ => t ^ 2) ∘ u₀) from hu₀_cp.comp_left (by norm_num))
  let N_mass : ℝ := ∫ x, u₀ x ^ 2
  have hN_pos : 0 < N_mass := by
    let x₀ : Phys := s • EuclideanSpace.single 0 (1 : ℝ)
    have hx₀_norm : ‖x₀‖ = s := by
      simp [x₀, norm_smul, EuclideanSpace.single, PiLp.norm_single, abs_of_pos (show 0 < s by dsimp [s]; positivity)]
    have hu₀_x₀ : u₀ x₀ ^ 2 = 1 := by
      have hcore : u₀ x₀ = 1 := annulusBump_core 0 hw (by simp [hx₀_norm]; positivity)
      rw [hcore, one_pow]
    have hcont_sq : Continuous (fun x => u₀ x ^ 2) := hu₀_sm.continuous.pow 2
    have hnhds : {x : Phys | (1 / 2 : ℝ) < u₀ x ^ 2} ∈ 𝓝 x₀ :=
      (isOpen_lt continuous_const hcont_sq).mem_nhds (show (1 / 2 : ℝ) < u₀ x₀ ^ 2 by rw [hu₀_x₀]; norm_num)
    obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hvol_pos : 0 < volume.real (ball x₀ ε) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume x₀ hε).ne' measure_ball_lt_top.ne
    have hlow : (1 / 2 : ℝ) * volume.real (ball x₀ ε) ≤ N_mass := by
      calc (1 / 2 : ℝ) * volume.real (ball x₀ ε)
          = ∫ _ in ball x₀ ε, (1 / 2 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in ball x₀ ε, u₀ x ^ 2 :=
            setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne))
              hu₀_sq_int.integrableOn measurableSet_ball fun x hx => (hball_sub hx).le
        _ ≤ N_mass :=
            integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _) hu₀_sq_int
    nlinarith
  let κ : ℝ := (Real.sqrt N_mass)⁻¹
  let ψ_pkt : Phys → ℝ := fun x => κ * u₀ x
  have hψ_sm : ContDiff ℝ ∞ ψ_pkt := contDiff_const.mul hu₀_sm
  have hψ_rad : ∀ x y : Phys, ‖x‖ = ‖y‖ → ψ_pkt x = ψ_pkt y := by
    intro x y he
    simp [ψ_pkt, u₀, annulusBump, he]
  have hψ_supp : Function.support ψ_pkt ⊆ A_pkt :=
    fun x hx => hu₀_supp fun h0 => hx (by simp [ψ_pkt, h0])
  have hψ_unit : (∫ x, ψ_pkt x ^ 2) = 1 := by
    simp only [ψ_pkt, mul_pow, integral_const_mul]
    change κ ^ 2 * N_mass = 1
    rw [show κ ^ 2 = N_mass⁻¹ by simp [κ, inv_pow, Real.sq_sqrt hN_pos.le],
      inv_mul_cancel₀ hN_pos.ne']
  have hρ_rad : ∀ x y : Phys, ‖x‖ = ‖y‖ → ψ_pkt x ^ 2 = ψ_pkt y ^ 2 :=
    fun x y he => congrArg (· ^ 2) (hψ_rad x y he)
  have hρ_smear : GreenSmear r_p (fun x => ψ_pkt x ^ 2) := by
    refine ⟨hr_p, hψ_sm.pow 2, hρ_rad, fun x => sq_nonneg _, ?_, hψ_unit⟩
    intro x hx
    exact hA_sub (hψ_supp fun h0 => hx (by simp [h0]))
  let η_pkt : NeutralSmear :=
    hρ_smear.toNeutral
  let K_pkt : ℝ := (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ x, (cutoffPartial ψ_pkt j x) ^ 2
  have hK_nn : 0 ≤ K_pkt :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨G₁, hG₁, _, _⟩ := periodicGreen_exists Λ
  obtain ⟨B_nuc, hB_nuc⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_of_isSmoothCell (smearedPotential_contDiff Λ hG₁ η_pkt (motifCharges M))).continuousOn
  have hvol_pos : 0 < Λ.vol := abs_pos.mpr Λ.det_ne_zero
  let C_bg : ℝ := (M.q : ℝ) * max (pointShortMass η_pkt.profile) 0 / Λ.vol
  let C_ins : ℝ := K_pkt + max B_nuc 0 + C_bg
  have hC_ins_nn : 0 ≤ C_ins := by
    have : 0 ≤ C_bg := by dsimp [C_bg]; positivity
    dsimp [C_ins]
    positivity
  refine ⟨A_pkt, ψ_pkt, C_ins, hC_ins_nn, hA_closed, hA_sub, hψ_sm, hψ_rad,
    hψ_supp, hψ_unit, ?_⟩
  intro l hl G hG z₀ f hf H hK_eq u hu Y hY
  let S := Λ.supercell l hl
  let n := spectators M l
  let m_bg : ℝ := pointShortMass (fun x => ψ_pkt x ^ 2) / S.vol
  have split := radialOrbital_coulomb_average_split hG hf u hu Y hY
  have nuc := smearedPotential_nuclei M l hl hG η_pkt z₀
  have hnuc_abs :
      |smearedPotential S G η_pkt (clampedCharges M l hl) z₀| ≤ max B_nuc 0 := by
    rw [clamped_potential_fold M η_pkt l hl hG hG₁]
    have hb := hB_nuc (l • z₀) (mem_univ _)
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left _ _)
  have hbg_le : (n : ℝ) * m_bg ≤ C_bg := by
    dsimp only [m_bg, C_bg]
    have hSvol : S.vol = (l : ℝ) ^ 3 * Λ.vol := supercell_volume Λ l hl
    rw [hSvol]
    have hn_le : (n : ℝ) ≤ (M.q : ℝ) * (l : ℝ) ^ 3 := by
      have hsucc := particles_succ M hl
      have : (n : ℝ) + 1 = (M.q : ℝ) * (l : ℝ) ^ 3 := by
        exact_mod_cast hsucc.symm
      linarith
    have hl3_pos : (0 : ℝ) < (l : ℝ) ^ 3 := by
      have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
      positivity
    have hpm : pointShortMass (fun x => ψ_pkt x ^ 2) ≤ max (pointShortMass η_pkt.profile) 0 :=
      le_max_left _ _
    have hpm0 : 0 ≤ max (pointShortMass η_pkt.profile) 0 := le_max_right _ _
    calc (n : ℝ) * (pointShortMass (fun x => ψ_pkt x ^ 2) / ((l : ℝ) ^ 3 * Λ.vol))
        ≤ (n : ℝ) * (max (pointShortMass η_pkt.profile) 0 / ((l : ℝ) ^ 3 * Λ.vol)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
          exact div_le_div_of_nonneg_right hpm (mul_pos hl3_pos hvol_pos).le
      _ ≤ ((M.q : ℝ) * (l : ℝ) ^ 3) *
            (max (pointShortMass η_pkt.profile) 0 / ((l : ℝ) ^ 3 * Λ.vol)) := by
          exact mul_le_mul_of_nonneg_right hn_le (div_nonneg hpm0 (mul_pos hl3_pos hvol_pos).le)
      _ = (M.q : ℝ) * max (pointShortMass η_pkt.profile) 0 / Λ.vol := by
          field_simp [hl3_pos.ne', hvol_pos.ne']
  have hnuc_lower : -(max B_nuc 0) * ‖u‖ ^ 2 ≤
      smearedPotential S G η_pkt (clampedCharges M l hl) z₀ * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_le_of_abs_le hnuc_abs) (sq_nonneg ‖u‖)
  have hbg_mul : (n : ℝ) * m_bg * ‖u‖ ^ 2 ≤ C_bg * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hbg_le (sq_nonneg ‖u‖)
  rw [hK_eq]
  change (inner ℂ (insertMode S n f u) Y).re ≤
    (∫ q, jetHoleCoulomb M l hl G z₀ q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) +
      (n : ℝ) * m_bg * ‖u‖ ^ 2 - (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
        M.charge a * smearPotential S G η_pkt.profile (z₀ - nucleusCell M l hl j a)) * ‖u‖ ^ 2 at split
  rw [nuc] at split
  change K_pkt * ‖u‖ ^ 2 + (inner ℂ (insertMode S n f u) Y).re ≤
    (∫ q, jetHoleCoulomb M l hl G z₀ q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) +
      (K_pkt + max B_nuc 0 + C_bg) * ‖u‖ ^ 2
  linarith

end ThermalCrystals.Ground.FieldWeightedJets
