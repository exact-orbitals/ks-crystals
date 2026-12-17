import ThermalCrystals.SharedCountCalibratedKetHardy
import ThermalCrystals.GibbsShortRangeLocalization
import ThermalCrystals.SharedTaggedHessianRelocSplit

/-!
# The Hardy bound of a Gibbs cell

This file proves `GibbsCell.CoulombFormBound` for every Gibbs cell: the absolute Coulomb
form `∫ |V| |u|²` of every vector `u` is at most a multiple of its kinetic form plus a
multiple of its mass, in `[0, ∞]`. The constants depend on the cell.

For almost every configuration the Ewald energy is the sum of a bounded smeared part, a
constant, the short repulsion of the electron pairs and minus the short attraction of the
nuclei. The two short parts are nonnegative and each is bounded by the kinetic form.

* `pairShort_tag_cutoffs`: for one fixed smear, two distinct electrons and every Fourier
  cutoff, the short pair form is at most a quarter of the squared gradient in the first
  electron plus a multiple of the mass. The partner electron is a frozen centre on almost
  every slice.
* `pairShort_form_real`: the short pair sum on the form domain `H¹`, as a real inequality
  with integrability.
* `pairShort_form_bound`: the short pair sum for all vectors, in `[0, ∞]`.
* `shortAttraction_form_real`, `shortAttraction_form_bound`: the same two statements for
  the short nuclear attraction.
* `GibbsCell.coulombFormBound`: the Hardy bound of the cell.

The one-centre bound on the torus uses the private folding and slice lemmas of
`GibbsShortRangeLocalization`.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate BlobBudget TraceForm

open private fold_short fold_probe frozen_gradient_lift frozen_continuous integrate_spins
  positiveShort_integrable from ThermalCrystals.GibbsShortRangeLocalization

/-- **One centre on the torus.** The short kernel centred at an arbitrary point `q` of the
cell costs a quarter of the gradient density plus a multiple of the mass. The constant
depends on the cell. -/
private theorem short_site_hardy (S : Lattice) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) (hN : NewtonEnclosedMassLaw) :
    ∃ D ≥ (0 : ℝ), ∀ (u : C(Cell, ℂ)) (E : C(Cell, ℝ)),
      (∀ q : Cell, let f := fun x => u (toCell (toCoord S x) + q)
        ContDiff ℝ ∞ f ∧ ∀ x, ‖gradient (Complex.re ∘ f) x‖^2 + ‖gradient (Complex.im ∘ f) x‖^2 =
          E (toCell (toCoord S x) + q)) →
      ∀ q : Cell,
        Integrable (fun θ => positiveShort S η (θ - q) * ‖u θ‖^2) (cellMeasure S) ∧
        (∫ θ, positiveShort S η (θ - q) * ‖u θ‖^2 ∂cellMeasure S) ≤
          (∫ θ, E θ ∂cellMeasure S)/4 + D * ∫ θ, ‖u θ‖^2 ∂cellMeasure S := by
  obtain ⟨B, hB⟩ := complex_short_localization η hη hN
  let P := periodizedSmear S B.profile
  have hP : Continuous P := continuous_of_isSmoothCell (periodizedSmear_smooth S B.smooth B.compact)
  obtain ⟨θ₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hP.continuousOn
  let C := max (P θ₀) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC (θ : Cell) : P θ ≤ C := (hmax (mem_univ θ)).trans (le_max_left _ _)
  let ε := 1/(4*(C+1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨d, hd, hlocal⟩ := hB ε hε
  refine ⟨d*C, mul_nonneg hd hC0, ?_⟩
  intro u E hgrad q
  let F : C(Cell, ℝ) := ⟨fun θ => ‖u θ‖^2, u.continuous.norm.pow 2⟩
  let μ := cellMeasure S
  let _ : μ.IsAddRightInvariant := by dsimp [μ, cellMeasure]; infer_instance
  have hi : Integrable (fun θ => positiveShort S η (θ - q) * F θ) μ :=
    ((measurePreserving_sub_right μ q).integrable_comp_of_integrable
      (positiveShort_integrable S η hη hN)).mul_bdd
      F.continuous.aestronglyMeasurable (ae_of_all _ F.norm_coe_le_norm)
  refine ⟨hi, ?_⟩
  have site : (∫ θ, positiveShort S η (θ - q) * F θ ∂μ) ≤
      ε*(∫ θ, P (θ - q) * E θ ∂μ) + d*(∫ θ, P (θ - q) * F θ ∂μ) := by
    let f := fun x => u (toCell (toCoord S x) + q)
    obtain ⟨hi, he⟩ := hlocal f (hgrad q).1
    rw [fold_short S η hη hN F q hi, ← fold_probe S B E q, ← fold_probe S B F q]
    simpa only [f, F, ContinuousMap.coe_mk, (hgrad q).2] using he
  have bounded (T : C(Cell, ℝ)) (hT : ∀ θ, 0 ≤ T θ) :
      (∫ θ, P (θ - q) * T θ ∂μ) ≤ C * ∫ θ, T θ ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono
      (((hP.comp (continuous_id.sub continuous_const)).mul
        T.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((T.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    exact fun θ => mul_le_mul_of_nonneg_right (hC _) (hT θ)
  have hE (θ : Cell) : 0 ≤ E θ := by
    have hz : toCell (toCoord S (0 : Phys)) = 0 := by
      change toCell (S.A⁻¹.mulVec 0) = 0; rw [Matrix.mulVec_zero]; rfl
    have h := (hgrad θ).2 (0 : Phys)
    rw [hz, zero_add] at h
    exact h ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have bound := site.trans (add_le_add (mul_le_mul_of_nonneg_left (bounded E hE) hε.le)
    (mul_le_mul_of_nonneg_left (bounded F (fun _ => sq_nonneg _)) hd))
  have frac : ε*C ≤ 1/4 := by
    dsimp only [ε]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have cost := mul_le_mul_of_nonneg_right frac (integral_nonneg (μ := μ) hE)
  change (∫ θ, positiveShort S η (θ - q) * F θ ∂μ) ≤ (∫ θ, E θ ∂μ)/4 + d*C * ∫ θ, F θ ∂μ
  linarith only [bound, cost]

/-- The slice inequality at almost every frozen configuration gives the many-body bound,
for a weight that may depend on all coordinates. -/
private theorem weight_gradient_bound_of_frozen (S : Lattice) {n : ℕ} (i : Fin (n+1))
    (v : SpaceSpinL2 S (n+1)) (W : SectorConfig (n+1) → ℝ) (hW : ∀ x, 0 ≤ W x)
    (hWm : Measurable W) (D : ℝ) :
    let μ := fermionConfigMeasure S (n+1)
    let U := fun x : SectorConfig (n+1) => W x * ‖v x‖^2
    let R := fun x : SectorConfig (n+1) =>
      (∑ d, ‖sectorGradient S v i d x‖^2)/4 + D*‖v x‖^2
    (∀ᵐ y ∂fermionConfigMeasure S n,
      Integrable (fun t => U (frozenTag i y t)) (spaceSpinMeasure S) ∧
      (∫ t, U (frozenTag i y t) ∂spaceSpinMeasure S) ≤
        ∫ t, R (frozenTag i y t) ∂spaceSpinMeasure S) →
    Integrable U μ ∧ (∫ x, U x ∂μ) ≤ (∑ d, ‖sectorGradient S v i d‖^2)/4 + D*‖v‖^2 := by
  intro μ U R h
  have hsq (u : SpaceSpinL2 S (n+1)) : Integrable (fun x => ‖u x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have gm := fun d => hsq (sectorGradient S v i d)
  have gs := integrable_finsetSum Finset.univ (fun d _ => gm d)
  have ir := (gs.div_const 4).add ((hsq v).const_mul D)
  obtain ⟨hi, hb⟩ := form_of_frozen_tag S i U R (fun x => mul_nonneg (hW _) (sq_nonneg _))
    (hWm.aestronglyMeasurable.mul (hsq v).1) ir h
  refine ⟨hi, hb.trans_eq ?_⟩
  calc
    _ = (∫ x, (∑ d, ‖sectorGradient S v i d x‖^2)/4 ∂μ) + ∫ x, D*‖v x‖^2 ∂μ :=
      integral_add (gs.div_const 4) ((hsq v).const_mul D)
    _ = _ := by
      rw [integral_div, integral_finsetSum _ (fun d _ => gm d), integral_const_mul]
      simp only [μ, sector_norm_square]

/-- **One pair, Fourier cutoffs.** For one smear and two distinct electrons, the short pair
form of every Fourier cutoff is at most a quarter of the squared gradient in the first
electron plus a multiple of the mass. The constant depends on the cell and on the smear,
not on the particle number. -/
theorem pairShort_tag_cutoffs (S : Lattice) (η : NeutralSmear) {a₀ : ℝ}
    (hη : GreenSmear a₀ η.profile) (hN : NewtonEnclosedMassLaw) :
    ∃ D ≥ (0 : ℝ), ∀ (N k : ℕ) (u : SpaceSpinL2 S N) (i j : Fin N), j ≠ i →
      let v := sectorTruncate S k u
      let U := fun x : SectorConfig N => positiveShort S η ((x i).1 - (x j).1) * ‖v x‖^2
      Integrable U (fermionConfigMeasure S N) ∧ (∫ x, U x ∂fermionConfigMeasure S N) ≤
        (∑ d, ‖sectorGradient S v i d‖^2)/4 + D*‖v‖^2 := by
  classical
  obtain ⟨D, hD, H⟩ := short_site_hardy S η hη hN
  refine ⟨D, hD, ?_⟩
  intro N k u i j hji v U
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
    have hwm := positiveShort_measurable S η hη
    have hw0 (θ : Cell) : 0 ≤ positiveShort S η θ := le_max_right _ _
    apply weight_gradient_bound_of_frozen S i v
      (fun x => positiveShort S η ((x i).1 - (x (i.succAbove m)).1)) (fun _ => hw0 _)
      (hwm.comp ((measurable_fst.comp (measurable_pi_apply i)).sub
        (measurable_fst.comp (measurable_pi_apply (i.succAbove m))))) D
    obtain ⟨p, g, hg, hs, hae⟩ := cutoff_frozen_gradient S k u i
    filter_upwards [hae] with y hy
    let Q := frozenTag i y
    have hQ := frozen_continuous i y
    let q : Cell := (y m).1
    let F := fun t => ‖p (Q t)‖^2
    let E := fun t => ∑ j, ‖g i j (Q t)‖^2
    have hF : Continuous F := (p.continuous.comp hQ).norm.pow 2
    have hE : Continuous E :=
      continuous_finsetSum _ fun j _ => ((g i j).continuous.comp hQ).norm.pow 2
    let A := fun t : Cell × Fin 2 => positiveShort S η (t.1 - q) * F t
    let R := fun t : Cell × Fin 2 => E t/4 + D*F t
    have hspin := integrate_spins S A R
      ((hwm.comp (measurable_fst.sub measurable_const)).mul hF.measurable)
      ((hE.div_const 4).add (hF.const_mul D)) (fun s => by
        let T := fun θ : Cell => (θ, s)
        have hT : Continuous T := continuous_id.prodMk continuous_const
        let u' : C(Cell, ℂ) := ⟨fun θ => p (Q (T θ)), p.continuous.comp (hQ.comp hT)⟩
        let E' : C(Cell, ℝ) := ⟨fun θ => E (T θ), hE.comp hT⟩
        obtain ⟨hi, he⟩ := H u' E' (frozen_gradient_lift S i y s p g hg hs) q
        refine ⟨hi, he.trans_eq ?_⟩
        have fi : Integrable (fun θ => F (T θ)) (cellMeasure S) :=
          (hF.comp hT).integrable_of_hasCompactSupport (.of_compactSpace _)
        have ei : Integrable (fun θ => E (T θ)) (cellMeasure S) :=
          (hE.comp hT).integrable_of_hasCompactSupport (.of_compactSpace _)
        symm
        exact (integral_add (ei.div_const 4) (fi.const_mul D)).trans
          (congrArg₂ (·+·) (integral_div _ _) (integral_const_mul D _)))
    have same (t) : (Q t i) = t := by
      simp [Q, frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have other (t) : (Q t (i.succAbove m)) = y m := by
      simp [Q, frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have aeA : (fun t => positiveShort S η ((Q t i).1 - (Q t (i.succAbove m)).1) * ‖v (Q t)‖^2)
        =ᵐ[spaceSpinMeasure S] A :=
      hy.mono fun t ht => by simp only [A, F, q, same, other, show v (Q t) = p (Q t) from ht.1]
    have aeR : (fun t => (∑ j, ‖sectorGradient S v i j (Q t)‖^2)/4 + D*‖v (Q t)‖^2)
        =ᵐ[spaceSpinMeasure S] R :=
      hy.mono fun t ht => by
        simp only [R, E, F, show v (Q t) = p (Q t) from ht.1,
          show ∀ j, sectorGradient S v i j (Q t) = g i j (Q t) from ht.2]
    exact ⟨hspin.1.congr aeA.symm,
      (integral_congr_ae aeA).le.trans (hspin.2.trans_eq (integral_congr_ae aeR).symm)⟩

/-- The kinetic form of a Fourier cutoff is half of its squared gradient. -/
private theorem sectorKin_truncate_re (S : Lattice) {N : ℕ} (k : ℕ) (u : SpaceSpinL2 S N) :
    (sectorKin S (sectorTruncate S k u) (sectorTruncate S k u)).re =
      (∑ i, ∑ d, ‖sectorGradient S (sectorTruncate S k u) i d‖^2)/2 := by
  let v := sectorTruncate S k u
  have e : sectorKin S v v = (((∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/2 : ℝ) : ℂ) := by
    rw [sectorKin_eq_gradPairing S v v (sectorTruncate_smooth S k _) (sectorTruncate_smooth S k _)]
    simp only [inner_self_eq_norm_sq_to_K]
    change (1/2 : ℂ)*(∑ i, ∑ d, ((‖sectorGradient S v i d‖ : ℂ)^2)) = _
    push_cast
    ring
  exact congrArg Complex.re e

/-- **The short pair sum on the form domain.** For one smear, the short pair form of every
`H¹` vector is integrable and at most a multiple of its kinetic form plus a multiple of its
mass. The constants depend on the cell and on the particle number. -/
theorem pairShort_form_real (S : Lattice) (N : ℕ) (η : NeutralSmear) {a₀ : ℝ}
    (hη : GreenSmear a₀ η.profile) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ u : SpaceSpinL2 S N, sectorMemH1 S u →
      Integrable (fun x => (∑ i : Fin N, ∑ j ∈ Finset.Iio i,
          positiveShort S η ((x i).1 - (x j).1)) * ‖u x‖^2) (fermionConfigMeasure S N) ∧
      (∫ x, (∑ i : Fin N, ∑ j ∈ Finset.Iio i,
          positiveShort S η ((x i).1 - (x j).1)) * ‖u x‖^2 ∂fermionConfigMeasure S N) ≤
        (N:ℝ)/2 * (sectorKin S u u).re + b * ‖u‖^2 := by
  obtain ⟨D, hD, htag⟩ := pairShort_tag_cutoffs S η hη newtonEnclosedMassLaw
  refine ⟨(N:ℝ)*((N:ℝ)*D), by positivity, fun u hu => ?_⟩
  let μ := fermionConfigMeasure S N
  let w := positiveShort S η
  have hw (θ : Cell) : 0 ≤ w θ := le_max_right _ _
  refine sector_nonneg_form_of_cutoffs S u hu
    (fun x => ∑ i : Fin N, ∑ j ∈ Finset.Iio i, w ((x i).1 - (x j).1))
    (fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw _)
    ((N:ℝ)/2) ((N:ℝ)*((N:ℝ)*D)) ?_
  intro k v
  let g (i j : Fin N) (x : SectorConfig N) := w ((x i).1 - (x j).1) * ‖v x‖^2
  have eqn (x : SectorConfig N) :
      (∑ i : Fin N, ∑ j ∈ Finset.Iio i, w ((x i).1 - (x j).1)) * ‖v x‖^2 =
        ∑ i : Fin N, ∑ j ∈ Finset.Iio i, g i j x := by
    simp only [Finset.sum_mul, g]
  have hne {i j : Fin N} (hj : j ∈ Finset.Iio i) : j ≠ i := (Finset.mem_Iio.mp hj).ne
  have hi (i j : Fin N) (hj : j ∈ Finset.Iio i) : Integrable (g i j) μ :=
    (htag N k u i j (hne hj)).1
  have hin (i : Fin N) : Integrable (fun x => ∑ j ∈ Finset.Iio i, g i j x) μ :=
    integrable_finsetSum _ (fun j hj => hi i j hj)
  simp only [eqn]
  refine ⟨integrable_finsetSum _ (fun i _ => hin i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hin i)]
  have hgrad : (sectorKin S v v).re = (∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/2 :=
    sectorKin_truncate_re S k u
  let G (i : Fin N) := ∑ d, ‖sectorGradient S v i d‖^2
  have hG (i : Fin N) : 0 ≤ G i := Finset.sum_nonneg fun d _ => sq_nonneg _
  have inner (i : Fin N) :
      (∫ x, ∑ j ∈ Finset.Iio i, g i j x ∂μ) ≤ (N:ℝ) * (G i/4 + D*‖v‖^2) := by
    rw [integral_finsetSum _ (fun j hj => hi i j hj)]
    calc (∑ j ∈ Finset.Iio i, ∫ x, g i j x ∂μ)
        ≤ ∑ _j ∈ Finset.Iio i, (G i/4 + D*‖v‖^2) :=
          Finset.sum_le_sum fun j hj => (htag N k u i j (hne hj)).2
      _ = ((Finset.Iio i).card : ℝ) * (G i/4 + D*‖v‖^2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N:ℝ) * (G i/4 + D*‖v‖^2) := by
          apply mul_le_mul_of_nonneg_right _ (add_nonneg (div_nonneg (hG i) (by norm_num))
            (mul_nonneg hD (sq_nonneg _)))
          rw [Fin.card_Iio]
          exact_mod_cast i.isLt.le
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => inner i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change (∑ i, ∫ x, ∑ j ∈ Finset.Iio i, g i j x ∂μ) ≤
    (N:ℝ)*((∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/4 + (N:ℝ)*(D*‖v‖^2)) at hsum
  change (∑ i, ∫ x, ∑ j ∈ Finset.Iio i, g i j x ∂μ) ≤
    (N:ℝ)/2 * (sectorKin S v v).re + (N:ℝ)*((N:ℝ)*D)*‖v‖^2
  rw [hgrad]
  linarith only [hsum]

/-- A real form bound on the form domain `H¹` gives the bound in `[0, ∞]` for every vector:
off the form domain the kinetic form is infinite. -/
private theorem ennreal_form_of_real (S : Lattice) {N : ℕ} (W : SectorConfig N → ℝ)
    (hW : ∀ x, 0 ≤ W x) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ u : SpaceSpinL2 S N, sectorMemH1 S u →
      Integrable (fun x => W x * ‖u x‖^2) (fermionConfigMeasure S N) ∧
      (∫ x, W x * ‖u x‖^2 ∂fermionConfigMeasure S N) ≤ a*(sectorKin S u u).re + b*‖u‖^2)
    (u : SpaceSpinL2 S N) :
    ∫⁻ x, ENNReal.ofReal (W x * ‖u x‖^2) ∂fermionConfigMeasure S N ≤
      ENNReal.ofReal (a+1) * sectorKinENN S u + ENNReal.ofReal (b * ‖u‖^2) := by
  by_cases htop : sectorKinENN S u = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne', top_add]
    exact le_top
  · obtain ⟨hi, hle⟩ := h u (sectorMemH1_of_kinENN u htop)
    rw [sectorKin_re_eq S u htop] at hle
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x => mul_nonneg (hW x) (sq_nonneg _))]
    calc ENNReal.ofReal (∫ x, W x * ‖u x‖^2 ∂fermionConfigMeasure S N)
        ≤ ENNReal.ofReal (a * (sectorKinENN S u).toReal + b*‖u‖^2) :=
          ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal a * sectorKinENN S u + ENNReal.ofReal (b*‖u‖^2) := by
          rw [ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg)
            (mul_nonneg hb (sq_nonneg _)), ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal htop]
      _ ≤ ENNReal.ofReal (a+1) * sectorKinENN S u + ENNReal.ofReal (b*‖u‖^2) :=
          add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) le_rfl

/-- **The short pair sum in `[0, ∞]`.** For one smear, the short pair form of every vector
is at most a multiple of its kinetic form plus a multiple of its mass. The right side is
infinite off the form domain. The constants depend on the cell, on the particle number
and on the smear. -/
theorem pairShort_form_bound (S : Lattice) (N : ℕ) (η : NeutralSmear) {a₀ : ℝ}
    (hη : GreenSmear a₀ η.profile) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ u : SpaceSpinL2 S N,
      ∫⁻ x, ENNReal.ofReal ((∑ i : Fin N, ∑ j ∈ Finset.Iio i,
          positiveShort S η ((x i).1 - (x j).1)) * ‖u x‖^2) ∂fermionConfigMeasure S N ≤
        ENNReal.ofReal a * sectorKinENN S u + ENNReal.ofReal (b * ‖u‖^2) := by
  obtain ⟨b, hb, h⟩ := pairShort_form_real S N η hη
  exact ⟨(N:ℝ)/2 + 1, b, by positivity, hb, ennreal_form_of_real S _
    (fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _)
    _ _ (by positivity) hb h⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- **The short nuclear attraction on the form domain.** For one smear, the short nuclear
attraction form of every `H¹` vector is integrable and at most half of its kinetic form
plus a multiple of its mass. -/
theorem shortAttraction_form_real (M : NeutralMotif Λ) (hl : 1 ≤ l) (η : NeutralSmear)
    {a₀ : ℝ} (hη : GreenSmear a₀ η.profile) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3),
      sectorMemH1 (Λ.supercell l hl) u →
      Integrable (fun x => shortAttraction M hl (positiveShort (Λ.supercell l hl) η) x * ‖u x‖^2)
        (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) ∧
      (∫ x, shortAttraction M hl (positiveShort (Λ.supercell l hl) η) x * ‖u x‖^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) ≤
        (1/2:ℝ) * (sectorKin (Λ.supercell l hl) u u).re + b * ‖u‖^2 := by
  classical
  obtain ⟨D, hD, htag⟩ := short_nuclear_tag_cutoffs M η hη newtonEnclosedMassLaw
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let w := positiveShort S η
  let W := shortNuclearPotential M hl w
  refine ⟨D*(N:ℝ), by positivity, fun u hu => ?_⟩
  have hpos (x) : 0 ≤ shortAttraction M hl w x := by
    let _ := M.fintypeSite
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg
      fun a _ => mul_nonneg (M.charge_pos a).le (le_max_right _ _)
  refine sector_nonneg_form_of_cutoffs S u hu (shortAttraction M hl w) hpos (1/2) (D*(N:ℝ)) ?_
  intro k v
  let g (i : Fin N) (x : SectorConfig N) := W (x i).1 * ‖v x‖^2
  have eqn (x) : shortAttraction M hl w x * ‖v x‖^2 = ∑ i, g i x := Finset.sum_mul ..
  have hi (i) : Integrable (g i) μ := (htag l hl N k u i).1
  simp only [eqn]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hgrad : (sectorKin S v v).re = (∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/2 :=
    sectorKin_truncate_re S k u
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (htag l hl N k u i).2)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  change (∑ i, ∫ x, g i x ∂μ) ≤
    (∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/4 + (N:ℝ)*(D*‖v‖^2) at hsum
  linarith only [hsum, hgrad]

/-- **The short nuclear attraction in `[0, ∞]`.** For one smear, the short nuclear attraction
form of every vector is at most a multiple of its kinetic form plus a multiple of its
mass. -/
theorem shortAttraction_form_bound (M : NeutralMotif Λ) (hl : 1 ≤ l) (η : NeutralSmear)
    {a₀ : ℝ} (hη : GreenSmear a₀ η.profile) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3),
      ∫⁻ x, ENNReal.ofReal
          (shortAttraction M hl (positiveShort (Λ.supercell l hl) η) x * ‖u x‖^2)
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤
        ENNReal.ofReal a * sectorKinENN (Λ.supercell l hl) u + ENNReal.ofReal (b * ‖u‖^2) := by
  classical
  obtain ⟨b, hb, h⟩ := shortAttraction_form_real M hl η hη
  refine ⟨(1/2:ℝ) + 1, b, by positivity, hb, ennreal_form_of_real (Λ.supercell l hl) _
    (fun x => ?_) _ _ (by positivity) hb h⟩
  let _ := M.fintypeSite
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg
    fun a _ => mul_nonneg (M.charge_pos a).le (le_max_right _ _)

/-- The Coulomb energy of a bounded kernel is bounded on configuration space. -/
private theorem coulomb_abs_le_of_bounded (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (K : Cell → ℝ) (C : ℝ) (hK : ∀ θ, |K θ| ≤ C) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x, |coulomb M l hl K x| ≤ C₁ := by
  classical
  let _ := M.fintypeSite
  let N := M.q*l^3
  let S := Λ.supercell l hl
  let C₁ := (∑ i : Fin N, ∑ _j ∈ Finset.Iio i, C) +
    ∑ _i : Fin N, ∑ _j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * C
  have bound (x : SectorConfig N) : |coulomb M l hl K x| ≤ C₁ := by
    have e : coulomb M l hl K x = (∑ i, ∑ j ∈ Finset.Iio i, K ((x i).1 - (x j).1)) -
        ∑ i, ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          M.charge a * K ((x i).1 - toCell (toCoord S (M.nuclearPosition l j a))) := rfl
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hK _))
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)))
      rw [abs_mul, abs_of_pos (M.charge_pos a)]
      exact mul_le_mul_of_nonneg_left (hK _) (M.charge_pos a).le
  exact ⟨C₁, (abs_nonneg _).trans (bound (fun _ => (0, 0))), bound⟩

/-- For almost every configuration the absolute Ewald energy is at most a constant plus
the short pair sum plus the short nuclear attraction. -/
private theorem coulomb_abs_le_short_ae (M : NeutralMotif Λ) (hl : 1 ≤ l)
    (G K w : Cell → ℝ) (m C₁ : ℝ) (hm : 0 ≤ m) (hw : ∀ θ, 0 ≤ w θ)
    (hK : ∀ x, |coulomb M l hl K x| ≤ C₁)
    (hs : G =ᵐ[μcell] fun θ => K θ + w θ - m) :
    ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      |coulomb M l hl G x| ≤
        (C₁ + m*((M.q*l^3 : ℕ):ℝ)*(((M.q*l^3 : ℕ):ℝ)+1)/2) +
          (∑ i : Fin (M.q*l^3), ∑ j ∈ Finset.Iio i, w ((x i).1 - (x j).1)) +
          shortAttraction M hl w x := by
  classical
  let _ := M.fintypeSite
  have hh : G =ᵐ[μcell] ((K+w) + fun _ => -m) :=
    hs.mono fun θ hx => by simpa only [Pi.add_apply, sub_eq_add_neg] using hx
  filter_upwards [coulomb_congr_ae M l hl hh] with x hx
  rw [hx, coulomb_add, coulomb_add, coulomb_constant]
  have hp : 0 ≤ ∑ i : Fin (M.q*l^3), ∑ j ∈ Finset.Iio i, w ((x i).1 - (x j).1) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw _
  have hq : 0 ≤ shortAttraction M hl w x :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg
      fun a _ => mul_nonneg (M.charge_pos a).le (hw _)
  have hA : coulomb M l hl w x =
      (∑ i : Fin (M.q*l^3), ∑ j ∈ Finset.Iio i, w ((x i).1 - (x j).1)) -
        shortAttraction M hl w x := rfl
  have hc : 0 ≤ m*((M.q*l^3 : ℕ):ℝ)*(((M.q*l^3 : ℕ):ℝ)+1)/2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp (hK x)
  rw [hA, neg_neg, abs_le]
  constructor <;> linarith only [hp, hq, hc, h1, h2]

/-- Three nonnegative weights against one density, in `[0, ∞]`. -/
private theorem lintegral_abs_le_three {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (V P A ρ : α → ℝ) (c : ℝ) (hc : 0 ≤ c) (hP : ∀ x, 0 ≤ P x) (hA : ∀ x, 0 ≤ A x)
    (hρ : ∀ x, 0 ≤ ρ x) (hρm : AEMeasurable ρ μ) (hPm : Measurable P)
    (hae : ∀ᵐ x ∂μ, |V x| ≤ c + P x + A x) :
    ∫⁻ x, ENNReal.ofReal (|V x| * ρ x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (c * ρ x) ∂μ + ∫⁻ x, ENNReal.ofReal (P x * ρ x) ∂μ +
        ∫⁻ x, ENNReal.ofReal (A x * ρ x) ∂μ := by
  have m1 : AEMeasurable (fun x => ENNReal.ofReal (c * ρ x)) μ :=
    (hρm.const_mul c).ennreal_ofReal
  have m2 : AEMeasurable (fun x => ENNReal.ofReal (P x * ρ x)) μ :=
    (hPm.aemeasurable.mul hρm).ennreal_ofReal
  have m12 : AEMeasurable
      (fun x => ENNReal.ofReal (c * ρ x) + ENNReal.ofReal (P x * ρ x)) μ := m1.add m2
  calc ∫⁻ x, ENNReal.ofReal (|V x| * ρ x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (c * ρ x) + ENNReal.ofReal (P x * ρ x)) +
          ENNReal.ofReal (A x * ρ x) ∂μ := by
        refine lintegral_mono_ae (hae.mono fun x hx => ?_)
        rw [← ENNReal.ofReal_add (mul_nonneg hc (hρ x)) (mul_nonneg (hP x) (hρ x)),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hc (hρ x)) (mul_nonneg (hP x) (hρ x)))
            (mul_nonneg (hA x) (hρ x))]
        apply ENNReal.ofReal_le_ofReal
        have h := mul_le_mul_of_nonneg_right hx (hρ x)
        linarith only [h]
    _ = _ := by rw [lintegral_add_left' m12, lintegral_add_left' m1]

/-- **The Hardy bound of a Gibbs cell.** The absolute Coulomb form of every vector is at
most a multiple of its kinetic form plus a multiple of its mass, in `[0, ∞]`. -/
theorem GibbsCell.coulombFormBound (B : GibbsCell M β l hl) : B.CoulombFormBound := by
  classical
  obtain ⟨δ, a, η, hη, hδ, sep, small, small'⟩ := physical_smear_geometry Λ (d := 1) one_pos
  obtain ⟨_, _, hdata⟩ := short_kernel_uniform_data Λ η hη hδ sep small small'
    newtonEnclosedMassLaw euclidean_newton_poisson
    (green_off_pole_of_weyl euclidean_harmonic_weyl euclidean_newton_poisson)
  obtain ⟨_, hw, hm, hs⟩ := hdata l hl B.green B.green_eq
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let K := symmetricSmearPair S B.green η
  let w := positiveShort S η
  have hKc : Continuous K := symmetricSmearPair_continuous S B.green_eq η
  obtain ⟨θ₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hKc.abs.continuousOn
  obtain ⟨C₁, hC₁, hK⟩ := coulomb_abs_le_of_bounded M l hl K (|K θ₀|)
    (fun θ => hmax (mem_univ θ))
  obtain ⟨ap, bp, hap, hbp, hpair⟩ := pairShort_form_bound S N η hη
  obtain ⟨an, bn, han, hbn, hnuc⟩ := shortAttraction_form_bound M hl η hη
  have hae := coulomb_abs_le_short_ae M hl B.green K w _ C₁ hm hw hK hs
  let c := C₁ + shortKernelMass η.profile / S.vol * ((N : ℕ):ℝ) * (((N : ℕ):ℝ)+1)/2
  have hc : 0 ≤ c := add_nonneg hC₁ (by positivity)
  have hwm : Measurable w := positiveShort_measurable S η hη
  have hPm : Measurable (fun x : SectorConfig N =>
      ∑ i : Fin N, ∑ j ∈ Finset.Iio i, w ((x i).1 - (x j).1)) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hwm.comp ((measurable_fst.comp (measurable_pi_apply i)).sub
        (measurable_fst.comp (measurable_pi_apply j)))
  have hA0 (x : SectorConfig N) : 0 ≤ shortAttraction M hl w x := by
    let _ := M.fintypeSite
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg
      fun a _ => mul_nonneg (M.charge_pos a).le (hw _)
  refine ⟨ap + an, c + bp + bn, by positivity, by positivity, fun u => ?_⟩
  have hρ : Integrable (fun x => ‖u x‖^2) μ := L2_integrable_norm_sq u
  have hconst : ∫⁻ x, ENNReal.ofReal (c * ‖u x‖^2) ∂μ = ENNReal.ofReal (c * ‖u‖^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hρ.const_mul c)
      (ae_of_all _ fun x => mul_nonneg hc (sq_nonneg _)), integral_const_mul,
      L2_integral_norm_sq]
  have three := lintegral_abs_le_three μ (coulomb M l hl B.green)
    (fun x => ∑ i : Fin N, ∑ j ∈ Finset.Iio i, w ((x i).1 - (x j).1))
    (shortAttraction M hl w) (fun x => ‖u x‖^2) c hc
    (fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw _) hA0
    (fun x => sq_nonneg _) hρ.1.aemeasurable hPm hae
  rw [hconst] at three
  refine three.trans ((add_le_add (add_le_add le_rfl (hpair u)) (hnuc u)).trans_eq ?_)
  rw [ENNReal.ofReal_add hap.le han.le,
    show (c + bp + bn) * ‖u‖^2 = c * ‖u‖^2 + bp * ‖u‖^2 + bn * ‖u‖^2 by ring,
    ENNReal.ofReal_add (add_nonneg (mul_nonneg hc (sq_nonneg _)) (mul_nonneg hbp (sq_nonneg _)))
      (mul_nonneg hbn (sq_nonneg _)),
    ENNReal.ofReal_add (mul_nonneg hc (sq_nonneg _)) (mul_nonneg hbp (sq_nonneg _))]
  ring

end ThermalCrystals.PhysicalBoundary
