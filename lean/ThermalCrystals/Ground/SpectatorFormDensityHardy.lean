import ThermalCrystals.Ground.SpectatorForm
import ThermalCrystals.Ground.EmptyShellGreen
import ThermalCrystals.SharedCountCoulombFormBound
import ThermalCrystals.SharedCountCalibratedForm
import ThermalCrystals.PhysicalSpectatorCoulombAssembly

/-!
# Form-boundedness of the tagged Coulomb potential (density step, Hardy layer)

For a ground cell `E`, a fixed receiver `z : Cell` and the spectator sector of
`n = spectators M l` electrons, the tagged potential

`U_z q = coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q))`

is a finite sum of periodic Green terms (tag-spectator, spectator pairs, spectator-nucleus) and a
constant (tag-nucleus). This file proves that its absolute value is form-bounded by the kinetic
form on the physical `H¹` form domain:

* `GroundCell.taggedCoulomb_aestronglyMeasurable`: `U_z` is almost everywhere strongly measurable
  on the spectator configurations, for every receiver `z`.
* `GroundCell.taggedCoulomb_form_bound`: for every receiver `z` there are constants `a, b ≥ 0`
  with `∫ |U_z| |u|² ≤ a · Re sectorKin(u, u) + b ‖u‖²` for every `u ∈ H¹`, and the integrand is
  integrable. The constants depend on the cell and on `z`.
* `GroundCell.integrable_taggedCoulomb_of_memH1`: `U_z |u|²` is integrable for every `u ∈ H¹`.

No hypothesis on `z` is needed: the tag-nucleus term is a constant in the spectators, whatever
value the Green representative takes at the point `z - R`.

Proof. Almost everywhere the Green function is `K + w - m` with `K` continuous, `w ≥ 0` the short
kernel `positiveShort` and `m` a constant (`short_kernel_uniform_data`). The three short sums are
bounded by the kinetic form: the pair sum by `pairShort_form_real`, the nuclear sum by
`short_nuclear_tag_cutoffs`, and the tag-spectator sum by the one-centre Hardy bound at the centre
`z` (`site_tag_cutoffs`, from the private one-centre lemma of `SharedCountCoulombFormBound`).
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private short_site_hardy coulomb_abs_le_of_bounded sectorKin_truncate_re from
  ThermalCrystals.SharedCountCoulombFormBound
open private frozen_gradient_lift frozen_continuous integrate_spins from
  ThermalCrystals.GibbsShortRangeLocalization
open private qmp_eval_sub qmp_pair_diff from ThermalCrystals.Ground.EmptyShellGreen

/-! ### One fixed centre -/

/-- **One fixed centre, Fourier cutoffs.** For one smear, one electron `i` and a fixed centre
`z` of the cell, the short form of every Fourier cutoff is at most a quarter of the squared
gradient in the electron `i` plus a multiple of the mass. The constant depends on the cell and on
the smear, not on the centre or on the particle number. -/
private theorem site_tag_cutoffs (S : Lattice) (η : NeutralSmear) {a₀ : ℝ}
    (hη : GreenSmear a₀ η.profile) (hN : NewtonEnclosedMassLaw) :
    ∃ D ≥ (0 : ℝ), ∀ (N k : ℕ) (u : SpaceSpinL2 S N) (i : Fin N) (z : Cell),
      let v := sectorTruncate S k u
      let U := fun x : SectorConfig N => positiveShort S η ((x i).1 - z) * ‖v x‖ ^ 2
      Integrable U (fermionConfigMeasure S N) ∧ (∫ x, U x ∂fermionConfigMeasure S N) ≤
        (∑ d, ‖sectorGradient S v i d‖ ^ 2) / 4 + D * ‖v‖ ^ 2 := by
  classical
  obtain ⟨D, hD, H⟩ := short_site_hardy S η hη hN
  refine ⟨D, hD, ?_⟩
  intro N k u i z v U
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hwm := positiveShort_measurable S η hη
    have hw0 (θ : Cell) : 0 ≤ positiveShort S η θ := le_max_right _ _
    apply tag_gradient_bound_of_frozen S i v (fun θ => positiveShort S η (θ - z))
      (fun _ => hw0 _) (hwm.comp (measurable_id.sub measurable_const)) D
    obtain ⟨p, g, hg, hs, hae⟩ := cutoff_frozen_gradient S k u i
    filter_upwards [hae] with y hy
    let Q := frozenTag i y
    have hQ := frozen_continuous i y
    let F := fun t => ‖p (Q t)‖ ^ 2
    let E := fun t => ∑ j, ‖g i j (Q t)‖ ^ 2
    have hF : Continuous F := (p.continuous.comp hQ).norm.pow 2
    have hE : Continuous E :=
      continuous_finsetSum _ fun j _ => ((g i j).continuous.comp hQ).norm.pow 2
    let A := fun t : Cell × Fin 2 => positiveShort S η (t.1 - z) * F t
    let R := fun t : Cell × Fin 2 => E t / 4 + D * F t
    have hspin := integrate_spins S A R
      ((hwm.comp (measurable_fst.sub measurable_const)).mul hF.measurable)
      ((hE.div_const 4).add (hF.const_mul D)) (fun s => by
        let T := fun θ : Cell => (θ, s)
        have hT : Continuous T := continuous_id.prodMk continuous_const
        let u' : C(Cell, ℂ) := ⟨fun θ => p (Q (T θ)), p.continuous.comp (hQ.comp hT)⟩
        let E' : C(Cell, ℝ) := ⟨fun θ => E (T θ), hE.comp hT⟩
        obtain ⟨hi, he⟩ := H u' E' (frozen_gradient_lift S i y s p g hg hs) z
        refine ⟨hi, he.trans_eq ?_⟩
        have fi : Integrable (fun θ => F (T θ)) (cellMeasure S) :=
          (hF.comp hT).integrable_of_hasCompactSupport (.of_compactSpace _)
        have ei : Integrable (fun θ => E (T θ)) (cellMeasure S) :=
          (hE.comp hT).integrable_of_hasCompactSupport (.of_compactSpace _)
        symm
        exact (integral_add (ei.div_const 4) (fi.const_mul D)).trans
          (congrArg₂ (· + ·) (integral_div _ _) (integral_const_mul D _)))
    have same (t) : (Q t i) = t := by
      simp [Q, frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have aeA : (fun t => positiveShort S η ((Q t i).1 - z) * ‖v (Q t)‖ ^ 2)
        =ᵐ[spaceSpinMeasure S] A :=
      hy.mono fun t ht => by simp only [A, F, same, show v (Q t) = p (Q t) from ht.1]
    have aeR : (fun t => (∑ j, ‖sectorGradient S v i j (Q t)‖ ^ 2) / 4 + D * ‖v (Q t)‖ ^ 2)
        =ᵐ[spaceSpinMeasure S] R :=
      hy.mono fun t ht => by
        simp only [R, E, F, show v (Q t) = p (Q t) from ht.1,
          show ∀ j, sectorGradient S v i j (Q t) = g i j (Q t) from ht.2]
    exact ⟨hspin.1.congr aeA.symm,
      (integral_congr_ae aeA).le.trans (hspin.2.trans_eq (integral_congr_ae aeR).symm)⟩

/-- **The one-centre short sum on the form domain.** For one smear and every centre `z`, the
short form `∑ᵢ w(xᵢ - z)` of every `H¹` vector is integrable and at most half of its kinetic form
plus a multiple of its mass. -/
private theorem siteShort_form_real (S : Lattice) (N : ℕ) (η : NeutralSmear) {a₀ : ℝ}
    (hη : GreenSmear a₀ η.profile) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (z : Cell) (u : SpaceSpinL2 S N), sectorMemH1 S u →
      Integrable (fun x => (∑ i : Fin N, positiveShort S η ((x i).1 - z)) * ‖u x‖ ^ 2)
        (fermionConfigMeasure S N) ∧
      (∫ x, (∑ i : Fin N, positiveShort S η ((x i).1 - z)) * ‖u x‖ ^ 2
          ∂fermionConfigMeasure S N) ≤
        (1 / 2 : ℝ) * (sectorKin S u u).re + b * ‖u‖ ^ 2 := by
  obtain ⟨D, hD, htag⟩ := site_tag_cutoffs S η hη newtonEnclosedMassLaw
  refine ⟨D * (N : ℝ), by positivity, fun z u hu => ?_⟩
  let μ := fermionConfigMeasure S N
  let w := positiveShort S η
  have hw (θ : Cell) : 0 ≤ w θ := le_max_right _ _
  refine sector_nonneg_form_of_cutoffs S u hu (fun x => ∑ i : Fin N, w ((x i).1 - z))
    (fun x => Finset.sum_nonneg fun i _ => hw _) (1 / 2) (D * (N : ℝ)) ?_
  intro k v
  let g (i : Fin N) (x : SectorConfig N) := w ((x i).1 - z) * ‖v x‖ ^ 2
  have eqn (x : SectorConfig N) : (∑ i : Fin N, w ((x i).1 - z)) * ‖v x‖ ^ 2 = ∑ i, g i x :=
    Finset.sum_mul ..
  have hi (i : Fin N) : Integrable (g i) μ := (htag N k u i z).1
  simp only [eqn]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hgrad : (sectorKin S v v).re = (∑ i, ∑ d, ‖sectorGradient S v i d‖ ^ 2) / 2 :=
    sectorKin_truncate_re S k u
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (htag N k u i z).2)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  change (∑ i, ∫ x, g i x ∂μ) ≤
    (∑ i, ∑ d, ‖sectorGradient S v i d‖ ^ 2) / 4 + (N : ℝ) * (D * ‖v‖ ^ 2) at hsum
  linarith only [hsum, hgrad]

variable {Λ : Lattice}

/-- **The short nuclear attraction of `N` electrons on the form domain.** For one smear, the
short nuclear form `∑ᵢ W(xᵢ)` of every `H¹` vector of any particle number is integrable and at
most half of its kinetic form plus a multiple of its mass. -/
private theorem nuclearShort_form_real (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) (N : ℕ)
    (η : NeutralSmear) {a₀ : ℝ} (hη : GreenSmear a₀ η.profile) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ u : SpaceSpinL2 (Λ.supercell l hl) N,
      sectorMemH1 (Λ.supercell l hl) u →
      Integrable (fun x => (∑ i : Fin N,
          shortNuclearPotential M hl (positiveShort (Λ.supercell l hl) η) (x i).1) * ‖u x‖ ^ 2)
        (fermionConfigMeasure (Λ.supercell l hl) N) ∧
      (∫ x, (∑ i : Fin N,
          shortNuclearPotential M hl (positiveShort (Λ.supercell l hl) η) (x i).1) * ‖u x‖ ^ 2
          ∂fermionConfigMeasure (Λ.supercell l hl) N) ≤
        (1 / 2 : ℝ) * (sectorKin (Λ.supercell l hl) u u).re + b * ‖u‖ ^ 2 := by
  classical
  obtain ⟨D, hD, htag⟩ := short_nuclear_tag_cutoffs M η hη newtonEnclosedMassLaw
  let S := Λ.supercell l hl
  let μ := fermionConfigMeasure S N
  let W := shortNuclearPotential M hl (positiveShort S η)
  have hW0 : ∀ θ, 0 ≤ W θ := (shortNuclearPotential_data M hl η hη).2
  refine ⟨D * (N : ℝ), by positivity, fun u hu => ?_⟩
  refine sector_nonneg_form_of_cutoffs S u hu (fun x => ∑ i : Fin N, W (x i).1)
    (fun x => Finset.sum_nonneg fun i _ => hW0 _) (1 / 2) (D * (N : ℝ)) ?_
  intro k v
  let g (i : Fin N) (x : SectorConfig N) := W (x i).1 * ‖v x‖ ^ 2
  have eqn (x : SectorConfig N) : (∑ i : Fin N, W (x i).1) * ‖v x‖ ^ 2 = ∑ i, g i x :=
    Finset.sum_mul ..
  have hi (i : Fin N) : Integrable (g i) μ := (htag l hl N k u i).1
  simp only [eqn]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hgrad : (sectorKin S v v).re = (∑ i, ∑ d, ‖sectorGradient S v i d‖ ^ 2) / 2 :=
    sectorKin_truncate_re S k u
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (htag l hl N k u i).2)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  change (∑ i, ∫ x, g i x ∂μ) ≤
    (∑ i, ∑ d, ‖sectorGradient S v i d‖ ^ 2) / 4 + (N : ℝ) * (D * ‖v‖ ^ 2) at hsum
  linarith only [hsum, hgrad]

/-! ### The tagged Coulomb energy and an almost everywhere representative of the kernel -/

/-- The split of `taggedCoulomb_split`, with the nuclear sums written with
`shortNuclearPotential`: tag-spectator terms, minus the tag-nucleus constant, plus spectator
pairs, minus the spectator-nucleus terms. -/
private theorem taggedCoulomb_split_short (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (z : Cell) (q : Fin (spectators M l) → Cell × Fin 2) :
    taggedCoulomb M l hl G z q =
      (∑ k : Fin (spectators M l), G ((q k).1 - z)) - shortNuclearPotential M hl G z +
        ((∑ k : Fin (spectators M l), ∑ m ∈ Finset.Iio k, G ((q k).1 - (q m).1)) -
          ∑ k : Fin (spectators M l), shortNuclearPotential M hl G (q k).1) := by
  rw [taggedCoulomb_split]
  rfl

/-- Two kernels that agree almost everywhere give tagged Coulomb energies that differ, for
almost every spectator configuration, by the difference of the tag-nucleus constants. The
receiver `z` is arbitrary. -/
private theorem taggedCoulomb_congr_ae (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G H : Cell → ℝ} (h : G =ᵐ[μcell] H) (z : Cell) :
    ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      taggedCoulomb M l hl G z q = taggedCoulomb M l hl H z q +
        (shortNuclearPotential M hl H z - shortNuclearPotential M hl G z) := by
  classical
  let _ := M.fintypeSite
  have h1 : ∀ k : Fin (spectators M l),
      ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
        G ((q k).1 - z) = H ((q k).1 - z) :=
    fun k => (qmp_eval_sub (Λ.supercell l hl) k z).ae_eq_comp h
  have h2 : ∀ (k : Fin (spectators M l)) (j : Fin 3 → Fin l) (a : M.Site),
      ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
        G ((q k).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a))) =
          H ((q k).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a))) :=
    fun k j a => (qmp_eval_sub (Λ.supercell l hl) k _).ae_eq_comp h
  have h3 : ∀ k m : Fin (spectators M l),
      ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
        m < k → G ((q k).1 - (q m).1) = H ((q k).1 - (q m).1) := by
    intro k m
    by_cases hkm : m < k
    · exact ((qmp_pair_diff (Λ.supercell l hl) k m hkm.ne).ae_eq_comp h).mono fun q hq _ => hq
    · exact ae_of_all _ fun _ h => (hkm h).elim
  filter_upwards [ae_all_iff.2 h1,
    ae_all_iff.2 fun k => ae_all_iff.2 fun j => ae_all_iff.2 (h2 k j),
    ae_all_iff.2 fun k => ae_all_iff.2 (h3 k)] with q e1 e2 e3
  have a1 : (∑ k : Fin (spectators M l), G ((q k).1 - z)) =
      ∑ k : Fin (spectators M l), H ((q k).1 - z) := Finset.sum_congr rfl fun k _ => e1 k
  have a2 : (∑ k : Fin (spectators M l), ∑ m ∈ Finset.Iio k, G ((q k).1 - (q m).1)) =
      ∑ k : Fin (spectators M l), ∑ m ∈ Finset.Iio k, H ((q k).1 - (q m).1) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m hm =>
      e3 k m (Finset.mem_Iio.mp hm)
  have a3 : (∑ k : Fin (spectators M l), shortNuclearPotential M hl G (q k).1) =
      ∑ k : Fin (spectators M l), shortNuclearPotential M hl H (q k).1 :=
    Finset.sum_congr rfl fun k _ => by
      unfold shortNuclearPotential
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        congrArg (M.charge a * ·) (e2 k j a)
  rw [taggedCoulomb_split_short, taggedCoulomb_split_short, a1, a2, a3]
  ring

/-- The tagged Coulomb energy of a kernel with a measurable almost everywhere representative is
almost everywhere strongly measurable in the spectators, for every receiver. -/
private theorem taggedCoulomb_aesm (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G H : Cell → ℝ} (hH : Measurable H) (h : G =ᵐ[μcell] H) (z : Cell) :
    AEStronglyMeasurable (taggedCoulomb M l hl G z)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
  have hm : Measurable (fun q : Fin (spectators M l) → Cell × Fin 2 =>
      taggedCoulomb M l hl H z q +
        (shortNuclearPotential M hl H z - shortNuclearPotential M hl G z)) :=
    ((coulomb_measurable_of M l hl hH).comp ((tagJoin (particles_succ M hl)).measurable.comp
      (measurable_const.prodMk measurable_id))).add_const _
  exact hm.aestronglyMeasurable.congr
    ((taggedCoulomb_congr_ae M l hl h z).mono fun q hq => hq.symm)

/-- For almost every spectator configuration the absolute tagged Coulomb energy is at most a
constant plus the three short sums: tag-spectator, spectator pairs and spectator-nucleus. The
constant depends on the receiver. -/
private theorem taggedCoulomb_abs_le_short_ae (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G K w : Cell → ℝ) (m κ : ℝ) (hw : ∀ θ, 0 ≤ w θ) (hK : ∀ θ, |K θ - m| ≤ κ)
    (hs : G =ᵐ[μcell] fun θ => K θ + w θ - m) (z : Cell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      |taggedCoulomb M l hl G z q| ≤ C +
        ((∑ k : Fin (spectators M l), w ((q k).1 - z)) +
          (∑ k : Fin (spectators M l), ∑ j ∈ Finset.Iio k, w ((q k).1 - (q j).1)) +
          ∑ k : Fin (spectators M l), shortNuclearPotential M hl w (q k).1) := by
  classical
  obtain ⟨C₁, hC₁, hK₁⟩ := coulomb_abs_le_of_bounded M l hl (fun θ => K θ - m) κ hK
  have hG' : (fun θ => K θ + w θ - m) = (fun θ => K θ - m) + w := by
    funext θ
    simp only [Pi.add_apply]
    ring
  rw [hG'] at hs
  have hWn : ∀ θ, 0 ≤ shortNuclearPotential M hl w θ := by
    intro θ
    let _ := M.fintypeSite
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (M.charge_pos a).le (hw _)
  refine ⟨C₁ + shortNuclearPotential M hl w z +
    |shortNuclearPotential M hl ((fun θ => K θ - m) + w) z - shortNuclearPotential M hl G z|,
    add_nonneg (add_nonneg hC₁ (hWn z)) (abs_nonneg _), ?_⟩
  filter_upwards [taggedCoulomb_congr_ae M l hl hs z] with q hq
  have e1 : taggedCoulomb M l hl ((fun θ => K θ - m) + w) z q =
      coulomb M l hl (fun θ => K θ - m) (tagJoin (particles_succ M hl) ((z, 0), q)) +
        taggedCoulomb M l hl w z q := coulomb_add M l hl _ _ _
  rw [hq, e1, taggedCoulomb_split_short M l hl w]
  have b1 := abs_le.1 (hK₁ (tagJoin (particles_succ M hl) ((z, 0), q)))
  have p1 : 0 ≤ ∑ k : Fin (spectators M l), w ((q k).1 - z) :=
    Finset.sum_nonneg fun k _ => hw _
  have p2 : 0 ≤ ∑ k : Fin (spectators M l), ∑ j ∈ Finset.Iio k, w ((q k).1 - (q j).1) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hw _
  have p3 : 0 ≤ ∑ k : Fin (spectators M l), shortNuclearPotential M hl w (q k).1 :=
    Finset.sum_nonneg fun k _ => hWn _
  have p4 := hWn z
  have p5 := abs_le.1 (le_refl
    |shortNuclearPotential M hl ((fun θ => K θ - m) + w) z - shortNuclearPotential M hl G z|)
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, p5.1, p5.2]

/-! ### The form bound on the spectator sector of a ground cell -/

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The short-range split of the Green function of a ground cell: almost everywhere it is
`K + w - m` with `K` continuous, `w = positiveShort` and `m` a constant. -/
private theorem GroundCell.green_short_split (E : GroundCell M l hl) :
    ∃ (η : NeutralSmear) (a₀ : ℝ) (K : Cell → ℝ) (m κ : ℝ), GreenSmear a₀ η.profile ∧
      Continuous K ∧ (∀ θ, |K θ - m| ≤ κ) ∧
      E.cell.green =ᵐ[μcell] fun θ => K θ + positiveShort (Λ.supercell l hl) η θ - m := by
  obtain ⟨δ, a, η, hη, hδ, sep, small, small'⟩ := physical_smear_geometry Λ (d := 1) one_pos
  obtain ⟨_, _, hdata⟩ := short_kernel_uniform_data Λ η hη hδ sep small small'
    newtonEnclosedMassLaw euclidean_newton_poisson
    (green_off_pole_of_weyl euclidean_harmonic_weyl euclidean_newton_poisson)
  obtain ⟨_, _, _, hs⟩ := hdata l hl E.cell.green E.cell.green_eq
  have hKc : Continuous (symmetricSmearPair (Λ.supercell l hl) E.cell.green η) :=
    symmetricSmearPair_continuous (Λ.supercell l hl) E.cell.green_eq η
  have hc : Continuous fun θ => |symmetricSmearPair (Λ.supercell l hl) E.cell.green η θ -
      shortKernelMass η.profile / (Λ.supercell l hl).vol| := (hKc.sub continuous_const).abs
  obtain ⟨θ₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  exact ⟨η, a, _, _, _, hη, hKc, fun θ => hmax (mem_univ θ), hs⟩

/-- **The tagged Coulomb potential is measurable in the spectators**, almost everywhere, for
every receiver `z`. -/
theorem GroundCell.taggedCoulomb_aestronglyMeasurable (E : GroundCell M l hl) (z : Cell) :
    AEStronglyMeasurable
      (fun q => coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), q)))
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
  obtain ⟨η, a₀, K, m, κ, hη, hKc, -, hs⟩ := E.green_short_split
  exact taggedCoulomb_aesm M l hl
    ((hKc.measurable.add (positiveShort_measurable _ η hη)).sub measurable_const) hs z

/-- **Form bound for the tagged Coulomb potential.** For every receiver `z` the absolute tagged
Coulomb potential `|U_z|`, `U_z q = coulomb (tagJoin ((z, 0), q))`, is form-bounded by the
kinetic form on the physical `H¹` form domain of the spectator sector: `|U_z| |u|²` is integrable
and `∫ |U_z| |u|² ≤ a · Re sectorKin(u, u) + b ‖u‖²`. The constants depend on the cell and on
`z`. -/
theorem GroundCell.taggedCoulomb_form_bound (E : GroundCell M l hl) (z : Cell) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ u : SpaceSpinL2 (Λ.supercell l hl) (spectators M l),
        sectorMemH1 (Λ.supercell l hl) u →
        Integrable (fun q =>
          |coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), q))| *
            ‖u q‖ ^ 2) (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) ∧
        (∫ q, |coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), q))| *
            ‖u q‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) ≤
          a * (sectorKin (Λ.supercell l hl) u u).re + b * ‖u‖ ^ 2 := by
  obtain ⟨η, a₀, K, m, κ, hη, -, hK, hs⟩ := E.green_short_split
  have hw : ∀ θ, 0 ≤ positiveShort (Λ.supercell l hl) η θ := fun _ => le_max_right _ _
  obtain ⟨C, hC, hae⟩ := taggedCoulomb_abs_le_short_ae M l hl E.cell.green K
    (positiveShort (Λ.supercell l hl) η) m κ hw hK hs z
  obtain ⟨b₁, hb₁, h₁⟩ := siteShort_form_real (Λ.supercell l hl) (spectators M l) η hη
  obtain ⟨b₂, hb₂, h₂⟩ := pairShort_form_real (Λ.supercell l hl) (spectators M l) η hη
  obtain ⟨b₃, hb₃, h₃⟩ := nuclearShort_form_real M hl (spectators M l) η hη
  refine ⟨1 / 2 + (spectators M l : ℝ) / 2 + 1 / 2, C + b₁ + b₂ + b₃, by positivity,
    by positivity, fun u hu => ?_⟩
  obtain ⟨i₁, e₁⟩ := h₁ z u hu
  obtain ⟨i₂, e₂⟩ := h₂ u hu
  obtain ⟨i₃, e₃⟩ := h₃ u hu
  have hρ : Integrable (fun q => ‖u q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := L2_integrable_norm_sq u
  have hmeas := E.taggedCoulomb_aestronglyMeasurable z
  have hdom := (hρ.const_mul C).add ((i₁.add i₂).add i₃)
  have hle : ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      |coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), q))| * ‖u q‖ ^ 2 ≤
        C * ‖u q‖ ^ 2 +
          ((∑ k : Fin (spectators M l), positiveShort (Λ.supercell l hl) η ((q k).1 - z)) *
              ‖u q‖ ^ 2 +
            (∑ k : Fin (spectators M l), ∑ j ∈ Finset.Iio k,
              positiveShort (Λ.supercell l hl) η ((q k).1 - (q j).1)) * ‖u q‖ ^ 2 +
            (∑ k : Fin (spectators M l), shortNuclearPotential M hl
              (positiveShort (Λ.supercell l hl) η) (q k).1) * ‖u q‖ ^ 2) := by
    filter_upwards [hae] with q hq
    have h := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖u q‖)
    refine h.trans_eq ?_
    ring
  have hint : Integrable (fun q =>
      |coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), q))| * ‖u q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
    refine hdom.mono' (hmeas.norm.mul ((Lp.aestronglyMeasurable u).norm.pow 2))
      (hle.mono fun q hq => ?_)
    rwa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  refine ⟨hint, (integral_mono_ae hint hdom hle).trans ?_⟩
  rw [integral_add' (hρ.const_mul C) ((i₁.add i₂).add i₃), integral_add' (i₁.add i₂) i₃,
    integral_add' i₁ i₂, integral_const_mul, L2_integral_norm_sq]
  linarith [e₁, e₂, e₃]

/-- On the `H¹` form domain of the spectator sector the tagged Coulomb integrand `U_z |u|²` is
integrable, for every receiver `z`. -/
theorem GroundCell.integrable_taggedCoulomb_of_memH1 (E : GroundCell M l hl) (z : Cell)
    {u : SpaceSpinL2 (Λ.supercell l hl) (spectators M l)}
    (hu : sectorMemH1 (Λ.supercell l hl) u) :
    Integrable (fun q =>
      coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), q)) * ‖u q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
  obtain ⟨a, b, -, -, hab⟩ := E.taggedCoulomb_form_bound z
  exact integrable_V_of_absV _ (E.taggedCoulomb_aestronglyMeasurable z) (hab u hu).1

end ThermalCrystals.Ground
