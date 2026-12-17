import ThermalCrystals.Ground.TransportRadialLaw
import ThermalCrystals.Ground.TransportNuclearPotential

/-!
# The radial nuclear average (S3b.6g, h)

Main statements:

* `radial_nuclear_average` (S3b.6g, (C8)–(C9) exact): at a point `x` whose projection is not a
  nucleus, the average over the coefficient law of the canonical nuclear potential at
  `x + s Z_a(x)` (`s > 0`) is the potential at `x`, minus the periodized short kernel of
  `ν_s = smearScale s (radialLaw ζ)` summed over the nuclei, plus `ρ_ion · pointShortMass(ν_s)`.
* `radial_nuclear_increment` (S3b.6h, (C9)): for the reference map at amplitude `t > 0`, the
  averaged increment `E_a[V(x) - V(T_a x)]` is at most the periodized contact kernel summed over
  the nuclei minus the volume term `ρ_ion (2π/3) m₂(ν) (t χ_D(x))²`; the averaged function is
  integrable.

Auxiliary statements: `radialAverage_integral_lead` (the coefficient average of `F(x + s Z_a(x))`
is the `ν_s`-average of `F(x - ·)`, with integrability), `radialAverage_smearPotential` (the
`η`-average of a representative over the lifts is the smear potential),
`radialAverage_nuclear` (the `ν_s`-average of the nuclear potential, nucleus by nucleus) and
`radialAverage_integrable` (integrability of the averaged potential).

Route. `lead_law` (through `integral_lead_coeffMeasure`) turns the coefficient average into
`∫ ν(z) V(x + s z) dz`; the substitution `y = -s z` (`integral_comp_smul`, `ν` even) gives
`∫ ν_s(y) V(x - y) dy`. The potential is a finite sum over the nuclei; for each nucleus `R`,
`greenPeriodize_pairing` (with `g(θ) = Ĝ(θ_R - θ)`, integrable on the cell, so its lift is locally
integrable) and `Ĝ.ae_eq` give `smearPotential S G ν_s (θ - R)`, and `green_smear`
(`smearScale_radialLaw_greenSmear`) evaluates it. For S3b.6h put `s = t χ_D(x) ∈ [0, t]`; for
`s = 0` the increment is `0` and the right side is nonnegative (positive charges, nonnegative
kernel); for `s > 0` compare the periodized kernels termwise (`smearKernel_le_contactKernel`, the
sums are finite: `greenPeriodize_eventually_eq_sum`) and evaluate the Ewald term with
`pointShortMass_greenSmear` and `smearScale_greenSmear`.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

/-! ## Torus facts -/

/-- Reflection about a point preserves the cell measure. -/
private theorem radialAverage_sub_left_mp (q : Cell) :
    MeasurePreserving (fun θ : Cell => q - θ) μcell μcell := by
  have h1 : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  have h2 : μcell.IsNegInvariant :=
    ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
      (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
        (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  exact Measure.measurePreserving_sub_left μcell q

/-- A local representative is measurable: it is continuous off one point. -/
theorem radialAverage_measurable_value {S : Lattice} {G : Cell → ℝ}
    (Ĝ : GreenLocalRepresentative S G) : Measurable Ĝ.value :=
  measurable_of_continuousOn_compl_singleton 0 Ĝ.continuous

/-- The projection of the origin is the origin. -/
private theorem radialAverage_cellPoint_zero (S : Lattice) : cellPoint S 0 = 0 := by
  have h := cellPoint_add S 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

/-- Lattice vectors project to the origin. -/
private theorem radialAverage_cellPoint_latticeVector (S : Lattice) (m : Fin 3 → ℤ) :
    cellPoint S (greenLatticeVector S m) = 0 := by
  change toCell (toCoord S (fromCoord S fun i => (m i : ℝ))) = 0
  rw [toCoord_fromCoord]
  funext i
  change ((m i : ℝ) : UnitAddCircle) = 0
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m i, by simp⟩

/-! ## One nucleus: the smear potential -/

/-- **The `η`-average of a representative over the lifts is the smear potential.** For a
periodic Green function `G`, any local representative `Ĝ`, a smooth radial smear `η` and every
`θ`, the function `y ↦ η(y) Ĝ(θ - [y])` (`[y] = cellPoint S y`) is integrable and its integral is
`smearPotential S G η θ`. -/
theorem radialAverage_smearPotential {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (Ĝ : GreenLocalRepresentative S G) {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η)
    (θ : Cell) :
    Integrable (fun y => η y * Ĝ.value (θ - cellPoint S y)) (volume : Measure Phys) ∧
      ∫ y, η y * Ĝ.value (θ - cellPoint S y) ∂(volume : Measure Phys) =
        smearPotential S G η θ := by
  set g : Cell → ℝ := fun ζ => Ĝ.value (θ - ζ) with hg_def
  have hmp := radialAverage_sub_left_mp θ
  have hGint : Integrable Ĝ.value μcell := hG.1.congr Ĝ.ae_eq.symm
  have hgμ : Integrable g μcell := hmp.integrable_comp_of_integrable hGint
  have hgc : Integrable g (ENNReal.ofReal S.vol • μcell) := hgμ.smul_measure ENNReal.ofReal_ne_top
  have hloc : LocallyIntegrable (S.lift g) volume := locallyIntegrable_lift_of_cell S hgc
  have hint : Integrable (fun y => η y • S.lift g y) volume :=
    hloc.integrable_smul_left_of_hasCompactSupport hη.smooth.continuous hη.hasCompactSupport'
  have hpair := greenPeriodize_pairing S hη.hasCompactSupport' hint
  refine ⟨hint, ?_⟩
  change ∫ y, η y • S.lift g y = _
  rw [← hpair, smearPotential, greenPhysicalConvolution]
  have hae : (fun ζ => Ĝ.value (θ - ζ)) =ᵐ[μcell] fun ζ => G (θ - ζ) :=
    hmp.quasiMeasurePreserving.ae_eq_comp Ĝ.ae_eq
  refine integral_congr_ae ((Measure.ae_smul_measure hae _).mono fun ζ hζ => ?_)
  change greenPeriodize S η ζ * Ĝ.value (θ - ζ) = G (θ - ζ) * greenPeriodize S η ζ
  rw [show Ĝ.value (θ - ζ) = G (θ - ζ) from hζ, mul_comm]

/-! ## The coefficient average as a `ν_s`-average -/

/-- **Change of variables for the coefficient average.** For `s > 0` and a measurable `F` with
`y ↦ ν_s(y) F(x - y)` integrable, the function `a ↦ F(x + s Z_a(x))` is integrable for the
coefficient law and its average is `∫ ν_s(y) F(x - y) dy`. -/
theorem radialAverage_integral_lead {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) (c : Phys) (ℓ : ℝ)
    (x : Phys) {s : ℝ} (hs : 0 < s) {F : Phys → ℝ} (hF : Measurable F)
    (hFi : Integrable (fun y => smearScale s (radialLaw ζ) y * F (x - y))
      (volume : Measure Phys)) :
    Integrable (fun a => F (x + s • lead c ℓ a x)) (coeffMeasure ζ) ∧
      ∫ a, F (x + s • lead c ℓ a x) ∂coeffMeasure ζ =
        ∫ y, smearScale s (radialLaw ζ) y * F (x - y) ∂(volume : Measure Phys) := by
  set Φ : Phys → ℝ := fun y => smearScale s (radialLaw ζ) y * F (x - y) with hΦ_def
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs.ne'
  have hpt : ∀ z : Phys, radialLaw ζ z * F (x + s • z) = s ^ 3 * Φ ((-s) • z) := by
    intro z
    have h1 : s⁻¹ • ((-s) • z) = -z := by
      rw [smul_smul, inv_mul_eq_div, neg_div, div_self hs.ne', neg_one_smul]
    have h2 : radialLaw ζ (-z) = radialLaw ζ z := radialLaw_radial hζ _ _ (norm_neg z)
    have h3 : x - (-s) • z = x + s • z := by rw [neg_smul, sub_neg_eq_add]
    simp only [hΦ_def, smearScale, h1, h2, h3]
    field_simp
  have hνF : Integrable (fun z => radialLaw ζ z * F (x + s • z)) := by
    have h := (hFi.comp_smul (neg_ne_zero.mpr hs.ne')).const_mul (s ^ 3)
    exact h.congr (ae_of_all _ fun z => (hpt z).symm)
  have hmeas : Measurable fun z : Phys => F (x + s • z) :=
    hF.comp (measurable_const.add (measurable_id.const_smul s))
  have hL : Measurable fun a : Coeff => lead c ℓ a x := (leadL c ℓ x).continuous.measurable
  constructor
  · have hwd : Integrable (fun z => F (x + s • z))
        (volume.withDensity fun z => ENNReal.ofReal (radialLaw ζ z)) := by
      rw [integrable_withDensity_iff_integrable_smul'
        (radialLaw_contDiff hζ).continuous.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine hνF.congr (ae_of_all _ fun z => ?_)
      simp only [ENNReal.toReal_ofReal (radialLaw_nonneg hζ z), smul_eq_mul]
    rw [← lead_law ζ hζ c ℓ x] at hwd
    exact (integrable_map_measure hwd.aestronglyMeasurable hL.aemeasurable).mp hwd
  · rw [integral_lead_coeffMeasure ζ hζ c ℓ x hmeas.aestronglyMeasurable]
    simp only [smul_eq_mul]
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
      Measure.integral_comp_smul volume Φ (-s), finrank_euclideanSpace_fin, smul_eq_mul,
      ← mul_assoc]
    have h4 : s ^ 3 * |((-s) ^ 3)⁻¹| = 1 := by
      rw [abs_inv, abs_pow, abs_neg, abs_of_pos hs, mul_inv_cancel₀ hs3]
    rw [h4, one_mul]

/-! ## The nuclear potential averaged over a smear -/

section Nuclear

variable {Λ : Lattice}

attribute [local instance] NeutralMotif.fintypeSite

/-- The nuclear potential is measurable. -/
private theorem radialAverage_measurable_nuclear (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {S : Lattice} {G : Cell → ℝ} (Ĝ : GreenLocalRepresentative S G) :
    Measurable fun y : Phys => nuclearPotential M l hl Ĝ.value (cellPoint S y) := by
  have hv := radialAverage_measurable_value Ĝ
  unfold nuclearPotential
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun σ _ => ?_
  have hm : Measurable fun y : Phys => cellPoint S y - nucleusCell M l hl j σ :=
    (continuous_sub_right _).measurable.comp (measurable_cellPoint S)
  exact measurable_const.mul (hv.comp hm)

/-- **The `η`-average of the nuclear potential, nucleus by nucleus.** For a smooth radial smear
`η` and any point `x`, the function `y ↦ η(y) V([x - y])` (`V` the nuclear potential of the
representative) is integrable and its integral is the charge-weighted sum over the nuclei `R` of
the smear potentials `smearPotential S G η ([x] - R)`. -/
theorem radialAverage_nuclear (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}
    (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) {b : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear b η) (x : Phys) :
    Integrable (fun y => η y *
        nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) (x - y)))
        (volume : Measure Phys) ∧
      ∫ y, η y * nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) (x - y))
          ∂(volume : Measure Phys) =
        ∑ j : Fin 3 → Fin l, ∑ σ : M.Site, M.charge σ *
          smearPotential (Λ.supercell l hl) G η
            (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ) := by
  have hexp : ∀ y, η y * nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) (x - y)) =
      ∑ j : Fin 3 → Fin l, ∑ σ : M.Site, M.charge σ *
        (η y * Ĝ.value ((cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ) -
          cellPoint (Λ.supercell l hl) y)) := by
    intro y
    unfold nuclearPotential
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h := cellPoint_add (Λ.supercell l hl) (x - y) y
    rw [sub_add_cancel] at h
    have hsub : cellPoint (Λ.supercell l hl) (x - y) - nucleusCell M l hl j σ =
        (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ) -
          cellPoint (Λ.supercell l hl) y := by
      rw [h]
      abel
    rw [hsub]
    ring
  have hterm := fun j σ =>
    radialAverage_smearPotential hG Ĝ hη (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ)
  have hint : ∀ j σ, Integrable (fun y => M.charge σ *
      (η y * Ĝ.value ((cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ) -
        cellPoint (Λ.supercell l hl) y))) :=
    fun j σ => (hterm j σ).1.const_mul _
  refine ⟨?_, ?_⟩
  · have h := integrable_finsetSum (Finset.univ : Finset (Fin 3 → Fin l)) fun j _ =>
      integrable_finsetSum (Finset.univ : Finset M.Site) fun σ _ => hint j σ
    exact h.congr (ae_of_all _ fun y => (hexp y).symm)
  · simp only [hexp]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun σ _ => hint j σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun σ _ => hint j σ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, (hterm j σ).2]

/-- **Integrability of the averaged potential.** For `s > 0`, the canonical nuclear potential at
`x + s Z_a(x)` is integrable for the coefficient law. -/
theorem radialAverage_integrable (M : NeutralMotif Λ) {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ)
    (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Phys) (ℓ : ℝ) (x : Phys) {s : ℝ}
    (hs : 0 < s) :
    Integrable (fun a => nuclearPotential M l hl Ĝ.value
      (cellPoint (Λ.supercell l hl) (x + s • lead c ℓ a x))) (coeffMeasure ζ) :=
  (radialAverage_integral_lead hζ c ℓ x hs (radialAverage_measurable_nuclear M l hl Ĝ)
    (radialAverage_nuclear M l hl hG Ĝ (smearScale_radialLaw_greenSmear hζ hs) x).1).1

/-- **S3b.6g, (C8)–(C9) exact form.** At a point `x` whose projection is not a nucleus, the
average over the coefficient law of the canonical nuclear potential at `x + s Z_a(x)` (`s > 0`)
is the potential at `x`, minus the periodized short kernel of `ν_s` summed over the nuclei, plus
the Ewald background `ρ_ion · pointShortMass(ν_s)`. -/
theorem radial_nuclear_average {Λ : Lattice} (M : NeutralMotif Λ) (ζ : Coeff → ℝ)
    (hζ : CoeffSmear ζ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ)
    (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Phys) (ℓ s : ℝ) (x : Phys)
    (hs : 0 < s) (hx : ∀ j σ, cellPoint (Λ.supercell l hl) x ≠ nucleusCell M l hl j σ) :
    letI := M.fintypeSite
    ∫ a, nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) (x + s • lead c ℓ a x))
        ∂coeffMeasure ζ =
      nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) x) -
        (∑ j : Fin 3 → Fin l, ∑ σ : M.Site, M.charge σ *
          greenPeriodize (Λ.supercell l hl) (smearKernel (smearScale s (radialLaw ζ)))
            (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ)) +
        supercellCharge M l * pointShortMass (smearScale s (radialLaw ζ)) /
          (Λ.supercell l hl).vol := by
  have hη : GreenSmear s (smearScale s (radialLaw ζ)) := smearScale_radialLaw_greenSmear hζ hs
  have hnuc := radialAverage_nuclear M l hl hG Ĝ hη x
  rw [(radialAverage_integral_lead hζ c ℓ x hs (radialAverage_measurable_nuclear M l hl Ĝ)
    hnuc.1).2, hnuc.2]
  have hS : ∀ j σ, smearPotential (Λ.supercell l hl) G (smearScale s (radialLaw ζ))
      (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ) =
      Ĝ.value (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ) -
        greenPeriodize (Λ.supercell l hl) (smearKernel (smearScale s (radialLaw ζ)))
          (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ) +
        pointShortMass (smearScale s (radialLaw ζ)) / (Λ.supercell l hl).vol :=
    fun j σ => green_smear _ G hG Ĝ s _ hη _ (sub_ne_zero.mpr (hx j σ))
  simp only [hS, nuclearPotential, supercellCharge, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div, mul_div_assoc]

/-! ## S3b.6h: the averaged increment of the reference map -/

/-- **Monotonicity of the periodized kernels.** For a smooth radial smear of radius `b ≤ t` and
`θ ≠ 0`, the periodized short kernel is at most the periodized contact kernel. Both are finite
sums over the same lattice translates. -/
private theorem radialAverage_periodize_le (S : Lattice) {b t : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear b η) (hbt : b ≤ t) {θ : Cell} (hθ : θ ≠ 0) :
    greenPeriodize S (smearKernel η) θ ≤ greenPeriodize S (contactKernel t) θ := by
  have ht : 0 < t := hη.radius_pos.trans_le hbt
  obtain ⟨x₀, rfl⟩ : ∃ x₀, greenProjection S x₀ = θ :=
    ⟨chartPoint S 0 θ, cellPoint_chartPoint S 0 θ⟩
  obtain ⟨F, hF, -⟩ := greenPeriodize_eventually_eq_sum S (K := contactKernel t) (b := t)
    (fun w hw => contactKernel_eq_zero ht hw) x₀
  have hne : ∀ m, x₀ + greenLatticeVector S m ≠ 0 := by
    intro m h
    apply hθ
    have h1 := cellPoint_add S x₀ (greenLatticeVector S m)
    rw [h, radialAverage_cellPoint_zero, radialAverage_cellPoint_latticeVector, add_zero] at h1
    exact h1.symm
  have hg0 : ∀ m ∉ F, contactKernel t (x₀ + greenLatticeVector S m) = 0 :=
    fun m hm => hF m hm _ (mem_ball_self one_pos)
  have hk := fun m => smearKernel_le_contactKernel b η hη t hbt _ (hne m)
  have hf0 : ∀ m ∉ F, smearKernel η (x₀ + greenLatticeVector S m) = 0 := fun m hm =>
    le_antisymm ((hk m).2.trans (hg0 m hm).le) (hk m).1
  rw [greenPeriodize_greenProjection, greenPeriodize_greenProjection, tsum_eq_sum hf0,
    tsum_eq_sum hg0]
  exact Finset.sum_le_sum fun m _ => (hk m).2

/-- **S3b.6h, (C9) in the form the assembly uses.** For the reference map at amplitude `t > 0`
and a point `x` whose projection is not a nucleus: the canonical nuclear potential at `T_a(x)` is
integrable for the coefficient law, and the averaged increment `E_a[V(x) - V(T_a x)]` is at most
the periodized contact kernel summed over the nuclei minus the volume term
`ρ_ion (2π/3) m₂(ν) (t χ_D(x))²`. -/
theorem radial_nuclear_increment {Λ : Lattice} (M : NeutralMotif Λ) (ζ : Coeff → ℝ)
    (hζ : CoeffSmear ζ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ)
    (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Phys) (D ℓ t : ℝ) (x : Phys)
    (ht : 0 < t) (hx : ∀ j σ, cellPoint (Λ.supercell l hl) x ≠ nucleusCell M l hl j σ) :
    letI := M.fintypeSite
    Integrable (fun a => nuclearPotential M l hl Ĝ.value
      (cellPoint (Λ.supercell l hl) (referenceMap c D ℓ t a x))) (coeffMeasure ζ) ∧
    ∫ a, (nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) x) -
        nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) (referenceMap c D ℓ t a x)))
        ∂coeffMeasure ζ ≤
      (∑ j : Fin 3 → Fin l, ∑ σ : M.Site, M.charge σ *
        greenPeriodize (Λ.supercell l hl) (contactKernel t)
          (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ)) -
        supercellCharge M l / (Λ.supercell l hl).vol * (2 * Real.pi / 3) *
          smearSecondMoment (radialLaw ζ) * (t * cutoffAt c D x) ^ 2 := by
  have hP : IsProbabilityMeasure (coeffMeasure ζ) := coeffMeasure_isProbability hζ
  have hK0 : 0 ≤ ∑ j : Fin 3 → Fin l, ∑ σ : M.Site, M.charge σ *
      greenPeriodize (Λ.supercell l hl) (contactKernel t)
        (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun σ _ =>
      mul_nonneg (M.charge_pos σ).le (tsum_nonneg fun _ => contactKernel_nonneg t _)
  simp only [referenceMap]
  rcases (mul_nonneg ht.le (cutoffAt_nonneg c D x)).eq_or_lt with hs | hs
  · rw [← hs]
    simp only [zero_smul, add_zero, sub_self, integral_zero]
    refine ⟨integrable_const _, ?_⟩
    simpa using hK0
  · have hst : t * cutoffAt c D x ≤ t := mul_le_of_le_one_right ht.le (cutoffAt_le_one c D x)
    have hint := radialAverage_integrable M hζ l hl hG Ĝ c ℓ x hs
    refine ⟨hint, ?_⟩
    rw [integral_sub (integrable_const _) hint,
      radial_nuclear_average M ζ hζ l hl G hG Ĝ c ℓ _ x hs hx]
    have hη := smearScale_radialLaw_greenSmear hζ hs
    rw [pointShortMass_greenSmear _ _ hη,
      (smearScale_greenSmear 1 (radialLaw ζ) (radialLaw_greenSmear ζ hζ) _ hs).2]
    have hcmp : ∑ j : Fin 3 → Fin l, ∑ σ : M.Site, M.charge σ *
        greenPeriodize (Λ.supercell l hl) (smearKernel (smearScale (t * cutoffAt c D x)
          (radialLaw ζ))) (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ) ≤
        ∑ j : Fin 3 → Fin l, ∑ σ : M.Site, M.charge σ *
          greenPeriodize (Λ.supercell l hl) (contactKernel t)
            (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j σ) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ =>
        mul_le_mul_of_nonneg_left (radialAverage_periodize_le _ hη hst
          (sub_ne_zero.mpr (hx j σ))) (M.charge_pos σ).le
    have hc : ∫ _a, nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) x)
        ∂coeffMeasure ζ = nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) x) := by
      simp
    rw [hc]
    have hring : supercellCharge M l * (2 * Real.pi / 3 *
        ((t * cutoffAt c D x) ^ 2 * smearSecondMoment (radialLaw ζ))) /
          (Λ.supercell l hl).vol =
        supercellCharge M l / (Λ.supercell l hl).vol * (2 * Real.pi / 3) *
          smearSecondMoment (radialLaw ζ) * (t * cutoffAt c D x) ^ 2 := by
      ring
    linarith

end Nuclear

end Transport

end ThermalCrystals.Ground
