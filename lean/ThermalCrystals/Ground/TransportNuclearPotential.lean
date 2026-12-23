module

public import ThermalCrystals.Ground.ChartCentre
public import ThermalCrystals.Ground.TransportChart
public import ThermalCrystals.Ground.GreenRepSmear
public import ThermalCrystals.ForceBalanceBareNuclearFold

/-!
# The nuclear potential of the supercell, its primitive form and its regular part

* `nuclearPotential M l hl G θ = Σ_R Z_R G(θ - R)` on the supercell torus and `supercellCharge`
  is the total nuclear charge.
* `nuclearPotential_primitive`: with canonical representatives, the supercell potential
  at `reducePosition S x` equals the primitive potential
  `nuclear Λ M Ĝ₁.value (reducePosition Λ x)` at every `x` that is not a crystal nucleus. By their
  Fourier coefficients the two are equal almost everywhere on the supercell torus, and both are
  continuous off the nuclei.
* The regular part. For a `C¹` cutoff `χ` equal to `1` on a ball about the origin and of bounded
  support, `nuclearRegular M g χ X = V₁(X) - Σ_R Z_R χ(X - R)/|X - R|`
  (`nuclearCutoffSum`, kernel `cutoffCoulomb χ u = χ(u)/|u|`).
  `nuclearPotential_regular_decomposition`: off the nuclei it is a `C¹` lattice-periodic function;
  `nuclearPotential_regular_bounded`: it is bounded off the nuclei;
  `nuclearPotential_regular_bounded_uniform`: the bound depends only on the lattice, the motif
  and the cutoff;
  `nuclearPotential_eq_regular_add`: the supercell potential is the regular part plus the cut-off
  Coulomb sum.
* `exists_nuclearCutoff`: a smooth cutoff exists at every radius.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting


namespace Transport

variable {Λ : Lattice}

/-! ## Definitions -/

/-- The nuclear potential `V(θ) = Σ_R Z_R G(θ - R)` of the supercell for a kernel `G`. With the
canonical representative `Ĝ.value` it is defined at every point that is not a nucleus. The
attraction of an electron at `θ` is `-V(θ)`. -/
def nuclearPotential (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ) (θ : Cell) : ℝ :=
  letI := M.fintypeSite
  ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * G (θ - nucleusCell M l hl j s)

/-- The total nuclear charge of the supercell. Divided by the supercell volume it is `ρ_ion`. -/
def supercellCharge (M : NeutralMotif Λ) (l : ℕ) : ℝ :=
  letI := M.fintypeSite
  ∑ _j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s

/-! ## The supercell potential is the primitive one -/

/-- A periodic Green equation passes to every almost-everywhere equal function. -/
private theorem isPeriodicGreen_congr_ae {S : Lattice} {G H : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (h : H =ᵐ[μcell] G) : IsPeriodicGreen S H := by
  refine ⟨hG.1.congr h.symm, (integral_congr_ae h).trans hG.2.1, fun φ g hg => ?_⟩
  rw [← hG.2.2 φ g hg]
  refine integral_congr_ae ?_
  filter_upwards [h] with θ hθ
  rw [hθ]

/-- Folding the supercell projection by the size gives the primitive projection. -/
private theorem nsmul_reducePosition_supercell (l : ℕ) (hl : 1 ≤ l) (y : Phys) :
    l • reducePosition (Λ.supercell l hl) y = reducePosition Λ y := by
  have h := toCoord_supercell_fromCoord Λ l hl (toCoord (Λ.supercell l hl) y)
  rw [fromCoord_toCoord] at h
  change l • toCell (toCoord (Λ.supercell l hl) y) = toCell (toCoord Λ y)
  rw [fold_toCell, h]

/-- A point that is not a crystal nucleus does not project onto the primitive position of a
motif site. -/
private theorem reducePosition_sub_site_ne_zero (M : NeutralMotif Λ) {x : Phys}
    (hx : ∀ p, crystalNucleus M p ≠ x) (s : M.Site) :
    reducePosition Λ x - toCell (toCoord Λ (M.site s)) ≠ 0 := by
  intro h
  have h' : greenProjection Λ (x - M.site s) = 0 := by
    rw [greenProjection_sub]
    exact h
  obtain ⟨n, hn⟩ := (greenProjection_eq_zero_iff Λ _).mp h'
  apply hx ⟨s, n⟩
  change M.site s + fromCoord Λ (fun i => (n i : ℝ)) = x
  rw [show fromCoord Λ (fun i => (n i : ℝ)) = greenLatticeVector Λ n from rfl, hn]
  abel

/-- The supercell potential with a canonical representative is continuous off the nuclei. -/
private theorem nuclearPotential_continuousOn (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) :
    ContinuousOn (nuclearPotential M l hl Ĝ.value)
      {θ | ∀ j s, θ - nucleusCell M l hl j s ≠ 0} := by
  let := M.fintypeSite
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun s _ => ?_
  refine continuousOn_const.mul (Ĝ.continuous.comp (continuous_id.sub continuous_const).continuousOn
    fun θ hθ => ?_)
  exact hθ j s

/-- The primitive potential of the folded point is continuous off the folded nuclei. -/
private theorem nuclear_fold_continuousOn (M : NeutralMotif Λ) (l : ℕ) {G₁ : Cell → ℝ}
    (Ĝ₁ : GreenLocalRepresentative Λ G₁) :
    ContinuousOn (fun θ : Cell => nuclear Λ M Ĝ₁.value (l • θ))
      {θ | ∀ s : M.Site, l • θ - toCell (toCoord Λ (M.site s)) ≠ 0} := by
  let := M.fintypeSite
  unfold nuclear
  refine continuousOn_finsetSum _ fun s _ => ?_
  refine continuousOn_const.mul (Ĝ₁.continuous.comp
    ((continuous_const_smul l).sub continuous_const).continuousOn fun θ hθ => ?_)
  exact hθ s

private theorem isOpen_offNuclei (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    IsOpen ({θ | ∀ j s, θ - nucleusCell M l hl j s ≠ 0} ∩
      {θ : Cell | ∀ s : M.Site, l • θ - toCell (toCoord Λ (M.site s)) ≠ 0}) := by
  let := M.fintypeSite
  refine IsOpen.inter ?_ ?_
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun s =>
      isOpen_ne_fun (continuous_id.sub continuous_const) continuous_const
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun s =>
      isOpen_ne_fun ((continuous_const_smul l).sub continuous_const) continuous_const

/-- **The supercell nuclear potential is the primitive one.** With canonical
representatives, the nuclear potential of the supercell at the projection of `x` equals the
primitive nuclear potential at the primitive projection of `x`, for every `x` that is not a
crystal nucleus. The two sides agree almost everywhere on the supercell torus
(`bare_nuclear_fold`: the sum of the supercell Green function over the `l³` primitive translates
has the Fourier coefficients of the primitive one), and both are continuous off the nuclei. -/
theorem nuclearPotential_primitive {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G G₁ : Cell → ℝ) (hG : IsPeriodicGreen (Λ.supercell l hl) G) (hG₁ : IsPeriodicGreen Λ G₁)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (Ĝ₁ : GreenLocalRepresentative Λ G₁)
    (x : Phys) (hx : ∀ p, crystalNucleus M p ≠ x) :
    nuclearPotential M l hl Ĝ.value (reducePosition (Λ.supercell l hl) x) =
      nuclear Λ M Ĝ₁.value (reducePosition Λ x) := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  have hfold := bare_nuclear_fold M hl (isPeriodicGreen_congr_ae hG Ĝ.ae_eq)
    (isPeriodicGreen_congr_ae hG₁ Ĝ₁.ae_eq)
  have hU := isOpen_offNuclei M l hl
  have heq := μcell.eqOn_open_of_ae_eq (ae_restrict_of_ae hfold) hU
    ((nuclearPotential_continuousOn M l hl Ĝ).mono inter_subset_left)
    ((nuclear_fold_continuousOn M l Ĝ₁).mono inter_subset_right)
  have hmem : reducePosition (Λ.supercell l hl) x ∈
      {θ | ∀ j s, θ - nucleusCell M l hl j s ≠ 0} ∩
        {θ : Cell | ∀ s : M.Site, l • θ - toCell (toCoord Λ (M.site s)) ≠ 0} := by
    refine ⟨fun j s => greenProjection_sub_nucleusCell_ne_zero M l hl hx j s, fun s => ?_⟩
    rw [nsmul_reducePosition_supercell]
    exact reducePosition_sub_site_ne_zero M hx s
  have h : nuclearPotential M l hl Ĝ.value (reducePosition (Λ.supercell l hl) x) =
      nuclear Λ M Ĝ₁.value (l • reducePosition (Λ.supercell l hl) x) := heq hmem
  rw [nsmul_reducePosition_supercell] at h
  exact h

/-! ## The regular part of the primitive nuclear potential -/

/-- The cut-off Coulomb kernel `χ(u)/|u|`. Its value at the origin is `0`. -/
def cutoffCoulomb (χ : Phys → ℝ) (u : Phys) : ℝ := χ u * ‖u‖⁻¹

/-- The cut-off Coulomb sum `Σ_R Z_R χ(X - R)/|X - R|` over the crystal nuclei `R`, site by site.
For a cutoff of bounded support only finitely many terms are nonzero. -/
def nuclearCutoffSum (M : NeutralMotif Λ) (χ : Phys → ℝ) (X : Phys) : ℝ :=
  letI := M.fintypeSite
  ∑ s : M.Site, M.charge s * ∑' n : Fin 3 → ℤ, cutoffCoulomb χ (X - crystalNucleus M ⟨s, n⟩)

/-- The regular part `W = V₁ - Σ_R Z_R χ(· - R)/|· - R|` of the primitive nuclear potential
`V₁(X) = nuclear Λ M g (reducePosition Λ X)` for a kernel `g` and a cutoff `χ`. -/
def nuclearRegular (M : NeutralMotif Λ) (g : Cell → ℝ) (χ : Phys → ℝ) (X : Phys) : ℝ :=
  nuclear Λ M g (reducePosition Λ X) - nuclearCutoffSum M χ X

/-- The exact decomposition `V₁ = W + Σ_R Z_R χ(· - R)/|· - R|` (definition of `W`). -/
theorem nuclear_eq_nuclearRegular_add (M : NeutralMotif Λ) (g : Cell → ℝ) (χ : Phys → ℝ)
    (X : Phys) :
    nuclear Λ M g (reducePosition Λ X) = nuclearRegular M g χ X + nuclearCutoffSum M χ X := by
  rw [nuclearRegular, sub_add_cancel]

open Classical in
/-- The regular part of a primitive Green representative: the representative minus the
periodized cut-off pole, with the value `h(0) - Σ_{n ≠ 0} χ(n)/|n|` at the pole. -/
private def greenRegular {G : Cell → ℝ} (Ĝ : GreenLocalRepresentative Λ G) (χ : Phys → ℝ)
    (θ : Cell) : ℝ :=
  (if θ = 0 then Ĝ.harmonicPart 0 else Ĝ.value θ) - greenPeriodize Λ (cutoffCoulomb χ) θ

section Regular

variable {χ : Phys → ℝ} {ε b : ℝ}

private theorem cutoffCoulomb_zero (χ : Phys → ℝ) : cutoffCoulomb χ 0 = 0 := by
  simp [cutoffCoulomb]

private theorem cutoffCoulomb_eq_zero (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0) {w : Phys} (hw : b ≤ ‖w‖) :
    cutoffCoulomb χ w = 0 := by
  simp [cutoffCoulomb, hχb w hw]

private theorem cutoffCoulomb_contDiffAt (hχ : ContDiff ℝ 1 χ) {w : Phys} (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (cutoffCoulomb χ) w :=
  hχ.contDiffAt.mul ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.mpr hw))

private theorem greenLatticeVector_ne_zero {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    greenLatticeVector Λ n ≠ 0 := by
  intro h
  have h1 := (greenInjectivityRadius_spec Λ).2.2 n hn
  have h2 := (greenInjectivityRadius_spec Λ).1
  rw [h, norm_zero] at h1
  linarith

/-- Off the lattice, the lifted regular part is `C¹`: there the representative is smooth and the
periodized cut-off pole is a finite sum of translates of a kernel that is `C¹` off the origin. -/
private theorem greenRegular_contDiffAt_off {G : Cell → ℝ} (Ĝ : GreenLocalRepresentative Λ G)
    (hχ : ContDiff ℝ 1 χ) (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0) {x₀ : Phys}
    (hx₀ : greenProjection Λ x₀ ≠ 0) : ContDiffAt ℝ 1 (Λ.lift (greenRegular Ĝ χ)) x₀ := by
  obtain ⟨F, -, hsum⟩ := greenPeriodize_eventually_eq_sum Λ
    (fun w hw => cutoffCoulomb_eq_zero hχb hw) x₀
  have hopen : IsOpen {x : Phys | greenProjection Λ x ≠ 0} :=
    isOpen_ne_fun (greenProjection_openQuotient Λ).continuous continuous_const
  have hloc : Λ.lift (greenRegular Ĝ χ) =ᶠ[𝓝 x₀]
      fun x => Λ.lift Ĝ.value x - ∑ m ∈ F, cutoffCoulomb χ (x + greenLatticeVector Λ m) := by
    filter_upwards [hopen.mem_nhds hx₀, ball_mem_nhds x₀ one_pos] with x hx hxb
    have hv : x - x₀ ∈ ball (0 : Phys) 1 := by
      rwa [mem_ball, dist_eq_norm, sub_zero, ← dist_eq_norm]
    have h := hsum (x - x₀) hv
    rw [add_sub_cancel] at h
    change (if greenProjection Λ x = 0 then Ĝ.harmonicPart 0 else Ĝ.value (greenProjection Λ x)) -
      greenPeriodize Λ (cutoffCoulomb χ) (greenProjection Λ x) = _
    rw [ite_eq_right hx, h]
    rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
  refine ((Ĝ.smooth.contDiffAt (hopen.mem_nhds hx₀)).of_le (by simp)).sub
    (ContDiffAt.sum fun m _ => ?_)
  have hne : x₀ + greenLatticeVector Λ m ≠ 0 := by
    intro h0
    apply hx₀
    rw [← greenProjection_add_latticeVector _ x₀ m, h0, greenProjection_zero]
  have hmap : ContDiffAt ℝ 1 (fun x : Phys => x + greenLatticeVector Λ m) x₀ :=
    contDiffAt_id.add contDiffAt_const
  have hc := (cutoffCoulomb_contDiffAt hχ hne).comp x₀ hmap
  exact hc

/-- At the pole, the lifted regular part is `C¹`: near the origin the cutoff is `1`, so the
Newton term of the expansion cancels against the cut-off pole and what remains is the harmonic
part, the quadratic term and finitely many translates of the kernel away from the origin. -/
private theorem greenRegular_contDiffAt_zero {G : Cell → ℝ} (Ĝ : GreenLocalRepresentative Λ G)
    (hχ : ContDiff ℝ 1 χ) (hε : 0 < ε) (hχ1 : ∀ u, ‖u‖ < ε → χ u = 1)
    (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0) : ContDiffAt ℝ 1 (Λ.lift (greenRegular Ĝ χ)) 0 := by
  obtain ⟨F, hvan, hsum⟩ := greenPeriodize_eventually_eq_sum Λ
    (fun w hw => cutoffCoulomb_eq_zero hχb hw) 0
  have h00 : greenLatticeVector Λ 0 = 0 := by
    have hz : (fun i : Fin 3 => (((0 : Fin 3 → ℤ) i : ℤ) : ℝ)) = 0 := by
      funext i
      simp
    rw [greenLatticeVector, hz]
    simp [fromCoord]
  have hsplit : ∀ v ∈ ball (0 : Phys) 1,
      greenPeriodize Λ (cutoffCoulomb χ) (greenProjection Λ v) =
        cutoffCoulomb χ v + ∑ m ∈ F.erase 0, cutoffCoulomb χ (v + greenLatticeVector Λ m) := by
    intro v hv
    have h := hsum v hv
    rw [zero_add] at h
    rw [h]
    by_cases h0 : (0 : Fin 3 → ℤ) ∈ F
    · rw [← Finset.add_sum_erase F _ h0, h00, add_zero]
    · rw [Finset.erase_eq_of_notMem h0, hvan 0 h0 v (by rwa [zero_add, h00]), zero_add]
  have hrad := (greenInjectivityRadius_spec Λ).1
  set c := 2 * Real.pi / (3 * Λ.vol)
  set r := min 1 (min ε (greenInjectivityRadius Λ))
  have hr : 0 < r := lt_min one_pos (lt_min hε hrad)
  have hloc : Λ.lift (greenRegular Ĝ χ) =ᶠ[𝓝 0] fun v => Ĝ.harmonicPart v + c * ‖v‖ ^ 2 -
      ∑ m ∈ F.erase 0, cutoffCoulomb χ (v + greenLatticeVector Λ m) := by
    filter_upwards [ball_mem_nhds (0 : Phys) hr] with v hv
    have hvn : ‖v‖ < r := mem_ball_zero_iff.mp hv
    have hv1 : v ∈ ball (0 : Phys) 1 :=
      mem_ball_zero_iff.mpr (hvn.trans_le (min_le_left _ _))
    have hvε : ‖v‖ < ε := hvn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hvR : v ∈ ball (0 : Phys) (greenInjectivityRadius Λ) :=
      mem_ball_zero_iff.mpr (hvn.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    change (if greenProjection Λ v = 0 then Ĝ.harmonicPart 0 else Ĝ.value (greenProjection Λ v)) -
      greenPeriodize Λ (cutoffCoulomb χ) (greenProjection Λ v) = _
    rw [hsplit v hv1]
    by_cases hv0 : v = 0
    · subst hv0
      rw [ite_eq_left (greenProjection_zero Λ), cutoffCoulomb_zero]
      simp
    · have hoff : greenProjection Λ v ≠ 0 := green_ball_offPole Λ hvR hv0
      rw [ite_eq_right hoff]
      have he := Ĝ.expansion v hvR hv0
      have hK : cutoffCoulomb χ v = ‖v‖⁻¹ := by
        rw [cutoffCoulomb, hχ1 v hvε, one_mul]
      change Λ.lift Ĝ.value v - _ = _
      rw [he, hK]
      ring
  refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
  have hh : ContDiffAt ℝ 1 Ĝ.harmonicPart 0 :=
    (Ĝ.harmonicSmooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hrad))).of_le (by simp)
  have hq : ContDiffAt ℝ 1 (fun v : Phys => c * ‖v‖ ^ 2) 0 :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
  refine (hh.add hq).sub (ContDiffAt.sum fun m hm => ?_)
  have hne : (0 : Phys) + greenLatticeVector Λ m ≠ 0 := by
    rw [zero_add]
    exact greenLatticeVector_ne_zero (Finset.ne_of_mem_erase hm)
  have hmap : ContDiffAt ℝ 1 (fun x : Phys => x + greenLatticeVector Λ m) 0 :=
    contDiffAt_id.add contDiffAt_const
  have hc := (cutoffCoulomb_contDiffAt hχ hne).comp 0 hmap
  exact hc

/-- The lifted regular part of a primitive Green representative is `C¹` on physical space. -/
private theorem greenRegular_contDiff {G : Cell → ℝ} (Ĝ : GreenLocalRepresentative Λ G)
    (hχ : ContDiff ℝ 1 χ) (hε : 0 < ε) (hχ1 : ∀ u, ‖u‖ < ε → χ u = 1)
    (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0) : ContDiff ℝ 1 (Λ.lift (greenRegular Ĝ χ)) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hx₀ : greenProjection Λ x₀ = 0
  · have hper : Λ.lift (greenRegular Ĝ χ) =ᶠ[𝓝 x₀]
        fun x => Λ.lift (greenRegular Ĝ χ) (x - x₀) := by
      refine Eventually.of_forall fun x => ?_
      change greenRegular Ĝ χ (greenProjection Λ x) =
        greenRegular Ĝ χ (greenProjection Λ (x - x₀))
      rw [greenProjection_sub, hx₀, sub_zero]
    have h0 : ContDiffAt ℝ 1 (Λ.lift (greenRegular Ĝ χ)) (x₀ - x₀) := by
      rw [sub_self]
      exact greenRegular_contDiffAt_zero Ĝ hχ hε hχ1 hχb
    have hmap : ContDiffAt ℝ 1 (fun x : Phys => x - x₀) x₀ := contDiffAt_id.sub contDiffAt_const
    have hc := ContDiffAt.comp (f := fun x : Phys => x - x₀) x₀ h0 hmap
    exact hc.congr_of_eventuallyEq hper
  · exact greenRegular_contDiffAt_off Ĝ hχ hχb hx₀

/-- The periodized cut-off pole at the projection of `X - site` is the cut-off Coulomb sum over the
crystal nuclei of that site. -/
private theorem greenPeriodize_cutoff_site (M : NeutralMotif Λ) (χ : Phys → ℝ) (X : Phys)
    (s : M.Site) :
    greenPeriodize Λ (cutoffCoulomb χ) (greenProjection Λ (X - M.site s)) =
      ∑' n : Fin 3 → ℤ, cutoffCoulomb χ (X - crystalNucleus M ⟨s, n⟩) := by
  rw [greenPeriodize_greenProjection, ← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have hneg : greenLatticeVector Λ ((Equiv.neg (Fin 3 → ℤ)) m) = -greenLatticeVector Λ m := by
    have hv : (fun i => (((Equiv.neg (Fin 3 → ℤ)) m i : ℤ) : ℝ)) = -fun i => (m i : ℝ) := by
      funext i
      simp
    rw [greenLatticeVector, hv]
    simp only [greenLatticeVector, fromCoord, Matrix.mulVec_neg, WithLp.toLp_neg]
  rw [hneg]
  change cutoffCoulomb χ (X - M.site s + -greenLatticeVector Λ m) =
    cutoffCoulomb χ (X - (M.site s + greenLatticeVector Λ m))
  congr 1
  abel

/-- Every physical point is a point of the closed reduced unit cube plus a lattice vector. -/
theorem exists_cube_add_latticeVector (x : Phys) :
    ∃ t ∈ Icc (0 : Fin 3 → ℝ) 1, ∃ n : Fin 3 → ℤ, x = fromCoord Λ t + greenLatticeVector Λ n := by
  refine ⟨fun i => Int.fract (toCoord Λ x i),
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩,
    fun i => ⌊toCoord Λ x i⌋, ?_⟩
  have hsum : ((fun i => Int.fract (toCoord Λ x i)) + fun i => ((⌊toCoord Λ x i⌋ : ℤ) : ℝ)) =
      toCoord Λ x := by
    funext i
    exact Int.fract_add_floor _
  have hadd : fromCoord Λ ((fun i => Int.fract (toCoord Λ x i)) +
      fun i => ((⌊toCoord Λ x i⌋ : ℤ) : ℝ)) = fromCoord Λ (fun i => Int.fract (toCoord Λ x i)) +
        fromCoord Λ (fun i => ((⌊toCoord Λ x i⌋ : ℤ) : ℝ)) := by
    simp only [fromCoord, Matrix.mulVec_add]
    rfl
  rw [greenLatticeVector, ← hadd, hsum, fromCoord_toCoord]

/-- A continuous function on physical space that is periodic under the lattice is bounded. -/
private theorem exists_bound_of_latticePeriodic {E : Type*} [NormedAddCommGroup E] {F : Phys → E}
    (hF : Continuous F) (hper : ∀ x n, F (x + greenLatticeVector Λ n) = F x) :
    ∃ C, ∀ x, ‖F x‖ ≤ C := by
  have hK : IsCompact (fromCoord Λ '' Icc (0 : Fin 3 → ℝ) 1) :=
    isCompact_Icc.image (continuous_fromCoord Λ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨t, ht, n, rfl⟩ := exists_cube_add_latticeVector (Λ := Λ) x
  rw [hper]
  exact hC _ ⟨t, ht, rfl⟩

end Regular

/-- **The regular part of the primitive nuclear potential is a `C¹` periodic function.** For a
`C¹` cutoff `χ` equal to `1` on the ball of radius `ε > 0` about the origin and `0` outside the
ball of radius `b`, there is a `C¹` function `W` on physical space, periodic under the primitive
lattice, with `V₁(X) = W(X) + Σ_R Z_R χ(X - R)/|X - R|` at every `X` that is not a crystal
nucleus. Near a nucleus `R` the Newton term `Z_R/|X - R|` of the expansion
(`GreenLocalRepresentative.expansion`) is cancelled by the cut-off pole; `W` is the harmonic part,
the quadratic term and the cut-off poles of the other lattice images. -/
theorem nuclearPotential_regular_decomposition {Λ : Lattice} (M : NeutralMotif Λ)
    {G₁ : Cell → ℝ} (Ĝ₁ : GreenLocalRepresentative Λ G₁) {χ : Phys → ℝ} {ε b : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hε : 0 < ε) (hχ1 : ∀ u, ‖u‖ < ε → χ u = 1)
    (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0) :
    ∃ W : Phys → ℝ, ContDiff ℝ 1 W ∧ (∀ X n, W (X + greenLatticeVector Λ n) = W X) ∧
      ∀ X, (∀ p, crystalNucleus M p ≠ X) →
        nuclear Λ M Ĝ₁.value (reducePosition Λ X) = W X + nuclearCutoffSum M χ X := by
  let _ := M.fintypeSite
  have hR := greenRegular_contDiff Ĝ₁ hχ hε hχ1 hχb
  refine ⟨fun X => ∑ s : M.Site, M.charge s * Λ.lift (greenRegular Ĝ₁ χ) (X - M.site s),
    ?_, ?_, ?_⟩
  · refine ContDiff.sum fun s _ => contDiff_const.mul ?_
    have hc := ContDiff.comp (f := fun X : Phys => X - M.site s) hR
      (contDiff_id.sub contDiff_const)
    exact hc
  · intro X n
    have h : ∀ s : M.Site, Λ.lift (greenRegular Ĝ₁ χ) (X + greenLatticeVector Λ n - M.site s) =
        Λ.lift (greenRegular Ĝ₁ χ) (X - M.site s) := by
      intro s
      change greenRegular Ĝ₁ χ (greenProjection Λ (X + greenLatticeVector Λ n - M.site s)) =
        greenRegular Ĝ₁ χ (greenProjection Λ (X - M.site s))
      rw [add_sub_right_comm, greenProjection_add_latticeVector]
    simp only [h]
  · intro X hX
    unfold nuclear nuclearCutoffSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hoff : greenProjection Λ (X - M.site s) ≠ 0 := by
      rw [greenProjection_sub]
      exact reducePosition_sub_site_ne_zero M hX s
    have hval : Λ.lift (greenRegular Ĝ₁ χ) (X - M.site s) =
        Ĝ₁.value (reducePosition Λ X - toCell (toCoord Λ (M.site s))) -
          greenPeriodize Λ (cutoffCoulomb χ) (greenProjection Λ (X - M.site s)) := by
      change (if greenProjection Λ (X - M.site s) = 0 then Ĝ₁.harmonicPart 0
        else Ĝ₁.value (greenProjection Λ (X - M.site s))) -
          greenPeriodize Λ (cutoffCoulomb χ) (greenProjection Λ (X - M.site s)) = _
      rw [ite_eq_right hoff, greenProjection_sub]
      rfl
    rw [hval, greenPeriodize_cutoff_site]
    ring

/-- **The regular part of the primitive nuclear potential is bounded.** For a `C¹` cutoff `χ` equal
to `1` near the origin and of bounded support, the regular part `W = V₁ - Σ_R Z_R χ(· - R)/|· - R|`
satisfies `|W X| ≤ B` at every point `X` that is not a crystal nucleus. -/
theorem nuclearPotential_regular_bounded {Λ : Lattice} (M : NeutralMotif Λ)
    {G₁ : Cell → ℝ} (Ĝ₁ : GreenLocalRepresentative Λ G₁) {χ : Phys → ℝ} {ε b : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hε : 0 < ε) (hχ1 : ∀ u, ‖u‖ < ε → χ u = 1)
    (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Phys, (∀ p, crystalNucleus M p ≠ X) →
      |nuclearRegular M Ĝ₁.value χ X| ≤ B := by
  obtain ⟨W, hW, hper, heq⟩ := nuclearPotential_regular_decomposition M Ĝ₁ hχ hε hχ1 hχb
  obtain ⟨B, hB⟩ := exists_bound_of_latticePeriodic hW.continuous hper
  refine ⟨max B 0, le_max_right _ _, fun X hX => ?_⟩
  rw [nuclearRegular, heq X hX, add_sub_cancel_right, ← Real.norm_eq_abs]
  exact (hB X).trans (le_max_left _ _)

/-- Off the nuclei the regular part does not depend on the choice of periodic Green function and
representative (`GreenLocalRepresentative.unique`). -/
private theorem nuclearRegular_congr_rep (M : NeutralMotif Λ) {G₁ H₁ : Cell → ℝ}
    (hG₁ : IsPeriodicGreen Λ G₁) (hH₁ : IsPeriodicGreen Λ H₁)
    (Ĝ₁ : GreenLocalRepresentative Λ G₁) (Ĥ₁ : GreenLocalRepresentative Λ H₁) (χ : Phys → ℝ)
    {X : Phys} (hX : ∀ p, crystalNucleus M p ≠ X) :
    nuclearRegular M Ĝ₁.value χ X = nuclearRegular M Ĥ₁.value χ X := by
  let _ := M.fintypeSite
  have h : nuclear Λ M Ĝ₁.value (reducePosition Λ X) = nuclear Λ M Ĥ₁.value (reducePosition Λ X) := by
    unfold nuclear
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [GreenLocalRepresentative.unique Ĝ₁ Ĥ₁ hG₁ hH₁
      (mem_compl_singleton_iff.mpr (reducePosition_sub_site_ne_zero M hX s))]
  rw [nuclearRegular, nuclearRegular, h]

/-- **The bound of the regular part is uniform.** It depends only on the lattice, the motif and the
cutoff: it holds for every periodic Green function of the lattice and every local
representative. -/
theorem nuclearPotential_regular_bounded_uniform {Λ : Lattice} (M : NeutralMotif Λ)
    {χ : Phys → ℝ} {ε b : ℝ} (hχ : ContDiff ℝ 1 χ) (hε : 0 < ε) (hχ1 : ∀ u, ‖u‖ < ε → χ u = 1)
    (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G₁ : Cell → ℝ}, IsPeriodicGreen Λ G₁ →
      ∀ (Ĝ₁ : GreenLocalRepresentative Λ G₁) (X : Phys), (∀ p, crystalNucleus M p ≠ X) →
        |nuclearRegular M Ĝ₁.value χ X| ≤ B := by
  obtain ⟨G, hG, -, -⟩ := periodicGreen_exists Λ
  obtain ⟨g⟩ := green_local_regular hG
  obtain ⟨B, hB, bound⟩ := nuclearPotential_regular_bounded M g hχ hε hχ1 hχb
  refine ⟨B, hB, fun hG₁ Ĝ₁ X hX => ?_⟩
  rw [nuclearRegular_congr_rep M hG₁ hG Ĝ₁ g χ hX]
  exact bound X hX

/-- The supercell nuclear potential with canonical representatives, off the nuclei, is the
regular part of the primitive potential plus the cut-off Coulomb sum over the crystal nuclei
(`nuclearPotential_primitive` and the definition of the regular part). -/
theorem nuclearPotential_eq_regular_add {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G G₁ : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (hG₁ : IsPeriodicGreen Λ G₁)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (Ĝ₁ : GreenLocalRepresentative Λ G₁)
    (χ : Phys → ℝ) {x : Phys} (hx : ∀ p, crystalNucleus M p ≠ x) :
    nuclearPotential M l hl Ĝ.value (reducePosition (Λ.supercell l hl) x) =
      nuclearRegular M Ĝ₁.value χ x + nuclearCutoffSum M χ x := by
  rw [nuclearPotential_primitive M l hl G G₁ hG hG₁ Ĝ Ĝ₁ x hx, nuclear_eq_nuclearRegular_add]

/-- A cutoff for the regular part exists at every radius: a smooth bump equal to `1` on the ball
of radius `r/2`, `0` outside the ball of radius `r`, with values in `[0, 1]`. -/
theorem exists_nuclearCutoff {r : ℝ} (hr : 0 < r) :
    ∃ χ : Phys → ℝ, ContDiff ℝ ∞ χ ∧ (∀ u, ‖u‖ < r / 2 → χ u = 1) ∧
      (∀ u, r ≤ ‖u‖ → χ u = 0) ∧ ∀ u, 0 ≤ χ u ∧ χ u ≤ 1 := by
  let f : ContDiffBump (0 : Phys) := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, fun u hu => f.one_of_mem_closedBall ?_, fun u hu => f.zero_of_le_dist ?_,
    fun u => ⟨f.nonneg, f.le_one⟩⟩
  · rw [mem_closedBall, dist_zero_right]
    exact hu.le
  · rwa [dist_zero_right]

/-! ## The gradient of the supercell Green function -/

section Gradient

theorem greenLatticeVector_add (m n : Fin 3 → ℤ) :
    greenLatticeVector Λ (m + n) = greenLatticeVector Λ m + greenLatticeVector Λ n := by
  have hv : (fun i => (((m + n) i : ℤ) : ℝ)) = (fun i => (m i : ℝ)) + fun i => (n i : ℝ) := by
    funext i
    simp
  simp only [greenLatticeVector, hv, fromCoord, Matrix.mulVec_add]
  rfl

end Gradient

end Transport

end ThermalCrystals.Ground
