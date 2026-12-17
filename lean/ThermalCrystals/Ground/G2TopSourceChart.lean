import ThermalCrystals.Ground.G2TopSourceSplit
import ThermalCrystals.Ground.G2TopShellSelector
import ThermalCrystals.Ground.TheoremJBSourceGeometry
import ThermalCrystals.Ground.TheoremJBSourcePhysSymbol

/-! # Equation (6) almost everywhere on a common physical product chart -/

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private isOpen_greenOffPole from ThermalCrystals.GreenLocalRepresentative

/-- The radius and threshold precede the smear, the cell and the mode.
The sphere integral of the ungated column is used only for the identity.
The selected T2 scale covers the entire sphere and respects the chart
boundary even for radii in the outer annulus. -/
theorem g2_top_source_chart {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys) (hRc : R ≠ c)
    {D δ : ℝ} (hD : 0 < D) (sep : ChartSeparated M c D) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∃ L₀ : ℕ,
    ∀ (r s : ℝ), r ≤ L → s ≤ L →
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ L/2 →
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (Z ζ oB oL : ℝ) (d : ℕ) (a : Fin (2*d+1)),
    ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
      let rem := fun x => E.g2TopRemainder hN g η c R Z ζ oB δ d (x,z.2)
      let slot := E.g2TopLowerSlot hN g η c R Z ζ oL δ d a
      (∃ m : ℕ,
        let t := dyadicShellRadius (r/2) m
        0 < t ∧ t ≤ r/2 ∧ t/2 < ‖z.1‖ ∧ ‖z.1‖ < 2*t ∧
          ∀ θ : sphere (0 : Phys) 1, ‖z.1‖ • (θ : Phys) ∈ g1RungTwoAnnulus t) ∧
      Integrable (fun θ : sphere (0 : Phys) 1 => rem (‖z.1‖ • (θ : Phys))) sphMeasure ∧
      E.twoHolePhysicalSmoothMask c R (8 * δ) (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) d a z) =
        -(Real.exp (twoHoleKappa Z d * ‖z.1‖) * (‖z.1‖⁻¹ ^ d)) • angCoeff ⟨d,a⟩ rem ‖z.1‖ +
        ∑ e ∈ Finset.range d, Real.exp ((twoHoleKappa Z d - twoHoleKappa Z e) * ‖z.1‖) •
          ∑ ι : Fin (d-e) → Fin 3, slot e ι ‖z.1‖ z.2 := by
  obtain ⟨L₁,hL₁,L₀,geo⟩ := twoHole_lift_geometry Λ hRc hD (show 0 < δ/2 by positivity)
  let K := ‖toCoordCLM Λ‖
  have hK : 0 ≤ K := norm_nonneg _
  let L := min L₁ (min D (δ / (K+1)))
  have hL : 0 < L := lt_min hL₁ (lt_min hD (by positivity))
  have hLD : L ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have hLK : L * (K+1) ≤ δ := (le_div_iff₀ (by positivity : 0 < K+1)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨L,hL,L₀,?_⟩
  intro r s hr hs η ρ hη hρ l hl hl₀ E hN g Z ζ oB oL d a
  let S := Λ.supercell l hl
  obtain ⟨hchart,hgeo,_,haxis,hfar⟩ := geo l hl hl₀ L (min_le_left _ _)
  have ht := half_pos hL
  have hfit : ‖toCoordCLM Λ‖ * (L/2 + ρ) < 2 * (δ/2) := by
    have hle := mul_le_mul_of_nonneg_left (show L/2 + ρ ≤ L by linarith only [hρ]) hK
    change K * (L/2 + ρ) < 2 * (δ/2)
    calc
      _ ≤ K * L := hle
      _ = L * (K+1) - L := by ring
      _ < _ := by linarith only [hLK, hL]
  have hclear : L/2 + ρ ≤ D := by linarith only [hρ,hLD]
  have hinj : max (L/2) ρ < greenInjectivityRadius S := by
    obtain ⟨x,hx⟩ := exists_norm_eq Phys ht.le
    have hx0 := norm_pos_iff.mp (show 0 < ‖x‖ by rw [hx]; exact ht)
    have hmem := (hgeo x 0 hx0 (by rw [hx]; linarith only [hL]) (by simpa using hL)).2.1
    rw [max_eq_left hρ, ← hx]
    exact mem_ball_zero_iff.mp hmem
  obtain ⟨q₀,hq₀⟩ := exists_far_config (cellPoint S c) (M.q * l ^ 3 - 2)
  filter_upwards [E.ae_integrable_sphere_chartColumn hN c R d hchart] with z hz hx hy
  have hx' := mem_ball_zero_iff.mp hx
  have hy' := (mem_ball_zero_iff.mp hy).trans_le hs
  obtain ⟨hu,hF⟩ := hz (hx'.trans_le hr) hy'
  refine ⟨g2_top_shell_selector hu hx', ?_⟩
  have hp : R - c + z.2 ∈ greenOffPole S := by
    change cellPoint S (R - c + z.2) ≠ 0
    simpa only [sub_zero] using haxis z.2 hy'
  have hPair : ContDiffAt ℝ ∞ ((Λ.supercell l hl).lift g.value) (R - c + z.2) :=
    g.smooth.contDiffAt ((isOpen_greenOffPole S).mem_nhds hp)
  have hU (x : Phys) (hxS : x ∈ sphere (0 : Phys) ‖z.1‖) :
      ‖x‖ < D ∧ x ∈ ball (0 : Phys) (greenInjectivityRadius S) ∧
      ‖greenProjection S x‖ ≤ δ/2/2/(l : ℝ) ∧ cellPoint S (R - c + z.2 - x) ≠ 0 := by
    have he : ‖x‖ = ‖z.1‖ := mem_sphere_zero_iff_norm.mp hxS
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [he]; exact hu)
    exact hgeo x z.2 hx0 (by rw [he]; exact hx'.trans_le hr) hy'
  have hT := (E.firstTagSymbol_sphere hN g c R sep (show 0 < δ/2 by positivity) hu z.2
    hU q₀ (fun i => by rw [hq₀ i]; exact hfar)).2
  refine E.g2_top_source_split hN g η hη c R Z ζ oB oL hδ ht hfit sep hclear hinj d a z hu hPair ?_ ?_
  · intro θ
    have hmem : ‖z.1‖ • (θ : Phys) ∈ sphere (0 : Phys) ‖z.1‖ := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      simp
    exact (hU _ hmem).2.2.1.trans (div_le_div_of_nonneg_right (by linarith only [hδ]) (by positivity))
  · have hG := integrable_sphere_smul (w := fun _ => Real.exp (ζ * ‖z.2‖)) continuous_const hF
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hT.continuousOn
    refine Integrable.mono' (hG.norm.const_mul B) ?_ (ae_of_all _ fun θ => ?_)
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hT.aestronglyMeasurable.prodMk hG.1)
    · exact ((E.twoHoleBMultiplier hN g c R (δ/2) (‖z.1‖ • (θ : Phys)) z.2).le_opNorm
        (E.twoHoleGaugedColumn hN c R ζ (‖z.1‖ • (θ : Phys),z.2))).trans
        (mul_le_mul_of_nonneg_right (hB θ (mem_univ _)) (norm_nonneg _))

end ThermalCrystals.Ground
