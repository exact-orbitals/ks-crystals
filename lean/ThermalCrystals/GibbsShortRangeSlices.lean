import ThermalCrystals.SectorKinetic

/-! Integrating the short-range one-particle estimate over the actual spectators. -/
noncomputable section
open MeasureTheory
namespace ThermalCrystals.PhysicalBoundary

/-- Insert a variable tagged position and spin while all other labeled
electron positions and spins are frozen. -/
def frozenTag {n : ℕ} (i : Fin (n+1)) (y : SectorConfig n) (t : Cell × Fin 2) :
    SectorConfig (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cell × Fin 2) i).symm (t,y)

/-- Integrability on the many-body space follows from the one-particle
estimate. The spectator product measure introduces no constant. -/
theorem form_of_frozen_tag (S : Lattice) {n : ℕ} (i : Fin (n+1))
    (U R : SectorConfig (n+1) → ℝ) (hU : ∀ x, 0 ≤ U x)
    (hm : AEStronglyMeasurable U (fermionConfigMeasure S (n+1)))
    (hR : Integrable R (fermionConfigMeasure S (n+1)))
    (hslice : ∀ᵐ y ∂fermionConfigMeasure S n,
      Integrable (fun t => U (frozenTag i y t)) (spaceSpinMeasure S) ∧
      (∫ t, U (frozenTag i y t) ∂spaceSpinMeasure S) ≤
        ∫ t, R (frozenTag i y t) ∂spaceSpinMeasure S) :
    Integrable U (fermionConfigMeasure S (n+1)) ∧
      (∫ x, U x ∂fermionConfigMeasure S (n+1)) ≤ ∫ x, R x ∂fermionConfigMeasure S (n+1) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cell × Fin 2) i).symm
  let μtag := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  have he : MeasurePreserving e (μtag.prod ν) (fermionConfigMeasure S (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ => spaceSpinMeasure S) i).symm
  have hm' := hm.comp_quasiMeasurePreserving he.quasiMeasurePreserving
  have hr := he.integrable_comp_of_integrable hR
  have hn (x : (Cell × Fin 2) × SectorConfig n) : ‖(U ∘ e) x‖ = (U ∘ e) x :=
    Real.norm_of_nonneg (hU _)
  have hum : AEStronglyMeasurable (fun y => ∫ t, (U ∘ e) (t,y) ∂μtag) ν :=
    hm'.prod_swap.integral_prod_right'
  have hdom : Integrable (fun y => ∫ t, (U ∘ e) (t,y) ∂μtag) ν :=
    hr.integral_prod_right.mono' hum (hslice.mono fun y hy => by
      rw [Real.norm_of_nonneg (show 0 ≤ ∫ t, (U ∘ e) (t,y) ∂μtag from integral_nonneg (fun _ => hU _))]
      exact hy.2)
  have hu : Integrable (U ∘ e) (μtag.prod ν) :=
    (integrable_prod_iff' hm').mpr ⟨hslice.mono fun _ hy => hy.1, by simpa only [hn] using hdom⟩
  refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mp hu, ?_⟩
  calc
    _ = ∫ p, (U ∘ e) p ∂μtag.prod ν := (he.integral_comp' U).symm
    _ = ∫ y, ∫ t, (U ∘ e) (t,y) ∂μtag ∂ν := integral_prod_symm _ hu
    _ ≤ ∫ y, ∫ t, (R ∘ e) (t,y) ∂μtag ∂ν :=
      integral_mono_ae hdom hr.integral_prod_right (hslice.mono fun _ hy => hy.2)
    _ = ∫ p, (R ∘ e) p ∂μtag.prod ν := (integral_prod_symm _ hr).symm
    _ = _ := he.integral_comp' R

theorem sector_norm_square (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N) :
    (∫ x, ‖u x‖^2 ∂fermionConfigMeasure S N) = ‖u‖^2 := by
  calc
    _ = ∫ x, (inner ℂ (u x) (u x)).re ∂fermionConfigMeasure S N :=
      integral_congr_ae (ae_of_all _ fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (u x)).symm)
    _ = (inner ℂ u u).re := integral_re (L2.integrable_inner (𝕜 := ℂ) u u)
    _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) u

/-- The exact one-tag input to the level stability estimate follows from
the three-dimensional slice inequality at almost every frozen configuration.
All three derivatives here are the physical-sector gradients. -/
theorem tag_gradient_bound_of_frozen (S : Lattice) {n : ℕ} (i : Fin (n+1))
    (v : SpaceSpinL2 S (n+1)) (W : Cell → ℝ) (hW : ∀ θ, 0 ≤ W θ) (hWm : Measurable W) (D : ℝ) :
    let μ := fermionConfigMeasure S (n+1)
    let U := fun x : SectorConfig (n+1) => W (x i).1 * ‖v x‖^2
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
  have mW : Measurable (fun x : SectorConfig (n+1) => W (x i).1) :=
    hWm.comp (measurable_fst.comp (measurable_pi_apply i))
  obtain ⟨hi,hb⟩ := form_of_frozen_tag S i U R (fun x => mul_nonneg (hW _) (sq_nonneg _))
    (mW.aestronglyMeasurable.mul (hsq v).1) ir h
  refine ⟨hi,hb.trans_eq ?_⟩
  calc
    _ = (∫ x, (∑ d, ‖sectorGradient S v i d x‖^2)/4 ∂μ) + ∫ x, D*‖v x‖^2 ∂μ :=
      integral_add (gs.div_const 4) ((hsq v).const_mul D)
    _ = _ := by rw [integral_div, integral_finsetSum _ (fun d _ => gm d), integral_const_mul]; simp only [μ,sector_norm_square]

end ThermalCrystals.PhysicalBoundary
