import ThermalCrystals.Ground.OneHoleP4QuarticTests

/-! # Actual electronic quartic Gauss absorption on the supercell -/

noncomputable section

open MeasureTheory
open scoped ContDiff Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport P4PeriodicTest
open private contDiff_lift_smearedPotential gradient_lift_smearedPotential from ThermalCrystals.Ground.MovingSmearFieldDiv
open private gradient_apply_eq_physPartial from ThermalCrystals.Ground.FieldWeightedJetWeights

private theorem p4_lap_trace {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (x : Phys) :
    Δ f x = ∑ j : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

/-- Actual configuration-wise Gauss inequality for every fixed even power, with the same
normalized Haar measure on both sides. The constant uses only the
primitive background density and fixed dimension, and works on every
supercell and for every configuration. -/
theorem oneHole_even_electron_config_gauss {Λ : Lattice}
    (M : NeutralMotif Λ) (η : NeutralSmear) (r : ℕ) :
    ∃ G ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l), ∀ (E : GroundCell M l hl) (q : SectorConfig (M.q*l^3)),
      let S := Λ.supercell l hl;
      let F := fun θ => ‖neutralField S E.cell.green η (electronCharges q) θ‖^(2*(r+1));
      let n := fun θ => ∑ i, periodizedSmear S η.profile (θ - (q i).1);
      (∫ θ, F θ ∂μcell) ≤ G * ∫ θ, n θ ^ 2 * F θ ∂μcell := by
  let k := 4 * Real.pi
  let ρ := (M.q : ℝ) / Λ.vol
  have hk : 0 < k := by dsimp [k]; positivity
  have hρ : 0 < ρ := div_pos (by exact_mod_cast M.q_pos) (vol_pos Λ)
  refine ⟨((1+((3+9*(2*((r:ℝ)+1)))*k)*((9*(2*((r:ℝ)+1)))/k))/ρ)^2, sq_nonneg _, ?_⟩
  intro l hl E q S F n
  let P := smearedPotential S E.cell.green η (electronCharges q)
  let V : P4PeriodicTest S :=
    ⟨⟨P, continuous_of_isSmoothCell (smearedPotential_contDiff S E.cell.green_eq η (electronCharges q))⟩,
      contDiff_lift_smearedPotential S E.cell.green_eq η (electronCharges q)⟩
  let Y (i : Fin 3) := neg (d i V)
  let N : C(Cell, ℝ) := ⟨n, continuous_finsetSum _ fun i _ =>
    (continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)).comp
      (continuous_id.sub continuous_const)⟩
  have hn (θ : Cell) : 0 ≤ N θ := by
    change 0 ≤ ∑ i, periodizedSmear S η.profile (θ - (q i).1)
    exact Finset.sum_nonneg fun i _ => by unfold periodizedSmear; exact tsum_nonneg fun _ => η.nonneg _
  have hfield (i : Fin 3) (θ : Cell) : Y i θ =
      neutralField S E.cell.green η (electronCharges q) θ i := by
    obtain ⟨x, rfl⟩ := green_proj_surj S θ
    change -(S.lift (d i V) x) =
      (S.lift (neutralField S E.cell.green η (electronCharges q)) x) i
    rw [d_lift]
    have h := congrArg (fun u : Phys => u i)
      (gradient_lift_smearedPotential S E.cell.green_eq η (electronCharges q) x)
    rw [gradient_apply_eq_physPartial] at h
    change fderiv ℝ (S.lift P) x (EuclideanSpace.single i 1) =
      -(S.lift (neutralField S E.cell.green η (electronCharges q)) x) i at h
    change -(fderiv ℝ (S.lift P) x (EuclideanSpace.single i 1)) = _
    rw [h, neg_neg]
  have hsym (i j : Fin 3) (θ : Cell) : d j (Y i) θ = d i (Y j) θ := by
    simp only [Y, d_neg, d_comm j i V]
  have hdiv (θ : Cell) : (∑ i, d i (Y i) θ) = k * (ρ - N θ) := by
    obtain ⟨x, rfl⟩ := green_proj_surj S θ
    have hd (i : Fin 3) : S.lift (d i V) =
        fun x => fderiv ℝ (S.lift V) x (EuclideanSpace.single i 1) := funext (d_lift i V)
    calc
      _ = -(∑ i : Fin 3, fderiv ℝ (fun x => fderiv ℝ (S.lift V) x (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change d i (Y i) (greenProjection S x) = _
        rw [show d i (Y i) (greenProjection S x) = -(S.lift (d i (d i V)) x) from d_neg i (d i V) _,
          d_lift, hd]
      _ = -(Δ (S.lift V) x) := by rw [p4_lap_trace V.smooth]
      _ = _ := p4_electron_poisson_centered E η q x
  have hread (θ : Cell) : ((∑ i, (Y i θ)^2))^(r+1) = F θ := by
    simp only [hfield, ← EuclideanSpace.real_norm_sq_eq, ← pow_mul, F]
  have hN (θ : Cell) : N θ = n θ := rfl
  simpa only [hread, hN] using P4Quartic.power_gauss Y N r k ρ hk hρ hn hsym hdiv

/-- The unconditional spatial fourth moment for the actual electronic
field over the physical ground mixture. The supercell threshold comes
from the small-smear IMS estimate, not from the Gauss constant. -/
theorem oneHole_even_electron_integrated (pwr : ℕ) {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {δ b : ℝ} (hη : GreenSmear b η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hbδ : 2*b ≤ δ) :
    ∃ C ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl),
      (∫ θ, ∫ q, ‖neutralField (Λ.supercell l hl) E.cell.green η
        (electronCharges q) θ‖^(2*pwr+4) ∂E.configurationLaw ∂μcell) ≤ C := by
  obtain ⟨G, hG, h⟩ := oneHole_even_electron_config_gauss M η (pwr+1)
  refine oneHole_even_electron_integrated_of_gauss pwr M η hη hδ hsep hbδ G hG 0 ?_
  have he : 2*(pwr+1+1) = 2*pwr+4 := by omega
  simpa only [he] using fun l hl (_ : 0 ≤ l) E q => h l hl E q

end ThermalCrystals.Ground
