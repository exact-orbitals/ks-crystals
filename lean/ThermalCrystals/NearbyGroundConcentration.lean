import ThermalCrystals.NearbySetMass
import ThermalCrystals.NearbyGridMass
import ThermalCrystals.NearbyGroundEnergy
import ThermalCrystals.NearbySpectralCutoff
import ThermalCrystals.NearbyStrongLp

/-! Concentration of the canonical Γ orbital over all nearby sampled fibres.
The energy window has width one in physical energy units. Its positive FD
occupation is bounded below uniformly using the Γ energy estimate. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- The same normalized Γ ground has a uniform set-mass bound over meshes.
The constant depends only on the lattice, temperature, density ceiling and
Γ energy ceiling. The energy and density are from the same inverse. -/
theorem canonical_ground_set_mass (L : Lattice) {β : ℝ} (hβ : 0 < β) (M B : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ {G : ℕ}, 0 < G → ∀ {v ρ : Cell → ℝ} (R : GridFDRep L β 0 v ρ G),
      Integrable ρ μcell → (∀ᵐ x ∂μcell, ρ x ≤ M) →
      ∀ {i₀ u}, IsCanonicalGridGround R i₀ u → (R.E 0).ε i₀ ≤ B →
      ∀ S : Set Cell, (∫ x in S, (u x)^2 ∂μcell)^(5/2:ℝ) ≤ D * μcell.real S := by
  classical
  obtain ⟨c,hc,hcount⟩ := NearbyGrid.nearby_grid_mass_card L
  let f := fd β 0 (B+1)
  have hf : 0 < f := fd_pos _ _ _
  let a := c*f/32
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨(L.vol * max M 0)/a, div_nonneg (mul_nonneg (vol_pos L).le (le_max_right _ _)) ha.le, ?_⟩
  intro G hG v ρ R hρ hM i₀ u hu hB S
  let e := (R.E 0).ε i₀
  let g := fun x => (u x : ℂ)
  have hg : MemLp g 2 μcell := hu.2.2.2.1.1.1.1
  have hgn (x) : ‖g x‖ = u x := by dsimp [g]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu.2.1 x)]
  have hn : (inner2 g g).re = 1 := by simp_rw [Uniqueness.inner2_self_re hg,hgn]; exact hu.2.2.1
  have hi : Integrable (fun x => (u x)^2) μcell := by
    simpa only [hgn] using hg.integrable_norm_pow (by decide : 2 ≠ 0)
  let m := ∫ x in S, (u x)^2 ∂μcell
  let b (j : Fin 3 → Fin G) := ∫ x in S, fibreDensity β 0 (R.E (gridPoint G j)) x ∂μcell
  have hb j : 0 ≤ b j := integral_nonneg fun _ => Uniqueness.fibre_density_nonneg _ _ _ _
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  have hm1 : m ≤ 1 := (setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _)).trans_eq hu.2.2.1
  have hfd : f ≤ fd β 0 (e+1) := (fd_strictAnti hβ 0).antitone (by dsimp [e]; linarith)
  have hwin j : m ≤ 2/f * b j + 2*L.kin (gridPoint G j) 0 := by
    have he := canonical_ground_gap_hasSum R hu (gridPoint G j)
    have hcut := NearbyCutoff.setMass_le (R.E (gridPoint G j)) β 0 e hβ
      (Passage.grid_fd_summable R hρ hG j) hg hn (hu.2.2.2.2.2 j) he.summable
      he.tsum_eq.le (Passage.grid_fibre_integrable R hρ hG j) (R.summable j) S
    simp_rw [hgn] at hcut
    exact hcut.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hf hfd) (hb j)) _)
  have hz := average_nearby_set_mass hG hm hm1 hf b hb hwin (hcount G hG)
  change a*m^(5/2:ℝ) ≤ ((G:ℝ)^3)⁻¹ * ∑ j, b j at hz
  change m^(5/2:ℝ) ≤ _ * _
  rw [show ((G:ℝ)^3)⁻¹ * ∑ j, b j = _ from mesh_set_density R hG hρ S] at hz
  have hρS : (∫ x in S, ρ x ∂μcell) ≤ μcell.real S * max M 0 := by
    have hh := integral_mono_ae (μ := μcell.restrict S) hρ.integrableOn (integrable_const (max M 0))
      (ae_restrict_of_ae (hM.mono fun _ h => h.trans (le_max_left _ _)))
    simpa only [setIntegral_const,smul_eq_mul] using hh
  have hd := hz.trans (mul_le_mul_of_nonneg_left hρS (vol_pos L).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [show m^(5/2:ℝ)*a ≤ L.vol * max M 0 * μcell.real S by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hd]

/-- The mass and lower floor refer to one selected canonical Γ ground.
The constants precede the target, mesh and representing potential. -/
theorem strict_ground_nearby_Lp (L : Lattice) {β m M K p : ℝ} (hβ : 0 < β)
    {P : (Cell → ℝ) → Prop} (H : StrictGridGroundEstimates L β m M K p P) :
    ∃ d > (0:ℝ), ∃ C : ℝ, ∀ ρ lap : Cell → ℝ, IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
      ∀ {G}, 0 < G → ∀ v, P v → ∀ R : GridFDRep L β 0 v ρ G, ∃ i₀ u,
        IsCanonicalGridGround R i₀ u ∧ (∀ᵐ x ∂μcell, d ≤ u x) ∧
        MemLp (fun x => (u x)^2) (ENNReal.ofReal (8/5)) μcell ∧
        lpNorm (fun x => (u x)^2) (ENNReal.ofReal (8/5)) μcell ≤ C := by
  obtain ⟨d,hd,B,_,_,_,_,_,h⟩ := H
  obtain ⟨D,hD,hset⟩ := canonical_ground_set_mass L hβ M B
  refine ⟨d,hd,(1+24*D^(2/3:ℝ))^(5/8:ℝ),?_⟩
  intro ρ lap hΔ hb hK G hG v hv R
  obtain ⟨i₀,u,hu,hfloor,he,_⟩ := h ρ lap hΔ hb hK hG v hv R
  have hg := (hu.2.2.2.1.1.1.1).re
  have hu2 : MemLp u 2 μcell := by simpa using hg
  exact ⟨i₀,u,hu,hfloor,ground_square_strongLp hu2 hD
    (fun S _ => hset hG R hΔ.1 (.of_forall fun x => (hb x).2) hu ((le_abs_self _).trans he) S)⟩

end ThermalCrystals.GridMinimizer
