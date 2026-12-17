import ThermalCrystals.Uniqueness.Potential
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness

theorem eigenbasis_integral_norm_sq {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (i : ℕ) : (∫ x, ‖E.φ i x‖ ^ 2 ∂μcell) = 1 := by
  have hi := inner2_pair_integrable (E.memL2 i) (E.memL2 i)
  have he := congrArg Complex.re (E.orthonormal i i)
  simp only [ite_true, Complex.one_re] at he
  change Complex.reCLM (∫ x, starRingEnd ℂ (E.φ i x) * E.φ i x ∂μcell) = 1 at he
  rw [← Complex.reCLM.integral_comp_comm hi] at he
  convert he using 1
  congr 1
  funext x
  simp only [Complex.reCLM_apply, Complex.conj_mul']
  norm_cast

/-- A genuinely integrable fibre density has exactly the FD occupation trace.
Pointwise summability is used before integrating, so no divergent real series
can silently acquire the value zero. -/
theorem fibre_density_hasSum_mass {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ)
    (hs : ∀ x, Summable fun i => fd β μ (E.ε i) * ‖E.φ i x‖ ^ 2)
    (hi : Integrable (fibreDensity β μ E) μcell) :
    HasSum (fun i => fd β μ (E.ε i)) (∫ x, fibreDensity β μ E x ∂μcell) := by
  let f : ℕ → Cell → ℝ := fun i x => fd β μ (E.ε i) * ‖E.φ i x‖ ^ 2
  have hnon : ∀ i x, 0 ≤ f i x := fun i x => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)
  have hmeas : ∀ i, AEStronglyMeasurable (f i) μcell := fun i =>
    ((E.memL2 i).integrable_norm_pow (by decide : 2 ≠ 0)).aestronglyMeasurable.const_mul _
  have hh := hasSum_integral_of_dominated_convergence f hmeas
    (fun i => Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hnon i x)])
    (Eventually.of_forall hs) hi (Eventually.of_forall fun x => (hs x).hasSum)
  convert hh using 1
  · funext i
    dsimp [f]
    rw [integral_const_mul, eigenbasis_integral_norm_sq, mul_one]
  · rfl

/-- The existing Bloch representation supplies trace-class FD fibres almost
everywhere; no measurable eigenbasis field or energy estimate is added. -/
theorem bloch_fd_trace_ae {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ}
    (B : BlochFDRep L β μ v ρ) :
    ∀ᵐ κ ∂volume.restrict BZ, Summable fun i => fd β μ ((B.E κ).ε i) := by
  filter_upwards [B.integrable.prod_right_ae, ae_restrict_mem (show MeasurableSet BZ by
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with κ hi hκ
  exact (fibre_density_hasSum_mass (B.E κ) β μ (B.summable κ hκ) hi).summable

theorem fibre_density_nonneg {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ : ℝ) (x : Cell) : 0 ≤ fibreDensity β μ E x :=
  tsum_nonneg fun _i => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)

/-- Bounded represented density makes every integrable cell potential integrable
against the joint fibre density, even when the potential itself is unbounded. -/
theorem bloch_density_mul_integrable {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ}
    (B : BlochFDRep L β μ v ρ) (hρ : MemLp ρ ∞ μcell)
    {V : Cell → ℝ} (hV : Integrable V μcell) :
    Integrable (fun p : (Fin 3 → ℝ) × Cell => V p.2 * fibreDensity β μ (B.E p.1) p.2)
      ((volume.restrict BZ).prod μcell) := by
  have hm := hV.aestronglyMeasurable.comp_snd.mul B.integrable.aestronglyMeasurable
  apply (integrable_prod_iff' hm).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [B.integrable.prod_left_ae] with x hx
    exact hx.const_mul (V x)
  · have ht : Integrable (fun x => |V x| * ρ x) μcell :=
      (memLp_one_iff_integrable.mpr hV.norm).integrable_mul hρ
    apply (ht.const_mul L.vol).congr
    filter_upwards [B.density] with x hx
    change L.vol * (|V x| * ρ x) = ∫ κ in BZ, ‖V x * fibreDensity β μ (B.E κ) x‖
    simp only [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (fibre_density_nonneg (B.E _) β μ x)]
    rw [integral_const_mul, ← hx]
    ring

/-- The joint potential energy is the potential paired with the represented
physical density, including the lattice volume normalization. -/
theorem bloch_density_mul_integral {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ}
    (B : BlochFDRep L β μ v ρ) (hρ : MemLp ρ ∞ μcell)
    {V : Cell → ℝ} (hV : Integrable V μcell) :
    (∫ p : (Fin 3 → ℝ) × Cell, V p.2 * fibreDensity β μ (B.E p.1) p.2
      ∂((volume.restrict BZ).prod μcell)) = L.vol * ∫ x, V x * ρ x ∂μcell := by
  rw [integral_prod_symm _ (bloch_density_mul_integrable B hρ hV), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [B.density] with x hx
  rw [integral_const_mul, ← hx]
  ring

/-- Equal represented densities cancel the entire joint potential pairing.
Both terms are integrable before taking the difference. -/
theorem bloch_density_difference_integral {L : Lattice} {β μ μ' : ℝ} {v w ρ : Cell → ℝ}
    (B : BlochFDRep L β μ v ρ) (C : BlochFDRep L β μ' w ρ)
    (hρ : MemLp ρ ∞ μcell) {V : Cell → ℝ} (hV : Integrable V μcell) :
    (∫ p : (Fin 3 → ℝ) × Cell,
      (V p.2 * fibreDensity β μ (B.E p.1) p.2 -
        V p.2 * fibreDensity β μ' (C.E p.1) p.2)
      ∂((volume.restrict BZ).prod μcell)) = 0 := by
  rw [integral_sub (bloch_density_mul_integrable B hρ hV)
    (bloch_density_mul_integrable C hρ hV),
    bloch_density_mul_integral B hρ hV, bloch_density_mul_integral C hρ hV, sub_self]
end ThermalCrystals.Uniqueness
