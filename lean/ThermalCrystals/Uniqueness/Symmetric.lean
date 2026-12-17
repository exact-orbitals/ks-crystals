import ThermalCrystals.R1
import ThermalCrystals.Uniqueness.DensityEnergy
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness

theorem integral_shift_pairing (v w f : Cell → ℝ) (c : ℝ)
    (hv : Integrable (fun x => v x*f x) μcell)
    (hw : Integrable (fun x => w x*f x) μcell) (hf : Integrable f μcell) :
    Integrable (fun x => (v x-w x+c)*f x) μcell ∧
    (∫ x, (v x-w x+c)*f x ∂μcell) =
      (∫ x, v x*f x ∂μcell)-(∫ x, w x*f x ∂μcell)+c*(∫ x, f x ∂μcell) := by
  have he : (fun x => (v x-w x+c)*f x) =
      (fun x => (v x*f x-w x*f x)+c*f x) := by funext x; ring
  rw [he]
  refine ⟨(hv.sub hw).add (hf.const_mul c), ?_⟩
  have hsub := integral_sub hv hw
  have hadd := integral_add (hv.sub hw) (hf.const_mul c)
  change (∫ x, v x*f x-w x*f x+c*f x ∂μcell) = _ at hadd
  change (∫ x, v x*f x-w x*f x ∂μcell) = _ at hsub
  simp only [Pi.sub_apply] at hadd
  rw [hadd,hsub,integral_const_mul]

/-- The sum of the two Gibbs gaps is a single density-defined nonnegative
quantity. All four potential pairings and both density masses are integrable. -/
theorem symmetric_gibbs_of_bounds {L : Lattice}
    {v w : Cell → ℝ} (hv : GibbsFormBounds L v) (hw : GibbsFormBounds L w)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    {β : ℝ} (hβ : 0 < β) (μ μ' : ℝ)
    (hsE : ∀ x, Summable fun i => fd β μ (E.ε i)*‖E.φ i x‖^2)
    (hsF : ∀ x, Summable fun i => fd β μ' (F.ε i)*‖F.φ i x‖^2)
    (hiE : Integrable (fibreDensity β μ E) μcell)
    (hiF : Integrable (fibreDensity β μ' F) μcell)
    (hIvE : Integrable (fun x => |v x| * fibreDensity β μ E x) μcell)
    (hIwE : Integrable (fun x => |w x| * fibreDensity β μ E x) μcell)
    (hIvF : Integrable (fun x => |v x| * fibreDensity β μ' F x) μcell)
    (hIwF : Integrable (fun x => |w x| * fibreDensity β μ' F x) μcell)
    (hVE : Integrable (fun x => v x*fibreDensity β μ E x) μcell)
    (hWE : Integrable (fun x => w x*fibreDensity β μ E x) μcell)
    (hVF : Integrable (fun x => v x*fibreDensity β μ' F x) μcell)
    (hWF : Integrable (fun x => w x*fibreDensity β μ' F x) μcell) :
    0 ≤ (∫ x, (v x-w x+(μ'-μ))*fibreDensity β μ' F x ∂μcell) -
      (∫ x, (v x-w x+(μ'-μ))*fibreDensity β μ E x ∂μcell) := by
  have hEF := fibre_gibbs_gap_of_bounds hv hw hκ E F hβ μ μ' hsF hIvF hIwF
  have hFE := fibre_gibbs_gap_of_bounds hw hv hκ F E hβ μ' μ hsE hIwE hIvE
  have hmassE := (fibre_density_hasSum_mass E β μ hsE hiE).tsum_eq
  have hmassF := (fibre_density_hasSum_mass F β μ' hsF hiF).tsum_eq
  rw [hmassE] at hFE
  rw [hmassF] at hEF
  rw [(integral_shift_pairing v w _ (μ'-μ) hVF hWF hiF).2,
    (integral_shift_pairing v w _ (μ'-μ) hVE hWE hiE).2]
  linarith

/-- The sum of the two Gibbs gaps is a single density-defined nonnegative
quantity. All four potential pairings and both density masses are integrable. -/
theorem symmetric_gibbs_strict_of_bounds {L : Lattice}
    {v w : Cell → ℝ} (hv : GibbsFormBounds L v) (hw : GibbsFormBounds L w)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    {β : ℝ} (hβ : 0 < β) (μ μ' : ℝ)
    (hsE : ∀ x, Summable fun i => fd β μ (E.ε i)*‖E.φ i x‖^2)
    (hsF : ∀ x, Summable fun i => fd β μ' (F.ε i)*‖F.φ i x‖^2)
    (hiE : Integrable (fibreDensity β μ E) μcell)
    (hiF : Integrable (fibreDensity β μ' F) μcell)
    (hIvE : Integrable (fun x => |v x| * fibreDensity β μ E x) μcell)
    (hIwE : Integrable (fun x => |w x| * fibreDensity β μ E x) μcell)
    (hIvF : Integrable (fun x => |v x| * fibreDensity β μ' F x) μcell)
    (hIwF : Integrable (fun x => |w x| * fibreDensity β μ' F x) μcell)
    (hVE : Integrable (fun x => v x*fibreDensity β μ E x) μcell)
    (hWE : Integrable (fun x => w x*fibreDensity β μ E x) μcell)
    (hVF : Integrable (fun x => v x*fibreDensity β μ' F x) μcell)
    (hWF : Integrable (fun x => w x*fibreDensity β μ' F x) μcell)
    (htE : Summable fun i => fd β μ (E.ε i)) (htF : Summable fun i => fd β μ' (F.ε i))
    (hne : occupationOperator (hilbertBasis E) (fun i => fd β μ (E.ε i)) htE ≠
      occupationOperator (hilbertBasis F) (fun i => fd β μ' (F.ε i)) htF) :
    0 < (∫ x, (v x-w x+(μ'-μ))*fibreDensity β μ' F x ∂μcell) -
      (∫ x, (v x-w x+(μ'-μ))*fibreDensity β μ E x ∂μcell) := by
  have hEF := fibre_gibbs_gap_strict_of_bounds hv hw hκ E F hβ μ μ' hsF hIvF hIwF htE htF hne
  have hFE := fibre_gibbs_gap_of_bounds hw hv hκ F E hβ μ' μ hsE hIwE hIvE
  have hmassE := (fibre_density_hasSum_mass E β μ hsE hiE).tsum_eq
  have hmassF := (fibre_density_hasSum_mass F β μ' hsF hiF).tsum_eq
  rw [hmassE] at hFE
  rw [hmassF] at hEF
  rw [(integral_shift_pairing v w _ (μ'-μ) hVF hWF hiF).2,
    (integral_shift_pairing v w _ (μ'-μ) hVE hWE hiE).2]
  linarith

/-- Gauge uniqueness from two existing Bloch representations. The paired Gibbs
defect is defined by the jointly integrable densities, so no coordinate
measurability of eigenvalues/orbitals or separate grand potentials is assumed. -/
theorem bloch_gauge_uniqueness_of_bounds {L : Lattice}
    {β : ℝ} (hβ : 0 < β) {ρ v w : Cell → ℝ} {μ μ' : ℝ}
    (hρ : MemLp ρ ∞ μcell) (hv : GibbsFormBounds L v) (hw : GibbsFormBounds L w)
    (B : BlochFDRep L β μ v ρ) (F : BlochFDRep L β μ' w ρ) :
    (fun x => v x-μ) =ᵐ[μcell] fun x => w x-μ' := by
  have hiv := kato_integrable L hv.kato
  have hiw := kato_integrable L hw.kato
  let δ : Cell → ℝ := fun x => v x-w x+(μ'-μ)
  have hiδ : Integrable δ μcell := (hiv.sub hiw).add (integrable_const (μ'-μ))
  have jvB := bloch_density_mul_integrable B hρ hiv
  have jwB := bloch_density_mul_integrable B hρ hiw
  have jvF := bloch_density_mul_integrable F hρ hiv
  have jwF := bloch_density_mul_integrable F hρ hiw
  have javB := bloch_density_mul_integrable B hρ hiv.norm
  have jawB := bloch_density_mul_integrable B hρ hiw.norm
  have javF := bloch_density_mul_integrable F hρ hiv.norm
  have jawF := bloch_density_mul_integrable F hρ hiw.norm
  have jδB := bloch_density_mul_integrable B hρ hiδ
  have jδF := bloch_density_mul_integrable F hρ hiδ
  let D : (Fin 3 → ℝ) → ℝ := fun κ =>
    (∫ x, δ x*fibreDensity β μ' (F.E κ) x ∂μcell) -
    (∫ x, δ x*fibreDensity β μ (B.E κ) x ∂μcell)
  have hiD : Integrable D (volume.restrict BZ) :=
    jδF.integral_prod_left.sub jδB.integral_prod_left
  have hDz : (∫ κ in BZ, D κ) = 0 := by
    have hh := bloch_density_difference_integral F B hρ hiδ
    rw [integral_sub jδF jδB, integral_prod _ jδF, integral_prod _ jδB] at hh
    have hsub := integral_sub jδF.integral_prod_left jδB.integral_prod_left
    change (∫ κ in BZ, D κ) = _ at hsub
    exact hsub.trans hh
  have hgood : ∀ᵐ κ ∂volume.restrict BZ, κ ∈ BZ ∧
      Integrable (fibreDensity β μ (B.E κ)) μcell ∧
      Integrable (fibreDensity β μ' (F.E κ)) μcell ∧
      Integrable (fun x => |v x| * fibreDensity β μ (B.E κ) x) μcell ∧
      Integrable (fun x => |w x| * fibreDensity β μ (B.E κ) x) μcell ∧
      Integrable (fun x => |v x| * fibreDensity β μ' (F.E κ) x) μcell ∧
      Integrable (fun x => |w x| * fibreDensity β μ' (F.E κ) x) μcell ∧
      Integrable (fun x => v x*fibreDensity β μ (B.E κ) x) μcell ∧
      Integrable (fun x => w x*fibreDensity β μ (B.E κ) x) μcell ∧
      Integrable (fun x => v x*fibreDensity β μ' (F.E κ) x) μcell ∧
      Integrable (fun x => w x*fibreDensity β μ' (F.E κ) x) μcell := by
    filter_upwards [ae_restrict_mem (show MeasurableSet BZ by
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      B.integrable.prod_right_ae,F.integrable.prod_right_ae,
      javB.prod_right_ae,jawB.prod_right_ae,javF.prod_right_ae,jawF.prod_right_ae,
      jvB.prod_right_ae,jwB.prod_right_ae,jvF.prod_right_ae,jwF.prod_right_ae]
      with κ hκ hB hF havB hawB havF hawF hvB hwB hvF hwF
    exact ⟨hκ,hB,hF,havB,hawB,havF,hawF,hvB,hwB,hvF,hwF⟩
  have hnon : 0 ≤ᵐ[volume.restrict BZ] D := by
    filter_upwards [hgood] with κ hg
    rcases hg with ⟨hκ,hB,hF,havB,hawB,havF,hawF,hvB,hwB,hvF,hwF⟩
    exact symmetric_gibbs_of_bounds hv hw hκ (B.E κ) (F.E κ) hβ μ μ'
      (B.summable κ hκ) (F.summable κ hκ) hB hF havB hawB havF hawF hvB hwB hvF hwF
  have hAEz := (integral_eq_zero_iff_of_nonneg_ae hnon hiD).mp hDz
  have : NeZero (volume.restrict BZ) := ⟨by
    intro hh
    have hm := congrArg (fun ν : Measure (Fin 3 → ℝ) => ν univ) hh
    simp [volume_BZ] at hm⟩
  obtain ⟨κ,hz,hg⟩ := (hAEz.and hgood).exists
  rcases hg with ⟨hκ,hB,hF,havB,hawB,havF,hawF,hvB,hwB,hvF,hwF⟩
  have htB := (hv.occupation hκ (B.E κ) hβ μ).1
  have htF := (hw.occupation hκ (F.E κ) hβ μ').1
  apply kato_potential_eq_of_fd_operator_eq (B.E κ) (F.E κ) hv.kato hw.kato hβ htB htF
  by_contra hne
  have hp := symmetric_gibbs_strict_of_bounds hv hw hκ (B.E κ) (F.E κ) hβ μ μ'
    (B.summable κ hκ) (F.summable κ hκ) hB hF havB hawB havF hawF hvB hwB hvF hwF htB htF hne
  change D κ = 0 at hz
  change 0 < D κ at hp
  linarith

theorem kato_bloch_gauge_uniqueness {L : Lattice}
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    {β : ℝ} (hβ : 0 < β) {ρ v w : Cell → ℝ} {μ μ' : ℝ}
    (hρ : MemLp ρ ∞ μcell) (hv : ThermalCrystals.Kato L v) (hw : ThermalCrystals.Kato L w)
    (B : BlochFDRep L β μ v ρ) (F : BlochFDRep L β μ' w ρ) :
    (fun x => v x-μ) =ᵐ[μcell] fun x => w x-μ' :=
  bloch_gauge_uniqueness_of_bounds hβ hρ (GibbsFormBounds.of_kato hInput hv) (GibbsFormBounds.of_kato hInput hw)
    B F

/-- The fixed R1.4 node, conditional only on the cited original Euclidean Kato
input. No periodic form-bound hypothesis is used. -/
theorem r1Uniqueness_kato (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    {β : ℝ} (hβ : 0 < β) : R1Uniqueness L β := by
  intro ρ v w μ μ' hfloor hρ hv hw hB hF
  obtain ⟨B⟩ := hB
  obtain ⟨F⟩ := hF
  exact kato_bloch_gauge_uniqueness hInput hβ hρ hv hw B F
end ThermalCrystals.Uniqueness
