import ThermalCrystals.ContinuumTargetEnergyTest
import ThermalCrystals.ContinuumTargetMomentMajorant

/-! Uniform strong L² control on the signed spatial energy of the exact
physical FD state. An integrated continuous representative is identified
by continuous cell tests of the original spectral equation. -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open Uniqueness

/-- The reciprocal integral is normalized and spatial eigenvectors are
normalized in cell Haar measure. The primitive volume therefore multiplies
the physical energy density on the right. -/
def IsEnergyReadout {L : Lattice} {β μ : ℝ} {v d : Cell → ℝ} (B : BlochFDRep L β μ v d)
    (e : C(Cell,ℝ)) : Prop := ∀ u : C(Cell,ℝ),
    let test k := ∫ x, u x * (∑' i, (fd β μ ((B.E k).ε i) * (B.E k).ε i)*‖(B.E k).φ i x‖^2) ∂μcell
    IntegrableOn test BZ ∧ (∫ k in BZ, test k) = L.vol * ∫ x, u x*e x ∂μcell

/-- The signed readout has a common L² bound on represented targets,
including along cooling. The second-moment majorant is constructed from
the target, so no eigenvalue labeling in reciprocal space is required. -/
theorem exact_target_energy_density (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∃ C ≥ (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v d l : Cell → ℝ}, MemLp v 2 μcell →
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ (B : BlochFDRep L β 0 v d) (e : C(Cell,ℝ)), IsEnergyReadout B e →
      (∫ x, (e x)^2 ∂cellMeasure L) ≤ C := by
  obtain ⟨A,hA,bound⟩ := exact_target_square_trace L (M:=M) (K:=K) hb hm
  refine ⟨|M| * A,mul_nonneg (abs_nonneg _) hA,fun {β} hbβ {v d l} hv hl hbox hK B e read => ?_⟩
  have hM : 0 < M := hm.trans_le ((hbox 0).1.trans (hbox 0).2)
  obtain ⟨G,iG,hG,major⟩ := bound hbβ hv hl hbox hK B
  let u : C(Cell,ℝ) := M⁻¹ • e
  let q := fun x => (u x)^2
  have hq : Integrable q μcell := ((u.continuous.pow 2).memLp_of_hasCompactSupport
    (p:=1) (μ:=μcell) (HasCompactSupport.of_compactSpace _)).integrable (by norm_num)
  have htop : MemLp d ∞ μcell := memLp_top_of_bound hl.1.aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hm.trans_le (hbox x).1).le]; exact (hbox x).2)
  have den := bloch_density_mul_integrable B htop hq
  let t k := ∫ x, u x*(∑' i, (fd β 0 ((B.E k).ε i)*(B.E k).ε i)*‖(B.E k).φ i x‖^2) ∂μcell
  let r k := ∫ x, q x*fibreDensity β 0 (B.E k) x ∂μcell
  have test := read u
  have it : IntegrableOn t BZ := test.1
  have ir : IntegrableOn r BZ := den.integral_prod_left
  have h : ∀ᵐ k ∂volume.restrict BZ, 2*t k ≤ r k + G k := by
    filter_upwards [ae_restrict_mem measurableSet_BZ] with k hk
    have ss := (GibbsFormBounds.of_memLp_two hv).occupation hk (B.E k) (hb.trans_le hbβ) 0
    have h1 : Summable fun i => |fd β 0 ((B.E k).ε i)*(B.E k).ε i| := by
      simpa only [mul_comm] using ss.2.1.abs
    have hs := fibre_energy_test (B.E k) (fun i => (fd_pos ..).le) ss.1 h1 (major k hk).1 u
    exact hs.trans (add_le_add_right (major k hk).2 _)
  have H := integral_mono_ae (it.const_mul 2) (ir.add iG) h
  change (∫ k in BZ, 2*t k) ≤ ∫ k in BZ, r k + G k at H
  have qid : (∫ k in BZ, r k) = L.vol*(∫ x, q x*d x ∂μcell) :=
    (integral_prod _ den).symm.trans (bloch_density_mul_integral B htop hq)
  rw [integral_const_mul,show (∫ k in BZ, t k) = _ from test.2,integral_add ir iG,qid] at H
  have qr := (memLp_one_iff_integrable.mpr hq).integrable_mul htop
  have upper := integral_mono qr (hq.mul_const M) (fun x => mul_le_mul_of_nonneg_left (hbox x).2 (sq_nonneg _))
  have eu : (∫ x, u x*e x ∂μcell) = M⁻¹*∫ x, (e x)^2 ∂μcell := by
    rw [←integral_const_mul]; apply integral_congr_ae; filter_upwards with x
    change (M⁻¹*e x)*e x = M⁻¹*(e x)^2; ring
  have qu : (∫ x, q x*M ∂μcell) = M⁻¹*∫ x, (e x)^2 ∂μcell := by
    rw [←integral_const_mul]; apply integral_congr_ae; filter_upwards with x
    change (M⁻¹*e x)^2*M = M⁻¹*(e x)^2; field_simp
  rw [eu] at H
  rw [qu] at upper
  change (∫ x, q x*d x ∂μcell) ≤ M⁻¹ * ∫ x, (e x)^2 ∂μcell at upper
  have fin : L.vol*(M⁻¹*∫ x, (e x)^2 ∂μcell) ≤ A := by
    linarith only [H,mul_le_mul_of_nonneg_left upper (vol_pos L).le,hG]
  rw [cellMeasure,integral_smul_measure,ENNReal.toReal_ofReal (vol_pos L).le,smul_eq_mul,abs_of_pos hM]
  have := mul_le_mul_of_nonneg_left fin hM.le
  rwa [←mul_assoc, mul_comm M L.vol, mul_assoc, ←mul_assoc M M⁻¹,mul_inv_cancel₀ hM.ne',one_mul] at this

end ThermalCrystals.ContinuumTarget
