module

public import ThermalCrystals.DiagonalFormConvergence
public import ThermalCrystals.SpectralLimitLpShift
public import ThermalCrystals.SpectralLimitResolventComparison
public import ThermalCrystals.SpectralLimitKinetic
public import ThermalCrystals.ResolventCalculus

/-! Norm continuity of the resolvents and of the Fermi–Dirac operators of the Bloch fibres in the
potential, with weak `L²` convergence, and in the quasimomentum. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit

/-- There is a shift `S` for all potentials in an `L²` ball such that the resolvents `(H + S)⁻¹`
converge in norm when the potentials converge weakly and the quasimomenta converge. -/
theorem joint_fibre_resolvent (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ S > (0:ℝ), ∀ {v : Cell → ℝ} {vs : ℕ → Cell → ℝ}
      (κs : ℕ → BZ) (κ : BZ) (E : ∀ n, Eigenbasis L (vs n) (κs n).val)
      (F : Eigenbasis L v κ.val),
      (∀ n, eLpNorm (vs n) 2 μcell ≤ ENNReal.ofReal W) →
      eLpNorm v 2 μcell ≤ ENNReal.ofReal W →
      (∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun n => ∫ x, vs n x*f x ∂μcell)
        atTop (𝓝 (∫ x, v x*f x ∂μcell))) → Tendsto κs atTop (𝓝 κ) →
      ∃ (gE : ∀ n i, 1 ≤ (E n).ε i+S) (gF : ∀ i, 1 ≤ F.ε i+S),
        Tendsto (fun n => spectralResolvent (E n) S (gE n)) atTop (𝓝 (spectralResolvent F S gF)) := by
  obtain ⟨S,hS,co⟩ := lp_ball_common_shift L (p := 2) (by norm_num) hW
  refine ⟨S,hS,?_⟩
  intro v vs κs κ E F hs hv weak wk
  let a := kinCoercConst L / 2
  have ha : 0 < a := half_pos (kinCoercConst_pos L)
  let B := 4/a
  have hB : 0 < B := by dsimp only [B]; positivity
  have bs n := co (vs n) (by simpa using hs n) (κs n).val (κs n).property
  have bv := co v (by simpa using hv) κ.val κ.property
  have cs n : CoerciveShift L (vs n) (κs n).val a S := fun f hf => (bs n f hf).2
  have cv : CoerciveShift L v κ.val a S := fun f hf => (bv f hf).2
  have ms n : MemLp (vs n) 2 μcell := (hs n).trans_lt ENNReal.ofReal_lt_top
  have mv : MemLp v 2 μcell := hv.trans_lt ENNReal.ofReal_lt_top
  refine ⟨fun n => shifted_gap (E n) ha.le (cs n),shifted_gap F ha.le cv,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let z := ε/(4*B)
  have hz : 0 < z := by dsimp [z]; positivity
  have wave : Tendsto (fun n => kineticLipschitz L*‖(κs n).val-κ.val‖) atTop (𝓝 0) := by
    have k := (continuous_subtype_val.tendsto κ).comp wk
    simpa using ((k.sub_const κ.val).norm.const_mul (kineticLipschitz L))
  have forms := eventually_form_sub_lt_on_h1_ball (p := 2) (r := 2) (a := fun _ _ => 0)
    (a₀ := fun _ => 0) (b := vs) (b₀ := v) (C := W) (by norm_num) (by norm_num)
    (fun _ => MemLp.zero) MemLp.zero (by simp) (by simpa using ms) (by simpa using mv)
    (by simpa using hs) (by simpa using hv) (by norm_num; exact weak) L hz
  filter_upwards [forms,wave.eventually_lt_const hz] with n hn hk
  have compare : ∀ f g : Cell → ℂ, MemH1 f → MemH1 g → fourierEnergy f ≤ 1 → fourierEnergy g ≤ 1 →
      ‖form L (vs n) (κs n).val f g-form L v κ.val f g‖ ≤ 2*z := by
    intro f g hf hg hf1 hg1
    have h₁ : ‖form L (vs n) (κs n).val f g-form L v (κs n).val f g‖ < z := by
      simpa only [zero_add,fourierEnergy,fourierEnergy] using hn (κs n).val f g hf hg hf1 hg1
    have h₂ := form_quasimomentum_sub_le L v (κs n).property κ.property hf hg
    change _ ≤ kineticLipschitz L*‖(κs n).val-κ.val‖/2*(fourierEnergy f+fourierEnergy g) at h₂
    have D : 0 ≤ kineticLipschitz L := by dsimp [kineticLipschitz]; positivity
    have u := mul_le_mul_of_nonneg_left (add_le_add hf1 hg1)
      (show 0 ≤ kineticLipschitz L*‖(κs n).val-κ.val‖/2 by positivity)
    have tri := norm_sub_le_norm_sub_add_norm_sub (form L (vs n) (κs n).val f g)
      (form L v (κs n).val f g) (form L v κ.val f g)
    linarith only [h₁,h₂,hk,u,tri]
  have H := spectralResolvent_sub_le (E n) F (ms n).aestronglyMeasurable mv.aestronglyMeasurable
    (fun f hf => (bs n f hf).1) (fun f hf => (bv f hf).1) ha
    (show 0 ≤ B*(2*z) by positivity) (cs n) cv (form_sub_le_on_ball hB compare)
  rw [dist_eq_norm]
  refine H.trans_lt ?_
  dsimp only [z]
  field_simp
  nlinarith only [mul_pos hB hε]

/-- Under the same convergence, the Fermi–Dirac operators converge in norm. -/
theorem joint_fibre_fd {L : Lattice} {β μ W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W)
    {v : Cell → ℝ} {vs : ℕ → Cell → ℝ} {κs : ℕ → BZ} {κ : BZ}
    (E : ∀ n, Eigenbasis L (vs n) (κs n).val) (F : Eigenbasis L v κ.val)
    (sE : ∀ n, Summable fun i => fd β μ ((E n).ε i)) (sF : Summable fun i => fd β μ (F.ε i))
    (hs : ∀ n, eLpNorm (vs n) 2 μcell ≤ ENNReal.ofReal W)
    (hv : eLpNorm v 2 μcell ≤ ENNReal.ofReal W)
    (weak : ∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun n => ∫ x, vs n x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell))) (wk : Tendsto κs atTop (𝓝 κ)) :
    Tendsto (fun n => (fdMatrix β μ (E n) (sE n)).operator) atTop (𝓝 (fdMatrix β μ F sF).operator) := by
  obtain ⟨S,_,shift⟩ := joint_fibre_resolvent L hW
  obtain ⟨gE,gF,hR⟩ := shift κs κ E F hs hv weak wk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,modulus⟩ := fdOperator_modulus_of_shiftedResolvent hβ μ S ε hε
  filter_upwards [Metric.tendsto_nhds.mp hR r hr] with n hn
  simpa only [dist_eq_norm] using modulus (E n) F (sE n) sF (gE n) gF
    (by simpa only [dist_eq_norm] using hn)

/-- For a fixed potential, the Fermi–Dirac operator is continuous in the quasimomentum. -/
theorem continuous_fibre_fd {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : Cell → ℝ}
    (hv : MemLp v 2 μcell) (E : ∀ k : BZ, Eigenbasis L v k.val)
    (sum : ∀ k, Summable fun i => fd β μ ((E k).ε i)) :
    Continuous (fun k => (fdMatrix β μ (E k) (sum k)).operator) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro ks wk
  exact joint_fibre_fd (W := lpNorm v 2 μcell) hβ lpNorm_nonneg (fun n => E (ks n)) (E k)
    (fun n => sum (ks n)) (sum k) (fun _ => (ofReal_lpNorm hv).ge) (ofReal_lpNorm hv).ge
    (fun _ _ => tendsto_const_nhds) wk

end ThermalCrystals.PrescribedDensity
