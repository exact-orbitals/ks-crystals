import ThermalCrystals.Ground.GenericConormalLocalQuotientEnergy
import ThermalCrystals.Ground.GenericAngularTransverseMask

/-! # The distributional conormal successor in the actual local energy space -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private probe_memLp inner_probe from ThermalCrystals.Ground.GenericConormalFlowDomain
local notation "μ" => (volume : Measure Phys)
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
local notation "K" => Lp H 2 μ

private theorem observe_probe (J : H →L[ℂ] H) {g : Phys → ℝ} (sm : ContDiff ℝ ∞ g) (mg : MemLp g ∞ μ)
    {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a : H) (u : K) :
    ⟪flowProbe hs hc a,TransverseDomain.observe J g mg u⟫_ℂ =
      ⟪flowProbe (hs.mul sm) (hc.mul_right (f' := g)) (J.adjoint a),u⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(probe_memLp hs.continuous hc a).coeFn_toLp,
    (probe_memLp (hs.mul sm).continuous (hc.mul_right (f' := g)) (J.adjoint a)).coeFn_toLp,TransverseDomain.observe_ae J g mg u] with x hp hv hu
  change inner ℂ ((probe_memLp hs.continuous hc a).toLp _ x) (TransverseDomain.observe J g mg u x)=
    inner ℂ ((probe_memLp (hs.mul sm).continuous (hc.mul_right (f' := g)) (J.adjoint a)).toLp _ x) (u x)
  rw [hp,hv,hu]
  simp only [←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_inner_left,Complex.ofReal_mul,map_mul]
  ring

private theorem probes_separate (a b : K) (eq : ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : H),
    inner ℂ a (flowProbe hs hc v)=inner ℂ b (flowProbe hs hc v)) : a=b := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp a).locallyIntegrable (by norm_num)) ((Lp.memLp b).locallyIntegrable (by norm_num))
  intro φ hs hc
  apply ext_inner_left ℂ
  intro v
  have e := congrArg (starRingEnd ℂ) (eq φ hs hc v)
  simp only [inner_conj_symm] at e
  exact (inner_probe a hs.continuous hc v).symm.trans (e.trans (inner_probe b hs.continuous hc v))

/-- Uniform bounds on the genuine masked quotients put the actual masked physical
dilation or rotation of the original H¹ column in the local form graph. Testing
the flow at zero supplies the weak limit; a candidate successor is not needed. -/
theorem masked_energy_domain (V : ConormalGenerator) (E : X →L[ℂ] K)
    (J : H →L[ℂ] H) {χ : Phys → ℝ} (smooth : ContDiff ℝ ∞ χ) (mχ : MemLp χ ∞ μ)
    (u : K) (du : Fin 3 → K) (weak : HasHilbertWeakGradient u (fun j => du j))
    {R : ℝ} (hR : 0≤R) (support : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R → u x=0)
    (t : ℕ → ℝ) (lim : Tendsto t atTop (𝓝[≠] 0)) (q : ℕ → X) {C : ℝ} (cap : ∀ i, ‖q i‖≤C)
    (rep : ∀ i, E (q i)=TransverseDomain.observe J χ mχ (((t i : ℂ)⁻¹) • (V.pullColumn (t i) u-u))) :
    ∃ w : X, ‖w‖≤C ∧ ⇑(E w) =ᵐ[μ] fun x => χ x • J (V.ofGradient (fun i => du i) x) := by
  obtain ⟨d,hd,_⟩ := V.supported_generator hR u du weak support
  let obs := TransverseDomain.observe J χ mχ
  let tests : Set K := {z | ∃ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a : H), z=flowProbe hs hc a}
  have mass (v : K) : V.pullColumn 0 v=v := Lp.ext (by simpa only [flow_zero] using V.pullColumn_ae 0 v)
  have conv (z : K) (hz : z∈tests) : Tendsto (fun i => ⟪E (q i),z⟫_ℂ) atTop (𝓝 ⟪obs d,z⟫_ℂ) := by
    obtain ⟨φ,hs,hc,a,rfl⟩ := hz
    let ψ := φ*χ
    let probe := flowProbe (hs.mul smooth) (hc.mul_right (f' := χ)) (J.adjoint a)
    have h := ((V.flow_probe_deriv 0 u d du weak hd ψ (hs.mul smooth) (hc.mul_right (f' := χ)) (J.adjoint a)).tendsto_slope_zero).comp lim
    change Tendsto (fun i => (t i)⁻¹ • (⟪probe,V.pullColumn (0+t i) u⟫_ℂ-⟪probe,V.pullColumn 0 u⟫_ℂ)) atTop (𝓝 ⟪probe,V.pullColumn 0 d⟫_ℂ) at h
    simp only [zero_add,mass] at h
    have h' : Tendsto (fun i => ⟪flowProbe hs hc a,E (q i)⟫_ℂ) atTop (𝓝 ⟪flowProbe hs hc a,obs d⟫_ℂ) := by
      simp only [rep,obs,observe_probe J smooth mχ hs hc a,inner_smul_right,inner_sub_right]
      simpa only [←Complex.coe_smul,smul_eq_mul,Complex.ofReal_inv] using h
    simpa only [Function.comp_def,inner_conj_symm] using ((Complex.continuous_conj.continuousAt.tendsto).comp h')
  obtain ⟨w,e,h⟩ := energy_domain_of_weak_differences E q (obs d) tests
    (fun a b eq => probes_separate a b (fun φ hs hc x => eq _ ⟨φ,hs,hc,x,rfl⟩)) cap conv
  refine ⟨w,h,?_⟩
  rw [e]
  filter_upwards [TransverseDomain.observe_ae J χ mχ d,hd] with x h₁ h₂
  exact h₁.trans (congrArg (fun f => χ x • J f) h₂)

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
