module

public import ThermalCrystals.PrescribedDensityResolventContraction
public import ThermalCrystals.Uniqueness.FormSpace
public import ThermalCrystals.SpectralLimitShift
public import ThermalCrystals.InverseCompactProducts
public import ThermalCrystals.MeasurableEigen

/-! A uniform bound for the eigenfunctions of all fibres and all potentials in a ball of `L²`. -/

@[expose] public noncomputable section
open MeasureTheory Filter Complex
open scoped NNReal ENNReal InnerProductSpace
namespace ThermalCrystals.ForwardRegularity
open Uniqueness SpectralLimit

/-- The shifted fibre equation has at most one solution in the form domain. -/
theorem shifted_unique (L : Lattice) {v : Cell → ℝ} (hv : MemLp v 2 μcell)
    {κ : Fin 3 → ℝ} {C S : ℝ} (hCS : C < S)
    (hC : ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v κ f f).re)
    {u w : Cell → ℂ} (hu : FormDom v u) (hw : FormDom v w)
    (he : ∀ ψ, FormDom v ψ → form L v κ u ψ + (S:ℂ)*inner2 u ψ =
      form L v κ w ψ + (S:ℂ)*inner2 w ψ) : u =ᵐ[μcell] w := by
  let U : formSpace v hv.aestronglyMeasurable := ⟨u,hu⟩
  let W : formSpace v hv.aestronglyMeasurable := ⟨w,hw⟩
  let d := U-W
  let q := formMap L v κ hv.aestronglyMeasurable + (S:ℂ) • formInner v hv.aestronglyMeasurable
  have hq (a b : formSpace v hv.aestronglyMeasurable) : q a b = form L v κ a b + (S:ℂ)*inner2 a b := by
    change _+(S:ℂ)*formInner _ _ a b = _
    rw [formInner_apply]
    rfl
  have hz : q d d = 0 := by
    change q (U-W) d = 0
    rw [map_sub q U W,LinearMap.sub_apply,sub_eq_zero,hq,hq]
    exact he d d.property
  rw [hq] at hz
  have hr := congrArg Complex.re hz
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] at hr
  have hsmall : (inner2 d d).re ≤ 0 := by
    have hb := hC d d.property
    by_contra! hp
    nlinarith [mul_pos (sub_pos.mpr hCS) hp]
  have hn : ‖d.property.1.1.toLp (d:Cell→ℂ)‖^2 = (inner2 d d).re := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),MeasurableEigen.inner_toLp_eq_inner2]
    rfl
  have hd0 : d.property.1.1.toLp (d:Cell→ℂ) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (d.property.1.1.toLp (d:Cell→ℂ))])
  have hae := d.property.1.1.coeFn_toLp
  rw [hd0] at hae
  filter_upwards [hae, Lp.coeFn_zero (α:=Cell) (E:=ℂ) (p:=2) (μ:=μcell)] with z hz h0
  change _ = u z-w z at hz
  exact sub_eq_zero.mp (hz.symm.trans h0)

theorem bounded_weak_eigen (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    {v : Cell → ℝ} (hv : MemLp v 2 μcell) {C S : ℝ} (hS : 1 ≤ S) (hCS : C < S)
    (hC : ∀ f, FormDom v f → -C*(inner2 f f).re ≤ (form L v κ f f).re)
    (R : Hilb →L[ℂ] Bdd)
    (hm : ∀ (x : Hilb) n, coeff (R x) n = (((L.kin κ n+S)⁻¹:ℝ):ℂ)*coeff x n)
    (hRV : ‖R‖*‖potMul hv‖ ≤ 1/2) {φ : Cell → ℂ} {ε : ℝ}
    (he : IsWeakEigen L v κ φ ε) :
    ∀ᵐ z ∂μcell, ‖φ z‖ ≤ 2*‖R‖*(S+|ε|)*‖cellToLp he.1.1.1‖ := by
  let g := ((ε+S:ℝ):ℂ) • cellToLp he.1.1.1
  obtain ⟨y,hy,hyN⟩ := fixedPoint_solution R (potMul hv) hRV g
  obtain ⟨hyD,hweak⟩ := weak_of_fixedPoint L hκ hv hS R hm g y hy
  have hae : φ =ᵐ[μcell] (y:Cell→ℂ) := by
    apply shifted_unique L hv hCS hC he.1 hyD
    intro ψ hψ
    rw [he.2 _ hψ,hweak _ hψ,SpectralLimit.inner2_coeLp_eq_integral _ hψ.1.1]
    change _ = inner ℂ (_ • _) _
    rw [inner_smul_left,Complex.conj_ofReal,←MeasurableEigen.inner_toLp_eq_inner2 he.1.1.1 hψ.1.1]
    simp only [cellToLp,Complex.ofReal_add,add_mul]
  have hb := ae_le_lpNorm_exponent_top (Lp.memLp y)
  have hn : lpNorm (y:Cell→ℂ) ∞ μcell = ‖y‖ := by
    rw [← toReal_eLpNorm, Lp.norm_def]
  have hg : ‖g‖ ≤ (S+|ε|)*‖cellToLp he.1.1.1‖ := by
    rw [show g = _ from rfl, norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by simpa [abs_of_nonneg (by linarith : 0≤S),add_comm S] using abs_add_le ε S) (norm_nonneg _)
  filter_upwards [hae,hb] with z hzy hzb
  rw [hzy]
  rw [hn] at hzb
  exact (hzb.trans hyN).trans (by rw [mul_assoc (2*‖R‖)]; exact mul_le_mul_of_nonneg_left hg (by positivity))

/-- `|φ| ≤ K (1 + |ε|) ‖φ‖₂` for every eigenfunction, with one constant for the zone and for all
potentials with `‖v‖₂ ≤ W`. -/
theorem weak_eigen_ball_bound (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ K > (0:ℝ), ∀ {v : Cell → ℝ}, MemLp v 2 μcell → lpNorm v 2 μcell ≤ W →
      ∀ κ : BZ, ∀ {φ : Cell → ℂ} {ε : ℝ}
      (he : IsWeakEigen L v κ.val φ ε),
      ∀ᵐ z ∂μcell, ‖φ z‖ ≤ K*(1+|ε|)*‖cellToLp he.1.1.1‖ := by
  obtain ⟨C,_,hC⟩ := l2_ball_common_shift L hW
  let d := (2*(1+W))⁻¹
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨S,hCS,hS,hR⟩ := ((eventually_gt_atTop C).and (eventually_norm_freeResolventTop_lt L hd)).exists
  have hSP : 0 < S := by linarith
  refine ⟨2*d*S,by positivity,fun {v} hv hvW κ {φ} {ε} he => ?_⟩
  let R := freeResolventTop L κ S hS
  have hn : ‖R‖ ≤ d := (hR κ).le
  have hRV : ‖R‖*‖potMul hv‖ ≤ 1/2 := by
    refine (mul_le_mul hn ((potMul_norm_le hv).trans hvW) (norm_nonneg _) hd.le).trans ?_
    change (2*(1+W))⁻¹ * W ≤ _
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hsemi (f : Cell → ℂ) (hf : FormDom v f) : -C*(inner2 f f).re ≤ (form L v κ.val f f).re := by
    have hnon : 0 ≤ (inner2 f f).re := by rw [inner2_self_re hf.1.1]; exact integral_nonneg fun _ => sq_nonneg _
    have henergy : 0 ≤ fourierEnergy f := tsum_nonneg fun _ => by positivity
    linarith [hC v hv hvW κ.val κ.property f hf.1, mul_nonneg (half_pos (kinCoercConst_pos L)).le henergy]
  have hb := bounded_weak_eigen L κ.property hv hS hCS hsemi R
    (freeResolventTop_coeff L κ S hS) hRV he
  filter_upwards [hb] with z hz
  apply hz.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hs : S+|ε| ≤ S*(1+|ε|) := by nlinarith [mul_nonneg (sub_nonneg.mpr hS) (abs_nonneg ε)]
  calc
    _ ≤ 2*d*(S+|ε|) := by gcongr
    _ ≤ 2*d*(S*(1+|ε|)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end ThermalCrystals.ForwardRegularity
