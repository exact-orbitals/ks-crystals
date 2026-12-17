import ThermalCrystals.SharedWardShortPairForce
import ThermalCrystals.SharedWardShortKernel

/-! # Short pair Ward rows as the expected singular force at the tag (S2)

On a supercell whose centered chart contains the support of the short Newton
defect, every ordered pair term of the pair energy of the periodized short
kernel `greenPeriodize S (shortKernel η)` is rewritten, through the ported
weak first variation `periodic_short_pair_ward`, as minus the expectation of
the signed singular pair force at the moving tag. Summing over pairs, the Ward
integrand of the short pair energy at tag `t` equals minus the expectation of
`shortPairMark S η t`, the total signed short force acting on particle `t`. -/
noncomputable section
open MeasureTheory Set Complex Filter Topology Metric
open scoped ComplexConjugate ENNReal
namespace ThermalCrystals.SharedWard
variable {N : ℕ}

open private greenPeriodize_integrable shortKernel_smeared_smooth from ThermalCrystals.GreenSmearing

/-- The signed short Newton force on the tag `t`: the periodized Cartesian
derivative of the short kernel, summed over every ordered pair containing `t`
with the sign of `t`'s endpoint. -/
def shortPairMark (S : Lattice) (η : Phys → ℝ) (t : Fin N) (q : SectorConfig N) : Phys :=
  WithLp.toLp 2 (fun e => ∑ p : Fin N, ∑ b ∈ Finset.Iio p, pairSign p b t *
    periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1))
      ((q p).1-(q b).1))

theorem shortPairMark_apply (S : Lattice) (η : Phys → ℝ) (t : Fin N) (q : SectorConfig N) (e : Fin 3) :
    shortPairMark S η t q e = ∑ p : Fin N, ∑ b ∈ Finset.Iio p, pairSign p b t *
      periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1))
        ((q p).1-(q b).1) := rfl

theorem short_tsupport (hN : NewtonEnclosedMassLaw) {R : ℝ} {η : Phys → ℝ} (hη : GreenSmear R η) :
    tsupport (shortKernel η) ⊆ closedBall (0:Phys) (2*R) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hx (shortKernel_zero_outside hN hη h.le)

/-- Chart values of the periodized short kernel and of its derivatives. -/
theorem short_chart_values (S : Lattice) (b : Fin 3 → ℝ) (hN : NewtonEnclosedMassLaw)
    {R : ℝ} {η : Phys → ℝ} (hη : GreenSmear R η)
    (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b) (θ : Cell) (v : Phys) :
    periodizedSmear S (shortKernel η) θ = shortKernel η (hardyChartPosition S b θ) ∧
    periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z v) θ =
      fderiv ℝ (shortKernel η) (hardyChartPosition S b θ) v := by
  have supp := short_tsupport hN hη
  exact ⟨periodized_chart_value S b (supp.trans inside) θ,
    periodized_chart_value S b (((tsupport_fderiv_apply_subset (f:=shortKernel η) ℝ v).trans supp).trans inside) θ⟩

theorem shortKernel_measurable {R : ℝ} {η : Phys → ℝ} (hη : GreenSmear R η) :
    Measurable (shortKernel η) :=
  measurable_norm.inv.sub (shortKernel_smeared_smooth hη).continuous.measurable

/-- The short kernel is a compactly supported integrable function whose
lattice periodization is integrable and agrees a.e. with its chart form. -/
theorem short_periodizations_ae (S : Lattice) (b : Fin 3 → ℝ) (hN : NewtonEnclosedMassLaw)
    {R : ℝ} {η : Phys → ℝ} (hη : GreenSmear R η)
    (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b) :
    greenPeriodize S (shortKernel η) =ᵐ[μcell] periodizedSmear S (shortKernel η) := by
  have hi := shortKernel_integrable hN hη
  have hm := shortKernel_measurable hη
  have hc : HasCompactSupport (shortKernel η) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Phys) (2*R))
      (subset_tsupport _ |>.trans (short_tsupport hN hη))
  exact PhysicalBoundary.greenPeriodize_ae_periodizedSmear S b hi hm hc
    ((short_tsupport hN hη).trans inside) (greenPeriodize_integrable S hc hi)

/-- One ordered pair term: integrability of both sides and the weak first
variation, starting from the `greenPeriodize` form of the short kernel. -/
theorem short_pair_term (S : Lattice) (b : Fin 3 → ℝ) (hN : NewtonEnclosedMassLaw)
    {R : ℝ} {η : Phys → ℝ} (hη : GreenSmear R η)
    (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b)
    (p c t : Fin N) (ne : c ≠ p) (e : Fin 3) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    let δ (q : SectorConfig N) := (q p).1-(q c).1
    let D := WardPilot.first S u t e
    let G := greenPeriodize S (shortKernel η)
    let P := periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1))
    Integrable (fun q => (G (δ q):ℂ)*tagMode t k q*(I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+
        conj (D q)*u q+conj (u q)*D q)) (fermionConfigMeasure S N) ∧
    Integrable (fun q => (P (δ q):ℂ)*tagMode t k q*(conj (u q)*u q)) (fermionConfigMeasure S N) ∧
    (∫ q, (G (δ q):ℂ)*tagMode t k q*(I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+
        conj (D q)*u q+conj (u q)*D q) ∂fermionConfigMeasure S N) = -(pairSign p c t:ℂ)*
      (∫ q, (P (δ q):ℂ)*tagMode t k q*(conj (u q)*u q) ∂fermionConfigMeasure S N) := by
  intro δ D G P
  let μ := fermionConfigMeasure S N
  let pc := hardyChartPosition S b
  let z q := pc (δ q)
  let V := periodizedSmear S (shortKernel η)
  let X q := I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+conj (D q)*u q+conj (u q)*D q
  have mp := (measurePreserving_hardyChartPosition S b).measurable
  have mδ : Measurable δ := by dsimp only [δ]; fun_prop
  have mz : Measurable z := mp.comp mδ
  have qm : QuasiMeasurePreserving δ μ μcell := by
    cases N with
    | zero => exact p.elim0
    | succ n =>
      obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ne
      exact PhysicalBoundary.exterior_centered_tag S p (fun q => (q a).1) (measurable_fst.comp (measurable_pi_apply a))
  have nz : ∀ᵐ q ∂μ, z q≠0 := by
    have off : ∀ᵐ x ∂μcell, x≠(0:Cell) := by simpa only [ae_iff,not_not,ofPred_eq_eq_singleton] using MeasurableEigen.cell_singleton 0
    filter_upwards [qm.ae off] with q hq
    intro zero
    have h := (chart_relative_inverse S b).2 (δ q)
    rw [show hardyChartPosition S b (δ q)=0 from zero] at h
    apply hq
    rw [←h]
    change toCell (S.A⁻¹.mulVec 0)=0
    rw [Matrix.mulVec_zero]
    rfl
  have gv : (fun q => G (δ q)) =ᵐ[μ] fun q => V (δ q) :=
    qm.ae_eq_comp (short_periodizations_ae S b hN hη inside)
  have val (q) : V (δ q) = shortKernel η (z q) ∧
      P (δ q) = fderiv ℝ (shortKernel η) (z q) (EuclideanSpace.single e 1) :=
    short_chart_values S b hN hη inside (δ q) (EuclideanSpace.single e 1)
  have vm := relative_potential_column S p c ne u hu mp.norm.inv (chart_inverse_distance S b)
  change MemLp (fun q => ‖z q‖⁻¹*‖u q‖) 2 μ at vm
  have um := Lp.memLp u
  have dm := Lp.memLp D
  have tm : AEStronglyMeasurable (tagMode (N:=N) t k) μ := (tagMode_continuous _ _).aestronglyMeasurable
  have u0 := um.aestronglyMeasurable
  have d0 := dm.aestronglyMeasurable
  have mX : AEStronglyMeasurable X μ :=
    ((aestronglyMeasurable_const.mul (u0.star.mul u0)).add (d0.star.mul u0)).add (u0.star.mul d0)
  have mK : Measurable fun q => shortKernel η (z q) := (shortKernel_measurable hη).comp mz
  have mF : Measurable fun q => fderiv ℝ (shortKernel η) (z q) (EuclideanSpace.single e 1) :=
    (measurable_fderiv_apply_const ℝ (shortKernel η) _).comp mz
  -- the potential side
  have intV : Integrable (fun q => (V (δ q):ℂ)*tagMode t k q*X q) μ := by
    let cc := ‖I*(S.momentum 0 k e:ℂ)‖
    have int := ((vm.integrable_mul um.norm).const_mul cc).add ((vm.integrable_mul dm.norm).const_mul 2)
    have meas : AEStronglyMeasurable (fun q => (V (δ q):ℂ)*tagMode t k q*X q) μ := by
      simp only [(val _).1]
      exact ((Complex.continuous_ofReal.measurable.comp mK).aestronglyMeasurable.mul tm).mul mX
    apply int.mono' meas
    filter_upwards [nz] with q hq
    have hb := shortKernel_bounds hN hη hq
    have hK : ‖(V (δ q):ℂ)‖ ≤ ‖z q‖⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, (val q).1, abs_of_nonneg hb.1]
      exact hb.2
    have b₁ := norm_add_le (I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)) (conj (D q)*u q)
    have b₂ := norm_add_le (I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q) + conj (D q)*u q) (conj (u q)*D q)
    have hX : ‖X q‖ ≤ cc*(‖u q‖*‖u q‖)+‖D q‖*‖u q‖+‖u q‖*‖D q‖ := by
      simpa only [X,norm_mul,norm_conj,cc] using b₂.trans (add_le_add b₁ le_rfl)
    rw [norm_mul, norm_mul, tagMode, norm_mFourier_apply, mul_one]
    calc ‖(V (δ q):ℂ)‖*‖X q‖ ≤ ‖z q‖⁻¹*(cc*(‖u q‖*‖u q‖)+‖D q‖*‖u q‖+‖u q‖*‖D q‖) :=
          mul_le_mul hK hX (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
      _ = _ := by simp only [Pi.add_apply, Pi.mul_apply]; ring
  have intG : Integrable (fun q => (G (δ q):ℂ)*tagMode t k q*X q) μ :=
    intV.congr (gv.mono fun q hq => by simp only [hq])
  -- the force side
  have intP : Integrable (fun q => (P (δ q):ℂ)*tagMode t k q*(conj (u q)*u q)) μ := by
    have h := vm.integrable_sq
    have meas : AEStronglyMeasurable (fun q => (P (δ q):ℂ)*tagMode t k q*(conj (u q)*u q)) μ := by
      simp only [(val _).2]
      exact ((Complex.continuous_ofReal.measurable.comp mF).aestronglyMeasurable.mul tm).mul (u0.star.mul u0)
    apply h.mono' meas
    filter_upwards [nz] with q hq
    have g : ‖fderiv ℝ (shortKernel η) (z q)‖ ≤ 1/‖z q‖^2 := by
      simpa only [gradient,LinearIsometryEquiv.norm_map] using short_gradient_le hN hη hq
    have hP : ‖(P (δ q):ℂ)‖ ≤ (‖z q‖^2)⁻¹ := by
      rw [Complex.norm_real, (val q).2]
      calc _ ≤ ‖fderiv ℝ (shortKernel η) (z q)‖ * ‖(EuclideanSpace.single e (1:ℝ) : Phys)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1/‖z q‖^2 * 1 := by
            gcongr
            simp
        _ = _ := by rw [mul_one, one_div]
    rw [norm_mul, norm_mul, tagMode, norm_mFourier_apply, mul_one, norm_mul, norm_conj]
    calc ‖(P (δ q):ℂ)‖*(‖u q‖*‖u q‖) ≤ (‖z q‖^2)⁻¹*(‖u q‖*‖u q‖) :=
          mul_le_mul_of_nonneg_right hP (by positivity)
      _ = (‖z q‖⁻¹*‖u q‖)^2 := by rw [mul_pow, inv_pow]; ring
  refine ⟨intG, intP, ?_⟩
  have w := periodic_short_pair_ward S b hη hN inside p c t ne e k u hu
  rw [← w]
  exact integral_congr_ae (gv.mono fun q hq => by simp only [hq]; rfl)

/-- **Per-level short pair Ward row.** The Ward integrand of the pair energy of
the periodized short Newton defect at tag `t` is minus the expectation of the
signed short force `shortPairMark` on `t`. -/
theorem short_pair_energy_ward (S : Lattice) (b : Fin 3 → ℝ) (hN : NewtonEnclosedMassLaw)
    {R : ℝ} {η : Phys → ℝ} (hη : GreenSmear R η)
    (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b)
    (t : Fin N) (e : Fin 3) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    let D := WardPilot.first S u t e
    let W (q : SectorConfig N) := ∑ p : Fin N, ∑ c ∈ Finset.Iio p,
      greenPeriodize S (shortKernel η) ((q p).1-(q c).1)
    (∫ q, (W q:ℂ)*tagMode t k q*(I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+
        conj (D q)*u q+conj (u q)*D q) ∂fermionConfigMeasure S N) =
      -(∫ q, (shortPairMark S η t q e:ℂ)*tagMode t k q*(conj (u q)*u q) ∂fermionConfigMeasure S N) := by
  intro D W
  let μ := fermionConfigMeasure S N
  let G := greenPeriodize S (shortKernel η)
  let P := periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1))
  let X q := I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+conj (D q)*u q+conj (u q)*D q
  let Y q := conj (u q)*u q
  have term (p c : Fin N) (hc : c ∈ Finset.Iio p) :=
    short_pair_term S b hN hη inside p c t (Finset.mem_Iio.mp hc).ne e k u hu
  have lhs : (∫ q, (W q:ℂ)*tagMode t k q*X q ∂μ) =
      ∑ p : Fin N, ∑ c ∈ Finset.Iio p, ∫ q, (G ((q p).1-(q c).1):ℂ)*tagMode t k q*X q ∂μ := by
    have e1 : (fun q => (W q:ℂ)*tagMode t k q*X q) =
        fun q => ∑ p : Fin N, ∑ c ∈ Finset.Iio p, (G ((q p).1-(q c).1):ℂ)*tagMode t k q*X q := by
      funext q
      simp only [W, G, Complex.ofReal_sum, Finset.sum_mul]
    rw [e1, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun c hc => (term p c hc).1]
    exact Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun c hc => (term p c hc).1
  have rhs : (∫ q, (shortPairMark S η t q e:ℂ)*tagMode t k q*Y q ∂μ) =
      ∑ p : Fin N, ∑ c ∈ Finset.Iio p, (pairSign p c t:ℂ) *
        ∫ q, (P ((q p).1-(q c).1):ℂ)*tagMode t k q*Y q ∂μ := by
    have e1 : (fun q => (shortPairMark S η t q e:ℂ)*tagMode t k q*Y q) =
        fun q => ∑ p : Fin N, ∑ c ∈ Finset.Iio p,
          (pairSign p c t:ℂ) * ((P ((q p).1-(q c).1):ℂ)*tagMode t k q*Y q) := by
      funext q
      simp only [shortPairMark_apply, P, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => by ring
    rw [e1, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun c hc =>
      ((term p c hc).2.1.const_mul _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun c hc => ((term p c hc).2.1.const_mul _)]
    exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _
  change (∫ q, (W q:ℂ)*tagMode t k q*X q ∂μ) = -(∫ q, (shortPairMark S η t q e:ℂ)*tagMode t k q*Y q ∂μ)
  rw [lhs, rhs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [(term p c hc).2.2]
  ring

end ThermalCrystals.SharedWard
