import ThermalCrystals.Ground.GenericConormalQuotientGraph
import ThermalCrystals.Ground.GenericAngularTransverseDomain

/-! # Recovering the original full form-graph norm from the four angular energies -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
open private sqrt_integral_sq_lp from ThermalCrystals.Ground.GenericConormalFormTransport
local notation "μ" => (volume : Measure Phys)
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem l2_square (v : Lp H 2 μ) : ‖v‖^2=∫ x : Phys, ‖v x‖^2 := by
  have pos : 0≤(∫ x : Phys, ‖v x‖^2 ∂μ) := integral_nonneg (fun x : Phys => sq_nonneg ‖v x‖)
  exact (congrArg (fun r : ℝ => r^2) (sqrt_integral_sq_lp v)).symm.trans (Real.sq_sqrt pos)

omit [CompleteSpace F] [CompleteSpace Q] in
/-- The very same section constructed by GE realizes the once-masked column in
the full Hilbert graph with its actual x-gradient. The twice-masked test value
costs at most the multiplier norm times that column's form norm. -/
theorem AngularEnergySection.graph_witness {n k : ℕ} {a δ : ℝ} (G : AngularChartDomain F Q H n) (J : G.Mask)
    (norming : ∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2)
    (D : AngularEnergySection G.fibre k a δ) (v : Lp F 2 μ) (g : Phys → ℝ) (mg : MemLp g ∞ μ)
    (form : D.formRep =ᵐ[μ] fun x => g x • J.form (G.spectator (v x)))
    (w : Lp F 2 μ) (val : ⇑w =ᵐ[μ] fun x => (g x)^2 • J.full (J.full (v x))) {B : ℝ}
    (hB : 0≤B) (cap : ∀ᵐ x ∂μ, |g x|≤B) :
    ∃ z : TransverseDomain.graph (G.kinetic.compLpL 2 μ),
      (⇑z.val.fst =ᵐ[μ] fun x => g x • J.full (v x)) ∧
      (∀ i, ⇑(z.val.snd i) =ᵐ[μ] D.dx i) ∧
      ‖z.val.fst‖^2=D.formEnergy+D.yEnergy ∧
      ‖z‖^2=D.xEnergy+D.formEnergy+D.yEnergy ∧
      ‖w‖≤(B*‖J.full‖)*‖z.val.fst‖ := by
  let f := fun x : Phys => g x • J.full (v x)
  have mf : MemLp f 2 μ := mg.smul (J.full.comp_memLp v)
  let u := mf.toLp f
  have uv : ⇑u =ᵐ[μ] f := mf.coeFn_toLp
  let dx := fun i => (D.dx_mem i).toLp (D.dx i)
  have dval (i : Fin 3) : ⇑(dx i) =ᵐ[μ] D.dx i := (D.dx_mem i).coeFn_toLp
  have spec : (fun x => G.spectator (u x)) =ᵐ[μ] D.formRep := by
    filter_upwards [uv,form] with x hu hf
    rw [hu,hf,G.spectator.map_smul_of_tower,J.spec]
  have kin : ⇑(G.kinetic.compLp u) =ᵐ[μ] D.weighted := by
    filter_upwards [G.kinetic.coeFn_compLp u,spec,D.form_coe] with x hu hs hf
    exact hu.trans ((congrArg G.embed hs).trans hf)
  have yval (i : Fin n) : (fun x => G.dy i (u x)) =ᵐ[μ] D.dy i := by
    filter_upwards [spec,D.form_coe,D.dy_weak i] with x hs hf he
    obtain ⟨p,act⟩ := he
    have px : p=u x := G.spec_inj (G.embed_inj ((congrArg Prod.fst act).trans (hf.symm.trans (congrArg G.embed hs).symm)))
    exact px ▸ congrArg Prod.snd act
  have wx := chartWeakGradient_congr_ae D.dx_weak (Filter.EventuallyEq.symm kin)
    (fun i => Filter.EventuallyEq.symm (dval i))
  let jet : TransverseDomain.Jet (Lp F 2 μ) H := WithLp.toLp 2 (u,WithLp.toLp 2 dx)
  let z : TransverseDomain.graph (G.kinetic.compLpL 2 μ) := ⟨jet,(TransverseDomain.mem_graph_iff _ _).mpr wx⟩
  have formI := (memLp_two_iff_integrable_sq_norm D.form_mem.aestronglyMeasurable).mp D.form_mem
  have yi (i : Fin n) := (memLp_two_iff_integrable_sq_norm (D.dy_mem i).aestronglyMeasurable).mp (D.dy_mem i)
  have xi (i : Fin 3) := (memLp_two_iff_integrable_sq_norm (D.dx_mem i).aestronglyMeasurable).mp (D.dx_mem i)
  have specEq : ‖u‖^2=D.formEnergy+D.yEnergy := by
    rw [l2_square,AngularEnergySection.formEnergy,AngularEnergySection.yEnergy,←integral_add formI (integrable_finsetSum _ fun i _ => yi i)]
    apply integral_congr_ae
    filter_upwards [spec,ae_all_iff.mpr yval] with x hs hy
    rw [norming,hs]
    exact congrArg (_+·) (Finset.sum_congr rfl fun i _ => congrArg (fun h : H => ‖h‖^2) (hy i))
  have xEq : (∑ i, ‖dx i‖^2)=D.xEnergy := by
    rw [AngularEnergySection.xEnergy,integral_finsetSum _ (fun i _ => xi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [l2_square]
    exact integral_congr_ae ((dval i).mono fun _ e => congrArg (fun h : H => ‖h‖^2) e)
  refine ⟨z,uv,dval,specEq,?_,?_⟩
  · change ‖jet‖^2=_
    rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    change ‖u‖^2+(∑ i, ‖dx i‖^2)=_
    rw [specEq,xEq];ring
  · have pt : ∀ᵐ x ∂μ, ‖w x‖≤(B*‖J.full‖)*‖u x‖ := by
      filter_upwards [uv,val,cap] with x hu hw hc
      have repr : w x=g x • J.full (u x) := by
        rw [hw,hu,J.full.map_smul_of_tower,smul_smul,pow_two]
      rw [repr,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul hc (J.full.le_opNorm _) (norm_nonneg _) hB).trans_eq (mul_assoc ..).symm
    let weight := B*‖J.full‖
    have h : 0≤weight := mul_nonneg hB (norm_nonneg _)
    have b := integral_mono_ae ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w))
      (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).const_mul (weight^2))
      (pt.mono fun x hx => (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (mul_pow ..))
    change ‖w‖≤weight*‖u‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h (norm_nonneg _))).mp
    rw [mul_pow,l2_square,l2_square,←integral_const_mul]
    exact b

end ThermalCrystals.Ground.ColumnEngine
