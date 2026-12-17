import ThermalCrystals.NearbyResolvent
import ThermalCrystals.NearbyWeakResolvent
import ThermalCrystals.NearbyFullGroundForm
import ThermalCrystals.NearbyEulerHeat
import ThermalCrystals.GridStrictGroundInterface

/-! Weighted variational realization of the grid Euler multiplier. The potential enters via the
already certified weak equations of the divided orbitals. -/
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace ThermalCrystals.GridMinimizer
open ThermalCrystals.Quotient Passage Uniqueness
local notation "H" => Lp ℂ 2 μcell
local notation "V" => FourierH1
local notation "J" => h1Synthesis
variable {L : Lattice} {κ : Fin 3 → ℝ} {g : Cell → ℝ} {m s : ℝ}
local notation "G" => (fun x : Cell => (g x : ℂ))

private theorem mass_identity (x : H) : ‖x‖^2 = ∫ t, ‖x t‖^2 ∂μcell := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),←inner2_coeLp,RCLike.re_to_complex,inner2_self_re (Lp.memLp x)]

private theorem mass_floor (hg : MemLp G ∞ μcell) (hm : 0 < m) (hf : ∀ᵐ x ∂μcell, m ≤ g x) (y : H) :
    m^2*‖y‖^2 ≤ ‖groundMul G hg y‖^2 := by
  rw [groundMul_norm_sq,mass_identity,← integral_const_mul]
  have hw := (Lp.memLp (groundMul G hg y)).integrable_norm_pow (p := 2) (by decide)
  have hr : Integrable (fun t => g t^2*‖y t‖^2) μcell := by
    apply hw.congr
    filter_upwards [groundMul_ae G hg y] with t ht
    simp only [ht,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply integral_mono_ae (((Lp.memLp y).integrable_norm_pow (p := 2) (by decide)).const_mul _) hr
  filter_upwards [hf] with t ht
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le ht 2) (sq_nonneg _)

private theorem grad_coercivity (hκ : κ ∈ BZ) (D : Fin 3 → V →L[ℂ] H)
    (hD : ∀ i u, D i u = covGrad L κ (h1Synthesis_memH1 u) i) (u : V) :
    kinCoercConst L*‖u‖^2 ≤ (1/2:ℝ)*∑ i, ‖D i u‖^2 + 7*kinCoercConst L*‖J u‖^2 := by
  have h := kinetic_h1_coercive L hκ (h1Synthesis_memH1 u)
  change kinCoercConst L * cellEnergy (J u : H) ≤ _ at h
  rw [h1Synthesis_energy,kinForm_eq_covGrad L κ (h1Synthesis_memH1 u) (h1Synthesis_memH1 u),
    show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, Complex.re_ofReal_mul,Complex.re_sum,
    ← mass_identity] at h
  simpa only [← hD,inner2_coeLp,←RCLike.re_to_complex,←norm_sq_eq_re_inner] using h

/-- The variational solution on complex Fourier H¹, for a positive bounded ground. -/
private theorem chart_solver (hκ : κ ∈ BZ) (hg : MemLp G ∞ μcell) (hm : 0 < m)
    (hf : ∀ᵐ x ∂μcell, m ≤ g x) (hs : 0 < s) (D : Fin 3 → V →L[ℂ] H)
    (hD : ∀ i u, D i u = covGrad L κ (h1Synthesis_memH1 u) i) (f : H) :
    let M := groundMul G hg
    ∃ u : V, ∀ z : V,
      (s:ℂ)/2 * (∑ i, inner ℂ (M (D i u)) (M (D i z))) + inner ℂ (M (J u)) (M (J z)) =
      inner ℂ (M f) (M (J z)) := by
  intro M
  let K i := M.comp (D i)
  let T := M.comp J
  let A : V →L[ℂ] V := ((s/2:ℝ):ℂ) • (∑ i, (K i).adjoint.comp (K i)) + T.adjoint.comp T
  let B : V →L⋆[ℂ] V →L[ℂ] ℂ := (innerSL ℂ).comp A
  have hB (u z : V) : B u z = (s:ℂ)/2 * (∑ i, inner ℂ (K i u) (K i z)) + inner ℂ (T u) (T z) := by
    change inner ℂ (A u) z = _
    simp only [A,add_apply,smul_apply,
      sum_apply,ContinuousLinearMap.comp_apply,inner_add_left,inner_smul_left,
      sum_inner,map_div₀,map_ofNat,Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left,Complex.ofReal_div,Complex.ofReal_ofNat]
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  let a := min s (1/(7*c))
  have ha : 0 < a := lt_min hs (by positivity)
  have hco (u : V) : (a*m^2*c)*‖u‖^2 ≤ (B u u).re := by
    rw [hB,Complex.add_re,show (s:ℂ)/2 = ((s/2:ℝ):ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul,Complex.re_sum]
    simp_rw [←RCLike.re_to_complex,←norm_sq_eq_re_inner]
    have hgrad : m^2*(∑ i, ‖D i u‖^2) ≤ ∑ i, ‖K i u‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mass_floor hg hm hf _
    have hval : m^2*‖J u‖^2 ≤ ‖T u‖^2 := mass_floor hg hm hf _
    have hkin := grad_coercivity hκ D hD u
    change c*‖u‖^2 ≤ _ at hkin
    have ham : a*(7*c) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 7*c)).mp (min_le_right ..)
    have hK : 0 ≤ ∑ i, ‖K i u‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hkin (mul_nonneg ha.le (sq_nonneg m)),
      mul_le_mul_of_nonneg_left hgrad (by positivity : 0 ≤ a/2),
      mul_le_mul_of_nonneg_right (min_le_left s (1/(7*c))) hK,
      mul_le_mul_of_nonneg_right ham (mul_nonneg (sq_nonneg m) (sq_nonneg ‖J u‖)),hval]
  obtain ⟨S,_,hS⟩ := exists_compact_variational_solver B (by positivity) hco T (h1Synthesis_compact.clm_comp M)
  exact ⟨S (M f),fun z => (hB _ _).symm.trans (hS _ z)⟩


private theorem grad_congr {a b : Cell → ℂ} (ha : MemH1 a) (hb : MemH1 b)
    (he : a =ᵐ[μcell] b) (i : Fin 3) : covGrad L κ ha i = covGrad L κ hb i := by
  apply covGrad_eq_of_coeff
  intro n
  rw [coeff_covGrad,coeff_congr_ae he]

/-- Extension in the test slot of the divided-orbital weak equation. -/
private theorem orbital_chart (hg : MemLp G ∞ μcell) (D : Fin 3 → V →L[ℂ] H)
    (hD : ∀ i u, D i u = covGrad L κ (h1Synthesis_memH1 u) i)
    {χ : Cell → ℂ} (hχ : MemH1 χ) {gap : ℝ}
    (hw : ∀ (η : Cell → ℂ) (hη : MemH1 η), MemLp η ∞ μcell →
      (∑ i, ∫ t, (g t:ℂ)^2 * (conj (covGrad L κ hχ i t)*covGrad L κ hη i t) ∂μcell) =
      (2*(gap:ℂ)) * ∫ t, (g t:ℂ)^2*(conj (χ t)*η t) ∂μcell)
    {c : V} (hc : (J c : Cell → ℂ) =ᵐ[μcell] χ) (u : V) :
    let M := groundMul G hg
    (∑ i, inner ℂ (M (D i c)) (M (D i u))) = (2*(gap:ℂ))* inner ℂ (M (J c)) (M (J u)) := by
  intro M
  have ht : Tendsto (nearby_trunc u) atTop (𝓝 u) := lp.hasSum_single (by norm_num) u
  have left : Tendsto (fun k => ∑ i, inner ℂ (M (D i c)) (M (D i (nearby_trunc u k))))
      atTop (𝓝 (∑ i, inner ℂ (M (D i c)) (M (D i u)))) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.inner (((M.comp (D i)).continuous.tendsto u).comp ht)
  have right := (tendsto_const_nhds.inner (((M.comp J).continuous.tendsto u).comp ht)
    (𝕜 := ℂ) (x := M (J c))).const_mul (2*(gap:ℂ))
  apply tendsto_nhds_unique left (right.congr fun k => ?_)
  let z := nearby_trunc u k
  have htest := hw (J z) (h1Synthesis_memH1 z) (nearby_trunc_bounded u k)
  change (2*(gap:ℂ))*inner ℂ (M (J c)) (M (J z)) = ∑ i, inner ℂ (M (D i c)) (M (D i z))
  simp only [M,nearby_ground_inner,hD,grad_congr (h1Synthesis_memH1 c) hχ hc]
  rw [htest]
  congr 1
  -- The raw orbital and Fourier representative agree under the same Haar integral.
  apply integral_congr_ae
  filter_upwards [hc] with t ht'
  rw [ht']

/-- The unmodified sampled Kato eigenbasis supplies the full weighted resolvent equation on
all H¹ tests and every square-integrable load, at every positive Euler step. -/
theorem sampled_euler_step_weak {β M₀ : ℝ} {v ρ : Cell → ℝ} {N i₀ : ℕ}
    (R : GridFDRep L β 0 v ρ N) (hN : 0 < N) (hM : ∀ᵐ x ∂μcell, ρ x ≤ M₀)
    (hground : IsCanonicalGridGround R i₀ g) (hm : 0 < m) (hf : ∀ᵐ x ∂μcell, m ≤ g x)
    (j : Fin 3 → Fin N) (hs : 0 < s) (f : H) :
    let hg := (canonicalGround_memLp_top R hN hM hground).ofReal
    let hi := memLp_top_inv_of_floor hground.2.2.2.1.1.1 hm hf
    Nearby.IsMagneticResolvent L (gridPoint N j) g s f
      (nearbyEulerStep (R.E _) (hground.2.2.2.2.2 j) hg hi s hs.le f) := by
  intro hg hi
  let k := gridPoint N j
  let E := R.E k
  let e := (R.E 0).ε i₀
  let he : ∀ i, e ≤ E.ε i := hground.2.2.2.2.2 j
  let M := groundMul G hg
  let invM := groundMul (fun t => (g t:ℂ)⁻¹) hi
  choose D hD using nearby_gradient_coordinates L k
  obtain ⟨u,hu⟩ := chart_solver (g := g) (gridPoint_mem_BZ hN j) hg hm hf hs D hD f
  have hphysical : M (J u) = nearbyPhysicalStep E he s hs.le (M f) := by
    apply (hilbertBasis E).repr.injective
    apply lp.ext
    funext n
    obtain ⟨hχ,hw⟩ := strict_ground_weak_quotient R hN hM hground hm hf j n
    let χ := fun t => E.φ n t/(g t:ℂ)
    change MemH1 χ at hχ
    obtain ⟨c,hc⟩ := exists_h1Synthesis hχ
    have hc' : (J c : Cell → ℂ) =ᵐ[μcell] χ := hc ▸ hχ.1.coeFn_toLp
    have hbase : M (J c) = hilbertBasis E n := by
      rw [hilbertBasis_apply]
      apply Lp.ext
      filter_upwards [groundMul_ae G hg (J c), hc', hf, (E.memL2 n).coeFn_toLp] with t h₁ h₂ h₃ h₄
      rw [show M (J c) t = _ from h₁,h₂,show eigenvector E n t = _ from h₄]
      exact mul_div_cancel₀ (E.φ n t) (by exact_mod_cast (hm.trans_le h₃).ne' : (g t:ℂ) ≠ 0)
    have hraw := orbital_chart (g := g) hg D hD hχ (gap := E.ε n-e) hw hc' u
    have hload := congrArg (starRingEnd ℂ) (hu c)
    simp only [map_add,map_mul,map_div₀,map_ofNat,Complex.conj_ofReal,map_sum,inner_conj_symm] at hload
    change (s:ℂ)/2 * (∑ i, inner ℂ (M (D i c)) (M (D i u))) +
      inner ℂ (M (J c)) (M (J u)) = inner ℂ (M (J c)) (M f) at hload
    rw [hraw,hbase] at hload
    rw [nearbyPhysicalStep,basisMultiplier_coeff,HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
    have hn : 1+s*(E.ε n-e) ≠ 0 := (by linarith [mul_nonneg hs.le (sub_nonneg.mpr (he n))] :
      0 < 1+s*(E.ε n-e)).ne'
    let y := inner ℂ (hilbertBasis E n) (M (J u))
    have hscalar : ((1+s*(E.ε n-e):ℝ):ℂ) * y = inner ℂ (hilbertBasis E n) (M f) := by
      change (s:ℂ)/2 * (2 * ((E.ε n-e:ℝ):ℂ) * y) + y = _ at hload
      calc
        _ = (s:ℂ)/2 * (2 * ((E.ε n-e:ℝ):ℂ) * y) + y := by push_cast; ring
        _ = _ := hload
    rw [←hscalar,Complex.ofReal_inv,←mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hn : ((1+s*(E.ε n-e):ℝ):ℂ) ≠ 0),one_mul]
  have heuler : nearbyEulerStep E he hg hi s hs.le f = J u := by
    change invM (nearbyPhysicalStep E he s hs.le (M f)) = _
    rw [←hphysical]
    apply Lp.ext
    filter_upwards [groundMul_ae _ hi (M (J u)),groundMul_ae G hg (J u),hf] with t h₁ h₂ h₃
    rw [show invM (M (J u)) t = _ from h₁,show M (J u) t = _ from h₂,←mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast (hm.trans_le h₃).ne' : (g t:ℂ) ≠ 0),one_mul]
  change Nearby.IsMagneticResolvent L k g s f (nearbyEulerStep E he hg hi s hs.le f)
  rw [heuler]
  refine ⟨h1Synthesis_memH1 u,fun η hη => ?_⟩
  obtain ⟨z,hz⟩ := exists_h1Synthesis hη
  have hz' : (J z : Cell → ℂ) =ᵐ[μcell] η := hz ▸ hη.1.coeFn_toLp
  have heq := hu z
  simp only [hD,nearby_ground_inner,grad_congr (h1Synthesis_memH1 z) hη hz'] at heq
  have hmass (y : H) : (∫ t, (g t:ℂ)^2*(conj (y t)*J z t) ∂μcell) =
      ∫ t, (g t:ℂ)^2*(conj (y t)*η t) ∂μcell := by
    apply integral_congr_ae
    filter_upwards [hz'] with t ht
    rw [ht]
  simpa only [hmass] using heq

end ThermalCrystals.GridMinimizer
