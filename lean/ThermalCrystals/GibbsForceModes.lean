module

public import ThermalCrystals.ForceBalanceFejerSymbol
public import ThermalCrystals.DensityEquationLimit
public import ThermalCrystals.Uniqueness.FourierFinite

/-! The remainder `r = Δn + 4 V n` through its Fejér means. If these are bounded in `L³`
uniformly, then `r` is a function in `L³`. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting

private theorem eventually_box (n : FourierMode) : ∀ᶠ k in atTop, n ∈ ForceBalance.fejerBox k := by
  refine eventually_atTop.mpr ⟨∑ i, (n i).natAbs,fun k hk => ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := Finset.single_le_sum (f:=fun i => (n i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  apply Finset.mem_Icc.mpr
  omega

private theorem weight_limit (n : FourierMode) : Tendsto (fun k => ForceBalance.fejerWeight k n) atTop (𝓝 1) := by
  have coord (i : Fin 3) : Tendsto (fun k : ℕ => 1 - ((n i).natAbs:ℝ)/((k:ℝ)+1)) atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ => ((n i).natAbs:ℝ)/((k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h
  simpa [ForceBalance.fejerWeight] using tendsto_finsetProd Finset.univ fun i _ => coord i

/-- The Fourier coefficient of `Δd + 4 V d`. -/
def forceMode (Λ : Lattice) (V d : Cell → ℝ) (n : Fin 3 → ℤ) : ℂ :=
  (Λ.lapSymbol n : ℂ) * coeff (fun x => (d x : ℂ)) n +
    coeff (fun x => ((4 * V x * d x : ℝ) : ℂ)) n

private theorem hermitian (f : Cell → ℝ) (n : FourierMode) :
    conj (coeff (fun x => (f x : ℂ)) (-n)) = coeff (fun x => (f x : ℂ)) n := by
  unfold coeff
  rw [← integral_conj]
  simp [UnitAddTorus.mFourier_neg]

private theorem forceMode_neg (Λ : Lattice) (V d : Cell → ℝ) (n : FourierMode) :
    conj (forceMode Λ V d (-n)) = forceMode Λ V d n := by
  have hm : Λ.momentum 0 (-n) = -Λ.momentum 0 n := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have hs : Λ.lapSymbol (-n) = Λ.lapSymbol n := by simp [Lattice.lapSymbol,Lattice.kin,hm]
  simp only [forceMode,map_add,map_mul,Complex.conj_ofReal,hermitian,hs]

/-- The Fejér mean with coefficients `a`. -/
def fejerPolynomial (k : ℕ) (a : FourierMode → ℂ) (x : Cell) : ℂ :=
  ∑ n ∈ ForceBalance.fejerBox k, (ForceBalance.fejerWeight k n : ℂ) * a n * UnitAddTorus.mFourier n x

/-- The Fejér mean of `Δd + 4 V d`, a real trigonometric polynomial. -/
def remainderMean (Λ : Lattice) (V d : Cell → ℝ) (k : ℕ) (x : Cell) : ℝ :=
  (fejerPolynomial k (forceMode Λ V d) x).re

theorem coeff_real_part {p : Cell → ℂ} (hp : MemLp p 2 μcell) (n : FourierMode) :
    coeff (fun x => ((p x).re : ℂ)) n = (2:ℂ)⁻¹ * (coeff p n + conj (coeff p (-n))) := by
  let q := fun x => conj (p x)
  have hq : MemLp q 2 μcell := Complex.conjCLE.toContinuousLinearMap.comp_memLp' hp
  have decomp : (fun x => ((p x).re : ℂ)) = (2:ℂ)⁻¹ • (p+q) := by
    funext x
    change ((p x).re : ℂ) = (2:ℂ)⁻¹ * (p x + conj (p x))
    rw [Complex.re_eq_add_conj,div_eq_mul_inv,mul_comm]
  rw [decomp,coeff_smul,coeff_add hp hq]
  have hqcoeff : coeff q n = conj (coeff p (-n)) := by
    unfold coeff
    rw [← integral_conj]
    simp only [neg_neg, map_mul, UnitAddTorus.mFourier_neg,q]
  rw [hqcoeff]

private theorem remainderMean_continuous (Λ : Lattice) (V d : Cell → ℝ) (k : ℕ) :
    Continuous (remainderMean Λ V d k) := by
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (UnitAddTorus.mFourier n).continuous

theorem remainderMean_coeff_tendsto (Λ : Lattice) (V d : Cell → ℝ) (n : Fin 3 → ℤ) :
    Tendsto (fun k => coeff (fun x => (remainderMean Λ V d k x : ℂ)) n) atTop
      (𝓝 (forceMode Λ V d n)) := by
  let a := forceMode Λ V d
  have hc k t : coeff (fejerPolynomial k a) t = if t ∈ ForceBalance.fejerBox k then (ForceBalance.fejerWeight k t : ℂ)*a t else 0 :=
    Uniqueness.coeff_fourier_sum (ForceBalance.fejerBox k) (fun t => (ForceBalance.fejerWeight k t : ℂ)*a t) t
  have lim : Tendsto (fun k => (ForceBalance.fejerWeight k n : ℂ) * a n) atTop (𝓝 (a n)) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp (weight_limit n)).mul_const (a n)
  apply lim.congr'
  filter_upwards [eventually_box n,eventually_box (-n)] with k hpos hneg
  have hp : MemLp (fejerPolynomial k a) 2 μcell :=
    (Uniqueness.memH1_fourier_sum (ForceBalance.fejerBox k) (fun t => (ForceBalance.fejerWeight k t : ℂ)*a t)).1
  change _ = coeff (fun x => (((fejerPolynomial k a x).re) : ℂ)) n
  rw [coeff_real_part hp,hc,hc,ite_eq_left hpos,ite_eq_left hneg,map_mul,Complex.conj_ofReal,forceMode_neg]
  have even : ForceBalance.fejerWeight k (-n) = ForceBalance.fejerWeight k n := by simp [ForceBalance.fejerWeight]
  rw [even]
  ring

/-- If the Fejér means of `Δd + 4 V d` are bounded by `K` in `L³`, there is `r ∈ L³` with norm at
most `K` and `Δd = r - 4 V d`. -/
theorem remainder_of_mean_bound (Λ : Lattice) {V d : Cell → ℝ}
    (hV : MemLp V 2 μcell) (hd : MemLp d ∞ μcell) {K : ℝ}
    (cap : ∀ k, eLpNorm (remainderMean Λ V d k) 3 μcell ≤ ENNReal.ofReal K) :
    ∃ r : Cell → ℝ, MemLp r 3 μcell ∧ eLpNorm r 3 μcell ≤ ENNReal.ofReal K ∧
      IsLaplacian Λ d (fun x => r x - 4*V x*d x) := by
  let F := remainderMean Λ V d
  have hF k : MemLp (F k) 3 μcell := by
    let f : C(Cell,ℝ) := ⟨F k,remainderMean_continuous Λ V d k⟩
    exact MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)
  obtain ⟨φ,r,hφ,hr,hrK,weak⟩ := weak_subseq (r:=3) (K:=K) (f:=F) (by norm_num)
    (by simpa using hF) (by simpa using cap)
  norm_num at hr hrK weak
  have hr2 := hr.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3)
  have prod : MemLp (fun x => 4*V x*d x) 2 μcell := (hV.const_mul 4).fun_mul hd
  refine ⟨r,hr,hrK,(hd.mono_exponent (p:=2) le_top).integrable (by norm_num),
    (hr2.sub prod).integrable (by norm_num),fun n => ?_⟩
  have w := tendsto_coeff_of_continuous_tests (fun j => (hF (φ j)).integrable (by norm_num))
    (hr.integrable (by norm_num)) (fun h => weak h (MemLp.of_bound h.continuous.aestronglyMeasurable
      ‖h‖ (ae_of_all _ h.norm_coe_le_norm))) n
  have e := tendsto_nhds_unique w ((remainderMean_coeff_tendsto Λ V d n).comp hφ.tendsto_atTop)
  let p := fun x => ((4*V x*d x:ℝ):ℂ)
  let g := fun x => ((r x - 4*V x*d x:ℝ):ℂ)
  have split : (fun x => (r x : ℂ)) = g+p := by funext x; simp [g,p]
  have sum := coeff_add (hr2.sub prod).ofReal prod.ofReal n
  change coeff (g+p) n = coeff g n + coeff p n at sum
  rw [← split,e] at sum
  change (Λ.lapSymbol n : ℂ) * coeff (fun x => (d x : ℂ)) n + coeff p n = _ at sum
  exact add_right_cancel sum.symm

end ThermalCrystals.Interacting
