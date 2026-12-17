import ThermalCrystals.SharedWardFejerMask
import ThermalCrystals.SignedWardLimit
import ThermalCrystals.Uniqueness.FourierFinite

/-! # Signed Fourier tests of the actual folded canonical density -/
noncomputable section
open MeasureTheory Filter Topology Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary

private abbrev Mode := Fin 3 → ℤ

private theorem eventually_box (n : Mode) : ∀ᶠ k in atTop, n ∈ SharedWard.fejerBox k := by
  refine eventually_atTop.mpr ⟨∑ i, (n i).natAbs,fun k hk => ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := Finset.single_le_sum (f:=fun i => (n i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  apply Finset.mem_Icc.mpr
  omega

private theorem weight_limit (n : Mode) : Tendsto (fun k => SharedWard.fejerWeight k n) atTop (𝓝 1) := by
  have coord (i : Fin 3) : Tendsto (fun k : ℕ => 1 - ((n i).natAbs:ℝ)/((k:ℝ)+1)) atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ => ((n i).natAbs:ℝ)/((k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h
  simpa [SharedWard.fejerWeight] using tendsto_finsetProd Finset.univ fun i _ => coord i

/-- Signed nonzero and zero mode data of the folded density. The zero mode keeps
the average of the actual nuclear subtraction. -/
def wardMode (Λ : Lattice) (V d : Cell → ℝ) (n : Fin 3 → ℤ) : ℂ :=
  (Λ.lapSymbol n : ℂ) * coeff (fun x => (d x : ℂ)) n +
    coeff (fun x => ((4 * V x * d x : ℝ) : ℂ)) n

private theorem hermitian (f : Cell → ℝ) (n : Mode) :
    conj (coeff (fun x => (f x : ℂ)) (-n)) = coeff (fun x => (f x : ℂ)) n := by
  unfold coeff
  rw [← integral_conj]
  simp [UnitAddTorus.mFourier_neg]

private theorem wardMode_neg (Λ : Lattice) (V d : Cell → ℝ) (n : Mode) :
    conj (wardMode Λ V d (-n)) = wardMode Λ V d n := by
  have hm : Λ.momentum 0 (-n) = -Λ.momentum 0 n := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have hs : Λ.lapSymbol (-n) = Λ.lapSymbol n := by simp [Lattice.lapSymbol,Lattice.kin,hm]
  simp only [wardMode,map_add,map_mul,Complex.conj_ofReal,hermitian,hs]

private def polynomial (k : ℕ) (a : Mode → ℂ) (x : Cell) : ℂ :=
  ∑ n ∈ SharedWard.fejerBox k, (SharedWard.fejerWeight k n : ℂ) * a n * UnitAddTorus.mFourier n x

/-- Rectangular Fejér regularization of the signed density distribution. This is a
real finite Fourier sum computed directly from the primitive density and nuclear potential. -/
def signedWardMean (Λ : Lattice) (V d : Cell → ℝ) (k : ℕ) (x : Cell) : ℝ :=
  (polynomial k (wardMode Λ V d) x).re

theorem coeff_real_part {p : Cell → ℂ} (hp : MemLp p 2 μcell) (n : Mode) :
    coeff (fun x => ((p x).re : ℂ)) n = (2:ℂ)⁻¹ * (coeff p n + conj (coeff p (-n))) := by
  let q := fun x => conj (p x)
  have hq : MemLp q 2 μcell := Complex.conjCLE.toContinuousLinearMap.comp_memLp' hp
  have decomp : (fun x => ((p x).re : ℂ)) = (2:ℂ)⁻¹ • (p+q) := by
    funext x
    change ((p x).re : ℂ) = (2:ℂ)⁻¹ * (p x + conj (p x))
    rw [Complex.re_eq_add_conj,div_eq_mul_inv,mul_comm]
  rw [decomp,coeff_smul (hp.add hq),coeff_add hp hq]
  have hqcoeff : coeff q n = conj (coeff p (-n)) := by
    unfold coeff
    rw [← integral_conj]
    simp only [neg_neg, map_mul, UnitAddTorus.mFourier_neg,q]
  rw [hqcoeff]

private theorem signedWardMean_continuous (Λ : Lattice) (V d : Cell → ℝ) (k : ℕ) :
    Continuous (signedWardMean Λ V d k) := by
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (UnitAddTorus.mFourier n).continuous

theorem signedWardMean_coeff_tendsto (Λ : Lattice) (V d : Cell → ℝ) (n : Fin 3 → ℤ) :
    Tendsto (fun k => coeff (fun x => (signedWardMean Λ V d k x : ℂ)) n) atTop
      (𝓝 (wardMode Λ V d n)) := by
  let a := wardMode Λ V d
  have hc k t : coeff (polynomial k a) t = if t ∈ SharedWard.fejerBox k then (SharedWard.fejerWeight k t : ℂ)*a t else 0 :=
    Uniqueness.coeff_fourier_sum (SharedWard.fejerBox k) (fun t => (SharedWard.fejerWeight k t : ℂ)*a t) t
  have lim : Tendsto (fun k => (SharedWard.fejerWeight k n : ℂ) * a n) atTop (𝓝 (a n)) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp (weight_limit n)).mul_const (a n)
  apply lim.congr'
  filter_upwards [eventually_box n,eventually_box (-n)] with k hpos hneg
  have hp : MemLp (polynomial k a) 2 μcell :=
    (Uniqueness.memH1_fourier_sum (SharedWard.fejerBox k) (fun t => (SharedWard.fejerWeight k t : ℂ)*a t)).1
  change _ = coeff (fun x => (((polynomial k a x).re) : ℂ)) n
  rw [coeff_real_part hp,hc,hc,ite_eq_left hpos,ite_eq_left hneg,map_mul,Complex.conj_ofReal,wardMode_neg]
  have even : SharedWard.fejerWeight k (-n) = SharedWard.fejerWeight k n := by simp [SharedWard.fejerWeight]
  rw [even]
  ring

/-- An intensive scalar bound on explicit finite signed Fourier means gives a
cubic distributional remainder, including its norm. No Laplacian or remainder
witness is supplied as an input. -/
theorem ward_remainder_of_mean_bound (Λ : Lattice) {V d : Cell → ℝ}
    (hV : MemLp V 2 μcell) (hd : MemLp d ∞ μcell) {K : ℝ}
    (cap : ∀ k, eLpNorm (signedWardMean Λ V d k) 3 μcell ≤ ENNReal.ofReal K) :
    ∃ r : Cell → ℝ, MemLp r 3 μcell ∧ eLpNorm r 3 μcell ≤ ENNReal.ofReal K ∧
      IsLaplacian Λ d (fun x => r x - 4*V x*d x) := by
  let F := signedWardMean Λ V d
  have hF k : MemLp (F k) 3 μcell := by
    let f : C(Cell,ℝ) := ⟨F k,signedWardMean_continuous Λ V d k⟩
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
  have e := tendsto_nhds_unique w ((signedWardMean_coeff_tendsto Λ V d n).comp hφ.tendsto_atTop)
  let p := fun x => ((4*V x*d x:ℝ):ℂ)
  let g := fun x => ((r x - 4*V x*d x:ℝ):ℂ)
  have split : (fun x => (r x : ℂ)) = g+p := by funext x; simp [g,p]
  have sum := coeff_add (hr2.sub prod).ofReal prod.ofReal n
  change coeff (g+p) n = coeff g n + coeff p n at sum
  rw [← split,e] at sum
  change (Λ.lapSymbol n : ℂ) * coeff (fun x => (d x : ℂ)) n + coeff p n = _ at sum
  exact add_right_cancel sum.symm


/-- A nonnegative floor (including zero) suffices for the signed equation.
Both hypotheses are scalar bounds on explicit functions of the finite canonical state. -/
theorem physical_signed_limit_of_mean_bounds (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ)
    {ν : Measure Cell} [IsFiniteMeasure ν] (limit : IsGibbsLimit M β ν)
    {G : Cell → ℝ} (hG : MemLp G 2 μcell) {m U K : ℝ} (hm : 0 ≤ m)
    (bounds : ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      ∀ᵐ x ∂μcell, m ≤ B.primitiveDensity x ∧ B.primitiveDensity x ≤ U)
    (signed : ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl) k,
      eLpNorm (signedWardMean Λ (nuclear Λ M G) B.primitiveDensity k) 3 μcell ≤ ENNReal.ofReal K) :
    ∃ (d : C(Cell,ℝ)) (g : Cell → ℝ),
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (d x)) ∧
      (∀ x, m ≤ d x ∧ d x ≤ U) ∧ (∫ x, d x ∂cellMeasure Λ) = M.q ∧
      IsLaplacian Λ d g ∧ MemLp g 2 μcell ∧
      MemLp (fun x => g x + 4 * nuclear Λ M G x * d x) 3 μcell ∧
      eLpNorm (fun x => g x + 4 * nuclear Λ M G x * d x) 3 μcell ≤ ENNReal.ofReal K := by
  apply gibbs_signed_density_limit Λ M β limit _ (nuclear_l2 Λ M hG) hm
  intro l hl B
  have b := bounds l hl B
  have hd := memLp_top_of_bound B.measurable_primitiveDensity.aestronglyMeasurable U
    (b.mono fun x hx => (Real.norm_of_nonneg (hm.trans hx.1)).trans_le hx.2)
  exact ⟨b,ward_remainder_of_mean_bound Λ (nuclear_l2 Λ M hG) hd (signed l hl B)⟩

end ThermalCrystals.PhysicalBoundary
