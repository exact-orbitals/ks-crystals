import ThermalCrystals.BoundaryReadout
import ThermalCrystals.GibbsPrimitiveDensity
import ThermalCrystals.H2Cont
import ThermalCrystals.WeakCompact

/-! # Thermodynamic passage of the signed primitive density equation -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary

/-- Weak convergence on real continuous probes determines every complex Fourier mode. -/
theorem tendsto_coeff_of_continuous_tests {fs : ℕ → Cell → ℝ} {f : Cell → ℝ}
    (hs : ∀ j, Integrable (fs j) μcell) (hf : Integrable f μcell)
    (weak : ∀ h : C(Cell, ℝ), Tendsto (fun j => ∫ x, fs j x * h x ∂μcell)
      atTop (𝓝 (∫ x, f x * h x ∂μcell))) (n : Fin 3 → ℤ) :
    Tendsto (fun j => coeff (fun x => (fs j x : ℂ)) n) atTop
      (𝓝 (coeff (fun x => (f x : ℂ)) n)) := by
  let z := UnitAddTorus.mFourier (-n)
  let a : C(Cell,ℝ) := ⟨fun x => (z x).re, Complex.continuous_re.comp z.continuous⟩
  let b : C(Cell,ℝ) := ⟨fun x => (z x).im, Complex.continuous_im.comp z.continuous⟩
  have parts (u : Cell → ℝ) (hu : Integrable u μcell) :
      coeff (fun x => (u x : ℂ)) n =
        ((∫ x, u x * a x ∂μcell : ℝ) : ℂ) + ((∫ x, u x * b x ∂μcell : ℝ) : ℂ) * Complex.I := by
    have hi : Integrable (fun x => z x * (u x : ℂ)) μcell := by
      exact hu.ofReal.bdd_mul z.continuous.aestronglyMeasurable
        (ae_of_all _ fun x => (norm_mFourier_apply (-n) x).le)
    change (∫ x, z x * (u x : ℂ) ∂μcell) = _
    apply Complex.ext
    · have e : (∫ x, (z x * (u x : ℂ)).re ∂μcell) = (∫ x, z x * (u x : ℂ) ∂μcell).re := integral_re hi
      rw [← e]
      simp [a,Complex.mul_re,mul_comm]
    · have e : (∫ x, (z x * (u x : ℂ)).im ∂μcell) = (∫ x, z x * (u x : ℂ) ∂μcell).im := integral_im hi
      rw [← e]
      simp [b,Complex.mul_im,mul_comm]
  simp_rw [parts _ (hs _), parts _ hf]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (weak a)).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (weak b)).mul_const _)

private theorem weak_density_bounds {ds : ℕ → Cell → ℝ} {d : Cell → ℝ} {m U : ℝ}
    (hs : ∀ j, Integrable (ds j) μcell) (hd : Integrable d μcell)
    (bounds : ∀ j, ∀ᵐ x ∂μcell, m ≤ ds j x ∧ ds j x ≤ U)
    (weak : ∀ h : Cell → ℝ, MemLp h 2 μcell → Tendsto (fun j => ∫ x, ds j x * h x ∂μcell)
      atTop (𝓝 (∫ x, d x * h x ∂μcell))) : ∀ᵐ x ∂μcell, m ≤ d x ∧ d x ≤ U := by
  have test (s : Set Cell) (hm : MeasurableSet s) :
      Tendsto (fun j => ∫ x in s, ds j x ∂μcell) atTop (𝓝 (∫ x in s, d x ∂μcell)) := by
    have eqn (u : Cell → ℝ) : (∫ x, u x * s.indicator (fun _ => (1:ℝ)) x ∂μcell) =
        ∫ x in s, u x ∂μcell := by
      rw [← integral_indicator hm]
      exact integral_congr_ae (ae_of_all _ fun x => by by_cases h : x ∈ s <;> simp [h])
    simpa only [eqn] using weak _ ((memLp_const (p:=2) (μ:=μcell) (1:ℝ)).indicator hm.nullMeasurableSet)
  have lo : (fun _ => m) ≤ᵐ[μcell] d := by
    apply ae_le_of_forall_setIntegral_le (integrable_const _) hd
    intro s hm _
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (test s hm) (fun j =>
      setIntegral_mono_ae (integrable_const _).integrableOn (hs j).integrableOn
        ((bounds j).mono fun x h => h.1))
  have hi : d ≤ᵐ[μcell] (fun _ => U) := by
    apply ae_le_of_forall_setIntegral_le hd (integrable_const _)
    intro s hm _
    exact le_of_tendsto_of_tendsto' (test s hm) tendsto_const_nhds (fun j =>
      setIntegral_mono_ae (hs j).integrableOn (integrable_const _).integrableOn
        ((bounds j).mono fun x h => h.2))
  exact lo.and hi

private theorem cont_test_top (h : C(Cell,ℝ)) : MemLp h ∞ μcell :=
  memLp_top_of_bound h.continuous.aestronglyMeasurable ‖h‖
    (ae_of_all _ h.norm_coe_le_norm)

/-- An intensive density bound and an intensive cubic bound on the signed remainder
suffice for thermodynamic passage. Weak L² convergence of densities tests against the
fixed nuclear potential times a Fourier mode, even at its poles. -/
theorem signed_ward_subseq (Λ : Lattice) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (ds R : ℕ → Cell → ℝ) {m U K : ℝ} (hm : 0 ≤ m)
    (meas : ∀ j, AEStronglyMeasurable (ds j) μcell)
    (bounds : ∀ j, ∀ᵐ x ∂μcell, m ≤ ds j x ∧ ds j x ≤ U)
    (cubic : ∀ j, MemLp (R j) 3 μcell) (cap : ∀ j, eLpNorm (R j) 3 μcell ≤ ENNReal.ofReal K)
    (eqn : ∀ j, IsLaplacian Λ (ds j) (fun x => R j x - 4 * V x * ds j x)) :
    ∃ (σ : ℕ → ℕ) (d : C(Cell,ℝ)) (g : Cell → ℝ), StrictMono σ ∧
      (∀ᵐ x ∂μcell, m ≤ d x ∧ d x ≤ U) ∧ IsLaplacian Λ d g ∧ MemLp g 2 μcell ∧
      MemLp (fun x => g x + 4 * V x * d x) 3 μcell ∧
      eLpNorm (fun x => g x + 4 * V x * d x) 3 μcell ≤ ENNReal.ofReal K ∧
      (∀ h : Cell → ℝ, MemLp h 2 μcell → Tendsto (fun j => ∫ x, ds (σ j) x * h x ∂μcell)
        atTop (𝓝 (∫ x, d x * h x ∂μcell))) ∧
      (∀ h : Cell → ℝ, MemLp h (ENNReal.ofReal (3/2)) μcell →
        Tendsto (fun j => ∫ x, R (σ j) x * h x ∂μcell) atTop
          (𝓝 (∫ x, (g x + 4 * V x * d x) * h x ∂μcell))) := by
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have hb j : ∀ᵐ x ∂μcell, ‖ds j x‖ ≤ U := (bounds j).mono fun x hx => by
    simpa [Real.norm_of_nonneg (hm.trans hx.1)] using hx.2
  have hds j : MemLp (ds j) ∞ μcell := memLp_top_of_bound (meas j) U (hb j)
  obtain ⟨φ,u,hφ,hu,_,wu⟩ := weak_subseq (r:=2) (K:=U) (f:=ds) (by norm_num)
    (fun j => (hds j).mono_exponent le_top) (fun j => by
      simpa using (eLpNorm_le_of_ae_bound (p:=ENNReal.ofReal 2) (meas j) (hb j)))
  norm_num at hu wu
  obtain ⟨τ,r,hτ,hr,hrK,wr⟩ := weak_subseq (r:=3) (K:=K) (f:=fun j => R (φ j))
    (by norm_num) (by simpa using fun j => cubic (φ j)) (by simpa using fun j => cap (φ j))
  norm_num at hr hrK wr
  let σ := φ ∘ τ
  have hdlim (h : Cell → ℝ) (hh : MemLp h 2 μcell) := (wu h hh).comp hτ.tendsto_atTop
  have ub := weak_density_bounds (fun j => (eqn (φ j)).1) (hu.integrable (by norm_num))
    (fun j => bounds (φ j)) wu
  have hubdd : MemLp u ∞ μcell := memLp_top_of_bound hu.aestronglyMeasurable U (ub.mono fun x hx =>
    (Real.norm_of_nonneg (hm.trans hx.1)).trans_le hx.2)
  let P := fun x => 4 * V x
  have hP : MemLp P 2 μcell := hV.const_mul 4
  let g := fun x => r x - P x * u x
  have hg : MemLp g 2 μcell := (hr.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3)).sub (hP.fun_mul hubdd)
  have pairing (v b : Cell → ℝ) (hv : MemLp v 3 μcell) (hB : MemLp b ∞ μcell) (h : C(Cell,ℝ)) :
      (∫ x, (v x - P x * b x) * h x ∂μcell) =
        (∫ x, v x * h x ∂μcell) - ∫ x, b x * (P x * h x) ∂μcell := by
    rw [← integral_sub ((hv.fun_mul (r:=3) (cont_test_top h)).integrable (by norm_num))
      ((hB.fun_mul (r:=2) (hP.fun_mul (r:=2) (cont_test_top h))).integrable (by norm_num))]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have wg (h : C(Cell,ℝ)) : Tendsto
      (fun j => ∫ x, (R (σ j) x - P x * ds (σ j) x) * h x ∂μcell) atTop
      (𝓝 (∫ x, g x * h x ∂μcell)) := by
    unfold g
    simp_rw [pairing _ _ (cubic _) (hds _) h, pairing _ _ hr hubdd h]
    exact (wr h ((cont_test_top h).mono_exponent le_top)).sub
      (hdlim _ (hP.fun_mul (r:=2) (cont_test_top h)))
  have lap : IsLaplacian Λ u g := by
    refine ⟨hu.integrable (by norm_num), hg.integrable (by norm_num), fun n => ?_⟩
    have left := tendsto_coeff_of_continuous_tests (fun j => (eqn (σ j)).2.1) (hg.integrable (by norm_num)) wg n
    have right := (tendsto_coeff_of_continuous_tests (fun j => (eqn (σ j)).1) (hu.integrable (by norm_num))
      (fun h => hdlim h ((cont_test_top h).mono_exponent le_top)) n).const_mul (Λ.lapSymbol n : ℂ)
    exact tendsto_nhds_unique left (right.congr fun j => ((eqn (σ j)).2.2 n).symm)
  obtain ⟨z,hz,huz⟩ := ae_eq_continuous_of_laplacian Λ hu lap hg
  let d : C(Cell,ℝ) := ⟨fun x => (z x).re, Complex.continuous_re.comp hz⟩
  have hud : u =ᵐ[μcell] ⇑d := huz.mono fun x hx => congrArg Complex.re hx
  have he : (fun x => g x + 4 * V x * d x) =ᵐ[μcell] r :=
    hud.mono fun x hx => by dsimp [g,P]; rw [← hx]; ring
  refine ⟨σ,d,g,hφ.comp hτ,ub.congr (hud.mono fun x hx => by rw [hx]),
    ⟨lap.1.congr hud,lap.2.1,fun n => ?_⟩,hg,hr.ae_eq he.symm,?_,?_,?_⟩
  · rw [lap.2.2 n]
    congr 1
    exact integral_congr_ae (hud.mono fun x hx => by simp only [hx])
  · rwa [eLpNorm_congr_ae he]
  · intro h hh
    rw [← integral_congr_ae (hud.mono fun x hx => show u x * h x = d x * h x by rw [hx])]
    exact hdlim h hh
  · intro h hh
    rw [integral_congr_ae (he.mono fun x hx => congrArg (· * h x) hx)]
    exact wr h hh

/-- The finite primitive motif carries an L² nuclear potential. -/
theorem nuclear_l2 (Λ : Lattice) (M : NeutralMotif Λ) {G : Cell → ℝ}
    (hG : MemLp G 2 μcell) : MemLp (nuclear Λ M G) 2 μcell := by
  let _ := M.fintypeSite
  let : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  apply memLp_finsetSum Finset.univ
  intro i _
  have shifted := hG.comp_measurePreserving (measurePreserving_add_right μcell
    (-toCell (toCoord Λ (M.site i))))
  simpa only [Function.comp_def,sub_eq_add_neg] using shifted.const_mul (M.charge i)

/-- Eventual bounds on the folded densities and their signed cubic remainders give the equation
on each prescribed measure limit. The inverse additionally uses a strict positive floor. -/
theorem gibbs_signed_density_limit_eventually (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ)
    {ν : Measure Cell} [IsFiniteMeasure ν] (limit : IsGibbsLimit M β ν)
    (V : Cell → ℝ) (hV : MemLp V 2 μcell) {m U K : ℝ} (hm : 0 ≤ m)
    (est : ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      (∀ᵐ x ∂μcell, m ≤ B.primitiveDensity x ∧ B.primitiveDensity x ≤ U) ∧
      ∃ R : Cell → ℝ, MemLp R 3 μcell ∧ eLpNorm R 3 μcell ≤ ENNReal.ofReal K ∧
        IsLaplacian Λ B.primitiveDensity (fun x => R x - 4 * V x * B.primitiveDensity x)) :
    ∃ (d : C(Cell,ℝ)) (g : Cell → ℝ),
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (d x)) ∧
      (∀ x, m ≤ d x ∧ d x ≤ U) ∧ (∫ x, d x ∂cellMeasure Λ) = M.q ∧
      IsLaplacian Λ d g ∧ MemLp g 2 μcell ∧ MemLp (fun x => g x + 4 * V x * d x) 3 μcell ∧
      eLpNorm (fun x => g x + 4 * V x * d x) 3 μcell ≤ ENNReal.ofReal K := by
  obtain ⟨sizes,positive,states,increasing,weak⟩ := limit
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (increasing.tendsto_atTop.eventually est)
  let tail (j : ℕ) := j+J
  have ht : StrictMono tail := fun i j hij => Nat.add_lt_add_right hij J
  let l (j : ℕ) := sizes (tail j)
  let hl (j : ℕ) := positive (tail j)
  let B (j : ℕ) := states (tail j)
  have inc : StrictMono l := increasing.comp ht
  have hw (f : C(Cell,ℝ)) := (weak f).comp ht.tendsto_atTop
  have tests j := hJ (tail j) (show J ≤ tail j by dsimp [tail]; omega) (hl j) (B j)
  have bounds j := (tests j).1
  choose R cub cap eqn using fun j => (tests j).2
  obtain ⟨σ,d,g,hσ,db,lap,g₂,signed,signedCap,wd,_⟩ :=
    signed_ward_subseq Λ hV (fun j => (B j).primitiveDensity) R hm
      (fun j => (B j).measurable_primitiveDensity.aestronglyMeasurable) bounds cub cap eqn
  let D := (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (d x))
  let : IsFiniteMeasure (ENNReal.ofReal U • cellMeasure Λ) :=
    ⟨by simp [cellMeasure_univ, ENNReal.mul_lt_top]⟩
  let : IsFiniteMeasure D := isFiniteMeasure_of_le (ENNReal.ofReal U • cellMeasure Λ)
    (withDensity_sandwich Λ db).2
  have dint (h : C(Cell,ℝ)) : (∫ x, h x ∂D) = Λ.vol * ∫ x, d x * h x ∂μcell := by
    dsimp only [D]
    rw [integral_withDensity_eq_integral_toReal_smul₀ d.continuous.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), cellMeasure,integral_smul_measure,
      ENNReal.toReal_ofReal (vol_pos Λ).le,smul_eq_mul]
    congr 1
    exact integral_congr_ae (db.mono fun x hx => by
      change (ENNReal.ofReal (d x)).toReal * h x = _
      rw [ENNReal.toReal_ofReal (hm.trans hx.1)])
  have rep : ν = D := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let h : C(Cell,ℝ) := f.toContinuousMap
    have a := (hw h).comp hσ.tendsto_atTop
    have b := (wd h ((cont_test_top h).mono_exponent le_top)).const_mul Λ.vol
    change (∫ x, h x ∂ν) = ∫ x, h x ∂D
    rw [dint]
    exact tendsto_nhds_unique a (b.congr fun j => ((B (σ j)).primitiveDensity_test h).symm)
  have pospoint : ∀ x, m ≤ d x ∧ d x ≤ U := by
    let : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
    have lower : (fun x => max m (d x)) = ⇑d := Measure.eq_of_ae_eq
      (db.mono fun x hx => max_eq_right hx.1) (continuous_const.max d.continuous) d.continuous
    have upper : (fun x => min U (d x)) = ⇑d := Measure.eq_of_ae_eq
      (db.mono fun x hx => min_eq_right hx.2) (continuous_const.min d.continuous) d.continuous
    exact fun x => ⟨max_eq_right_iff.mp (congrFun lower x),min_eq_right_iff.mp (congrFun upper x)⟩
  have total := mass_of_gibbsLimit (show IsGibbsLimit M β ν from ⟨l,hl,B,inc,hw⟩)
  have mass : (∫ x, d x ∂cellMeasure Λ) = M.q := by
    have h := dint (1 : C(Cell,ℝ))
    simp only [ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one] at h
    rw [rep] at total
    rw [cellMeasure,integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le,smul_eq_mul]
    exact h.symm.trans total
  exact ⟨d,g,rep,pospoint,mass,lap,g₂,signed,signedCap⟩

/-- Nonnegative folded densities with a common ceiling and a uniformly cubic signed
remainder give the equation on each prescribed measure limit. A strict positive floor
is needed only when this limit is used for the inverse. -/
theorem gibbs_signed_density_limit (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ)
    {ν : Measure Cell} [IsFiniteMeasure ν] (limit : IsGibbsLimit M β ν)
    (V : Cell → ℝ) (hV : MemLp V 2 μcell) {m U K : ℝ} (hm : 0 ≤ m)
    (est : ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      (∀ᵐ x ∂μcell, m ≤ B.primitiveDensity x ∧ B.primitiveDensity x ≤ U) ∧
      ∃ R : Cell → ℝ, MemLp R 3 μcell ∧ eLpNorm R 3 μcell ≤ ENNReal.ofReal K ∧
        IsLaplacian Λ B.primitiveDensity (fun x => R x - 4 * V x * B.primitiveDensity x)) :
    ∃ (d : C(Cell,ℝ)) (g : Cell → ℝ),
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (d x)) ∧
      (∀ x, m ≤ d x ∧ d x ≤ U) ∧ (∫ x, d x ∂cellMeasure Λ) = M.q ∧
      IsLaplacian Λ d g ∧ MemLp g 2 μcell ∧ MemLp (fun x => g x + 4 * V x * d x) 3 μcell ∧
      eLpNorm (fun x => g x + 4 * V x * d x) 3 μcell ≤ ENNReal.ofReal K := by
  exact gibbs_signed_density_limit_eventually Λ M β limit V hV hm (Eventually.of_forall est)

end ThermalCrystals.PhysicalBoundary
