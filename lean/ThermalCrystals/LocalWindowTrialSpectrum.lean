module

public import ThermalCrystals.LocalWindowEventOperator
public import ThermalCrystals.GibbsCompactSpectralBasis
public import ThermalCrystals.GibbsTrialVariational

/-! The spectral decomposition of the trial operator, and the comparison of its free energy with
that of the Gibbs state. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology InnerProductSpace Metric
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Interacting

/-- An integral of rank-one operators is compact. -/
theorem ensembleOperator_compact {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (μ : Measure Y) (w : Y → H) :
    IsCompactOperator (ensembleOperator μ w) := by
  let K := compactOperator (RingHom.id ℂ) H H
  let : IsClosed (K : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  let f := fun y => rankOne ℂ (w y) (w y)
  have row y : f y ∈ K := (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (w y))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (w y))
  change (∫ y, f y ∂μ) ∈ K
  by_cases hi : Integrable f μ
  · apply (Submodule.Quotient.mk_eq_zero K).mp
    have zero (y) : K.mkQL (f y)=0 := (Submodule.Quotient.mk_eq_zero K).mpr (row y)
    have h := K.mkQL.integral_comp_comm hi
    simp only [zero,integral_zero] at h
    exact h.symm
  · rw [integral_undef hi]; exact K.zero_mem

/-- A countable sum of such integrals is compact. -/
theorem compact_chamber_mixture {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : J → Type*} [∀ j, MeasurableSpace (Y j)] (μ : ∀ j, Measure (Y j))
    (w : ∀ j, Y j → H) :
    IsCompactOperator ((∑' j, ensembleOperator (μ j) (w j)) : H →L[ℂ] H) := by
  by_cases hs : Summable (fun j => ensembleOperator (μ j) (w j))
  · exact isCompactOperator_of_tendsto hs.hasSum (Eventually.of_forall fun I =>
      (compactOperator (RingHom.id ℂ) H H).sum_mem (fun j (_ : j ∈ I) => ensembleOperator_compact (μ j) (w j)))
  · rw [tsum_eq_zero_of_not_summable hs]; exact (compactOperator (RingHom.id ℂ) H H).zero_mem

/-- Every orthonormal basis of the `N`-electron space is countable. -/
theorem spinHilbertBasis_countable {S : Lattice} {N : ℕ} {ι : Type} (e : HilbertBasis ι ℂ (SpaceSpinL2 S N)) :
    Countable ι := by
  classical
  let mode := fun a : SectorSpin N × SectorFreq N => sectorMode S a.1 a.2
  let supp := fun a => Function.support (fun i => e.repr (mode a) i • e i)
  have count a : (supp a).Countable := (e.hasSum_repr (mode a)).summable.countable_support
  apply Set.countable_univ_iff.mp ((Set.countable_iUnion count).mono ?_)
  intro i _
  by_contra out
  have vanish (s n) : sectorCoeff S (e i) s n = 0 := by
    have z : e.repr (mode (s,n)) i • e i = 0 := by
      by_contra nz
      exact out (Set.mem_iUnion.mpr ⟨(s,n),nz⟩)
    have coeff : e.repr (mode (s,n)) i=0 := (smul_eq_zero.mp z).resolve_right (e.orthonormal.ne_zero i)
    rw [HilbertBasis.repr_apply_apply] at coeff
    change inner ℂ (mode (s,n)) (e i)=0
    rw [← inner_conj_symm (𝕜:=ℂ) (mode (s,n)) (e i),coeff,map_zero]
  have limit := sectorTruncate_tendsto_L2 S (e i)
  simp only [sectorTruncate,vanish,zero_smul,Finset.sum_const_zero] at limit
  exact (e.orthonormal.ne_zero i) (tendsto_nhds_unique limit tendsto_const_nhds)

/-- A positive compact operator with trace `mass > 0` has an orthonormal basis of eigenvectors
with eigenvalues `mass · qᵢ`, where the `qᵢ` are probabilities. The eigenvectors with `qᵢ > 0` lie
in the space that contains the range. -/
theorem normalized_chamber_spectrum {S : Lattice} {N : ℕ} (T : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N)
    (compact : IsCompactOperator T) (pos : T.IsPositive) (U : Submodule ℂ (SpaceSpinL2 S N))
    (range : ∀ z, T z ∈ U) {mass : ℝ} (hm : 0 < mass)
    (tr : ∀ {ι : Type} [Countable ι] (e : HilbertBasis ι ℂ (SpaceSpinL2 S N)),
      HasSum (fun j => (inner ℂ (e j) (T (e j))).re) mass) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (SpaceSpinL2 S N)) (q : ι → ℝ),
      (∀ i, q i ∈ Icc (0:ℝ) 1) ∧ (∑' i, ENNReal.ofReal (q i))=1 ∧
      (∀ i, T (e i) = ((mass*q i:ℝ):ℂ) • e i) ∧ ∀ i, 0<q i → e i ∈ U := by
  obtain ⟨ι,e,ev,spec⟩ := compact_symmetric_eigenbasis T compact pos.isSymmetric
  let : Countable ι := spinHilbertBasis_countable e
  let q := fun i => (inner ℂ (e i) (T (e i))).re/mass
  have sum : HasSum q 1 := by simpa [q,hm.ne'] using (tr e).div_const mass
  have nn i : 0≤q i := div_nonneg (pos.re_inner_nonneg_right _) hm.le
  have val i : T (e i)=((mass*q i:ℝ):ℂ) • e i := by
    have h : inner ℂ (T (e i)) (e i) = inner ℂ (e i) (T (e i)) := pos.isSymmetric (e i) (e i)
    have re := (ContinuousLinearMap.isPositive_iff_complex T).mp pos (e i)
    have z : inner ℂ (e i) (T (e i)) = ev i := by
      rw [spec,inner_smul_right,inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one]; simp
    have cast : (((inner ℂ (e i) (T (e i))).re:ℝ):ℂ) = ev i := by
      rw [← z,← h]; exact re.1
    rw [spec,← cast,show mass*q i=(inner ℂ (e i) (T (e i))).re by dsimp [q]; field_simp [hm.ne']]
  refine ⟨ι,e,q,fun i => ⟨nn i,(sum.summable.le_tsum i (fun j _ => nn j)).trans_eq sum.tsum_eq⟩,?_,val,?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg nn sum.summable,sum.tsum_eq]; simp
  · intro i hi
    let a : ℂ := (mass*q i:ℝ)
    have nz : a≠0 := Complex.ofReal_ne_zero.mpr (mul_pos hm hi).ne'
    have member := U.smul_mem a⁻¹ (range (e i))
    rw [val] at member
    change a⁻¹ • (a • e i) ∈ U at member
    simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using member

/-- The free energy of the localized Gibbs state `T`, relative to that of the Gibbs state, is at
most the entropy of localization, plus the kinetic energy of the localization function, plus the
energy of the normalized trial operator `R` minus its entropy. -/
def GibbsCell.WindowComparison {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1≤l} (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (D : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x| ≤ 1) (mass : ℝ)
    (R : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3) →L[ℂ] SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) : Prop :=
  let H := SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)
  let T := B.radialSelectedOperator g g.continuous.measurable hg
  let p := ((B.truncatedLaw g) univ).toReal
  let F := canonicalFreeEnergy B.levels
  ∃ (ι : Type) (e : HilbertBasis ι ℂ H) (q : ι → ℝ)
    (κ : Type) (u : HilbertBasis κ ℂ H) (s : κ → ℝ),
    (∀ i, q i ∈ Icc (0:ℝ) 1 ∧ R (e i) = ((mass*q i:ℝ):ℂ) • e i) ∧
    (∑' i, ENNReal.ofReal (q i))=1 ∧
    (∀ i, 0 ≤ s i ∧ T (u i)=(s i:ℂ) • u i) ∧ (∑' i, ENNReal.ofReal (s i))=1 ∧
    ENNReal.ofReal β * (∑' j, ENNReal.ofReal ((B.levels.energy j-F) *
      (inner ℂ (B.ψ j) (T (B.ψ j))).re)) +
        (∑' i, ENNReal.ofReal (Real.negMulLog (q i))) ≤
      (∑' i, ENNReal.ofReal (Real.negMulLog (s i))) + ENNReal.ofReal (-Real.log p) +
      ENNReal.ofReal (β * ((∑ i, ∑ a, ∫ x, (D.d i a x)^2 ∂B.configurationLaw) / (2*p))) +
      ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (B.ψ j) (e i)‖^2 *
        (q i * (β*(B.levels.energy j-F))))

/-- This comparison holds for a trial operator that is a countable sum of integrals of rank-one
operators, with its trace as normalization. -/
theorem GibbsCell.smooth_cutoff_vs_window_ensemble {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1≤l} (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (D : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x| ≤ 1) (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ) = g x)
    (hp : (B.truncatedLaw g) univ ≠ 0)
    {J : Type} {Y : J → Type} [∀ j, MeasurableSpace (Y j)] (μ : ∀ j, Measure (Y j))
    (w : ∀ j, Y j → SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) {mass : ℝ} (hm : 0 < mass) :
    let H := SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)
    let R := ∑' j, ensembleOperator (μ j) (w j)
    R.IsPositive → (∀ z, R z ∈ B.trace.space _) →
    (∀ {ι : Type} [Countable ι] (e : HilbertBasis ι ℂ H),
      HasSum (fun j => (inner ℂ (e j) (R (e j))).re) mass) →
    B.WindowComparison g D hg mass R := by
  intro H R pos member tr
  obtain ⟨ι,e,q,range,massOne,ev,inSector⟩ := normalized_chamber_spectrum R
    (compact_chamber_mixture μ w) pos _ member hm tr
  obtain ⟨κ,u,s,sev,sone,compare⟩ := B.smooth_cutoff_vs_trial g D hg symm hp e q range massOne inSector
  exact ⟨ι,e,q,κ,u,s,fun i => ⟨range i,ev i⟩,massOne,sev,sone,compare⟩

end ThermalCrystals.Interacting
