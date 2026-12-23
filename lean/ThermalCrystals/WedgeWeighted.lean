module

public import ThermalCrystals.TraceForm
public import ThermalCrystals.LocalWeightedWindowKets

/-! # Weighted norms of antisymmetrized functions

Let `u` be supported where exactly the electrons with labels in `I` are in `U`, and antisymmetric
under the permutations that preserve `I`. Antisymmetrizing `u` multiplies its squared norm by the
number `N!/|H|` of sets of labels, where `H` is the group of these permutations. The same holds
for `∫ V |u|²` with every nonnegative symmetric function `V`: for bounded `V` one multiplies `u`
by `√V`, and the general case follows by monotone convergence. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.Interacting
variable {N : ℕ}

/-- Multiplication by a bounded real function. -/
def weightMul (S : Lattice) (a : SectorConfig N → ℝ) (ma : Measurable a) (C : ℝ)
    (ha : ∀ x, |a x| ≤ C) (u : SpaceSpinL2 S N) : SpaceSpinL2 S N :=
  (MemLp.of_le_mul (c := C) (Lp.memLp u)
    ((Complex.continuous_ofReal.measurable.comp ma).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun x => by
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))).toLp
    (fun x => (a x : ℂ) * u x)

theorem weightMul_ae (S : Lattice) (a : SectorConfig N → ℝ) (ma : Measurable a) (C : ℝ)
    (ha : ∀ x, |a x| ≤ C) (u : SpaceSpinL2 S N) :
    ⇑(weightMul S a ma C ha u) =ᵐ[fermionConfigMeasure S N] fun x => (a x : ℂ) * u x :=
  MemLp.coeFn_toLp _

/-- The identity `∫ V |W|² = (N!/|H|) ∫ V |u|²` for the antisymmetrized function `W` of `u` and a
bounded symmetric function `V ≥ 0`. -/
theorem chamberWedge_weighted_bounded (S : Lattice) (I : Finset (Fin N)) (U : Set Cell)
    (u : SpaceSpinL2 S N)
    (hsupp : ∀ᵐ x ∂fermionConfigMeasure S N, x ∉ labelRegion I U → u x = 0)
    (halt : ∀ σ ∈ chamberStabilizer I, fermionPerm S σ u = ((Equiv.Perm.sign σ:ℤ):ℂ) • u)
    (r : SectorConfig N → ℝ) (mr : Measurable r) (r0 : ∀ x, 0 ≤ r x) (C : ℝ) (rC : ∀ x, r x ≤ C)
    (sym : ∀ x (σ : Equiv.Perm (Fin N)), r (x ∘ σ) = r x) :
    ∫⁻ x, ENNReal.ofReal (r x * ‖chamberWedge S I u x‖^2) ∂fermionConfigMeasure S N =
      ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin N)):ℝ) / (chamberStabilizer I).card) *
        ∫⁻ x, ENNReal.ofReal (r x * ‖u x‖^2) ∂fermionConfigMeasure S N := by
  classical
  let a := fun x => Real.sqrt (r x)
  have ma : Measurable a := mr.sqrt
  have ha : ∀ x, |a x| ≤ Real.sqrt C := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (rC x)
  have asym : ∀ x (σ : Equiv.Perm (Fin N)), a (x ∘ σ) = a x := fun x σ => by simp only [a, sym]
  have asq : ∀ x, a x ^ 2 = r x := fun x => Real.sq_sqrt (r0 x)
  let u' := weightMul S a ma _ ha u
  have rep : ⇑u' =ᵐ[fermionConfigMeasure S N] fun x => (a x : ℂ) * u x := weightMul_ae S a ma _ ha u
  have hsupp' : ∀ᵐ x ∂fermionConfigMeasure S N, x ∉ labelRegion I U → u' x = 0 := by
    filter_upwards [rep, hsupp] with x hx hs
    intro h
    rw [hx, hs h, mul_zero]
  have halt' : ∀ σ ∈ chamberStabilizer I, fermionPerm S σ u' = ((Equiv.Perm.sign σ:ℤ):ℂ) • u' := by
    intro σ hσ
    have e2 := fermionPerm_apply_ae σ u
    rw [halt σ hσ] at e2
    apply Lp.ext
    filter_upwards [fermionPerm_apply_ae σ u', (perm_preserving S σ).quasiMeasurePreserving.ae rep,
      Lp.coeFn_smul (((Equiv.Perm.sign σ:ℤ):ℂ)) u', Lp.coeFn_smul (((Equiv.Perm.sign σ:ℤ):ℂ)) u, e2, rep]
      with x h1 h3 h4 h5 h6 h7
    rw [h1, h3, h4]
    simp only [Pi.smul_apply, smul_eq_mul] at h5 ⊢
    rw [asym, ← h6, h5, h7]
    ring
  have wedge : ⇑(chamberWedge S I u') =ᵐ[fermionConfigMeasure S N]
      fun x => (a x : ℂ) * chamberWedge S I u x := by
    have reps := ae_all_iff.2 (fun σ : Equiv.Perm (Fin N) => (perm_preserving S σ).quasiMeasurePreserving.ae rep)
    filter_upwards [chamberWedge_apply_ae S I u', chamberWedge_apply_ae S I u, reps] with x h1 h2 h3
    rw [h1, h2, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [h3 σ, asym]
    ring
  have mass := chamberWedge_mass S I U u' hsupp' halt'
  have sq (f : SpaceSpinL2 S N) (g : SpaceSpinL2 S N)
      (hg : ⇑g =ᵐ[fermionConfigMeasure S N] fun x => (a x : ℂ) * f x) :
      ENNReal.ofReal (‖g‖^2) = ∫⁻ x, ENNReal.ofReal (r x * ‖f x‖^2) ∂fermionConfigMeasure S N := by
    rw [TraceForm.ofReal_L2_norm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, asq]
  rw [← sq _ _ wedge, ← sq _ _ rep, mass, ENNReal.ofReal_mul (by positivity)]

/-- The identity `∫ V |W|² = (N!/|H|) ∫ V |u|²` in `[0, ∞]` for every symmetric function `V ≥ 0`.
-/
theorem chamberWedge_weighted_mass (S : Lattice) (I : Finset (Fin N)) (U : Set Cell)
    (u : SpaceSpinL2 S N)
    (hsupp : ∀ᵐ x ∂fermionConfigMeasure S N, x ∉ labelRegion I U → u x = 0)
    (halt : ∀ σ ∈ chamberStabilizer I, fermionPerm S σ u = ((Equiv.Perm.sign σ:ℤ):ℂ) • u)
    (V : SectorConfig N → ℝ) (mV : Measurable V) (V0 : ∀ x, 0 ≤ V x)
    (sym : ∀ x (σ : Equiv.Perm (Fin N)), V (x ∘ σ) = V x) :
    ∫⁻ x, ENNReal.ofReal (V x * ‖chamberWedge S I u x‖^2) ∂fermionConfigMeasure S N =
      ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin N)):ℝ) / (chamberStabilizer I).card) *
        ∫⁻ x, ENNReal.ofReal (V x * ‖u x‖^2) ∂fermionConfigMeasure S N := by
  classical
  let r := fun (k : ℕ) x => min (V x) k
  have each (k : ℕ) := chamberWedge_weighted_bounded S I U u hsupp halt (r k)
    (mV.min measurable_const) (fun x => le_min (V0 x) k.cast_nonneg) k (fun x => min_le_right _ _)
    (fun x σ => by simp only [r, sym])
  have lim (f : SectorConfig N → ℂ) (hf : AEStronglyMeasurable f (fermionConfigMeasure S N)) :
      ∫⁻ x, ENNReal.ofReal (V x * ‖f x‖^2) ∂fermionConfigMeasure S N =
        ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (r k x * ‖f x‖^2) ∂fermionConfigMeasure S N := by
    rw [← lintegral_iSup']
    · refine lintegral_congr fun x => ?_
      refine le_antisymm ?_ (iSup_le fun k => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
      refine le_iSup_of_le ⌈V x⌉₊ (le_of_eq ?_)
      simp only [r, min_eq_left (Nat.le_ceil (V x))]
    · intro k
      exact (((mV.min measurable_const).aemeasurable).mul (hf.norm.pow 2).aemeasurable).ennreal_ofReal
    · refine ae_of_all _ fun x k k' hk => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_min_left _ (by exact_mod_cast hk)) (sq_nonneg _))
  rw [lim _ (Lp.aestronglyMeasurable _), lim _ (Lp.aestronglyMeasurable _), ENNReal.mul_iSup]
  exact iSup_congr each

/-! ### Antisymmetrized products of inside and outside electrons -/

section Wave
variable {n m : ℕ}

/-- For almost every position `y` of the inside electrons, and for every antisymmetric function
`φ` of the inside electrons supported in `U`, `∫ V |W|² = (N!/|H|) ∫∫ V(z, b) |φ(z)|²
|col_y(b)|²`, where `W` is the antisymmetrized product of `φ` and the exterior column `col_y`. -/
theorem chamberWave_weighted (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) (v : SpaceSpinL2 S N) (hv : v ∈ FermionSpace S N) :
    ∀ᵐ y ∂fermionConfigMeasure S n, ∀ (φ : C(SectorConfig n,ℂ)),
      (∀ z, z ∉ chamberPositions U → φ z=0) →
      (∀ (α : Equiv.Perm (Fin n)) z, φ (z ∘ α) = ((Equiv.Perm.sign α:ℤ):ℂ)*φ z) →
      ∀ (V : SectorConfig N → ℝ), Measurable V → (∀ x, 0 ≤ V x) →
        (∀ x (σ : Equiv.Perm (Fin N)), V (x ∘ σ) = V x) →
        ∫⁻ x, ENNReal.ofReal (V x * ‖chamberWaveExtension S e U v y φ x‖^2) ∂fermionConfigMeasure S N =
          ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin N)):ℝ) / (chamberStabilizer (insideLabels e)).card) *
            ∫⁻ z, ∫⁻ b, ENNReal.ofReal (V (chamberJoin e (z,b)) *
              (‖φ z‖^2 * ‖chamberColumn S e U v y b‖^2)) ∂fermionConfigMeasure S m ∂fermionConfigMeasure S n := by
  classical
  let μ := fermionConfigMeasure S n
  let ν := fermionConfigMeasure S m
  let ρ := fermionConfigMeasure S N
  let E := chamberJoin e
  let I := insideLabels e
  have mp := chamberJoin_preserving S e
  filter_upwards [exists_chamberProduct S e U hU v hv] with y product
  intro φ support sign V mV V0 Vsym
  obtain ⟨u, rep, ref, equiv, wedge⟩ := product φ support sign
  let exterior := chamberColumn S e U v y
  let F := fun q : SectorConfig n × SectorConfig m => φ q.1 * exterior q.2
  have me : Measurable exterior := (measurable_chamberColumn S e U hU v).comp (measurable_const.prodMk measurable_id)
  have mf : Measurable F := (φ.continuous.measurable.comp measurable_fst).mul (me.comp measurable_snd)
  have sqF (q : SectorConfig n × SectorConfig m) : ‖F q‖^2 = ‖φ q.1‖^2*‖exterior q.2‖^2 := by simp [F,mul_pow]
  have mass := chamberWedge_weighted_mass S I U u ref equiv V mV V0 Vsym
  have lhs : ∫⁻ x, ENNReal.ofReal (V x * ‖chamberWaveExtension S e U v y φ x‖^2) ∂ρ =
      ∫⁻ x, ENNReal.ofReal (V x * ‖chamberWedge S I u x‖^2) ∂ρ := by
    refine lintegral_congr_ae ?_
    filter_upwards [wedge] with x hx
    rw [hx]
  have rhs : ∫⁻ x, ENNReal.ofReal (V x * ‖u x‖^2) ∂ρ =
      ∫⁻ z, ∫⁻ b, ENNReal.ofReal (V (E (z,b)) * (‖φ z‖^2 * ‖exterior b‖^2)) ∂ν ∂μ := by
    have h1 : ∫⁻ x, ENNReal.ofReal (V x * ‖u x‖^2) ∂ρ =
        ∫⁻ x, ENNReal.ofReal (V x * ‖F (E.symm x)‖^2) ∂ρ := by
      refine lintegral_congr_ae ?_
      filter_upwards [rep] with x hx
      rw [hx, Function.comp_apply]
    rw [h1, ← mp.lintegral_comp_emb E.measurableEmbedding]
    simp only [E, MeasurableEquiv.symm_apply_apply]
    have mg : Measurable (fun q : SectorConfig n × SectorConfig m =>
        ENNReal.ofReal (V (chamberJoin e q) * ‖F q‖^2)) :=
      ((mV.comp (chamberJoin e).measurable).mul (mf.norm.pow_const 2)).ennreal_ofReal
    rw [lintegral_prod _ mg.aemeasurable]
    simp only [sqF]
    rfl
  rw [lhs, mass, rhs]

/-- The same identity for the trial vectors, with their weight `p(y)` and the Slater determinant
`φ_y`. -/
theorem weightedWindow_weighted (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) (v : SpaceSpinL2 S N) (hv : v ∈ FermionSpace S N)
    (p : SectorConfig n → ℝ) (p0 : ∀ y, 0 ≤ p y) (f : SectorConfig n → Fin n → C(Cell,ℝ))
    (supp : ∀ y, 0 < p y → ∀ i θ, θ ∉ U → f y i θ = 0) :
    ∀ᵐ y ∂fermionConfigMeasure S n, ∀ (V : SectorConfig N → ℝ), Measurable V → (∀ x, 0 ≤ V x) →
      (∀ x (σ : Equiv.Perm (Fin N)), V (x ∘ σ) = V x) →
      ∫⁻ x, ENNReal.ofReal (V x * ‖weightedWindowExtension S e U v p f y x‖^2) ∂fermionConfigMeasure S N =
        ENNReal.ofReal (p y) *
          (ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin N)):ℝ) / (chamberStabilizer (insideLabels e)).card) *
            ∫⁻ z, ∫⁻ b, ENNReal.ofReal (V (chamberJoin e (z,b)) *
              (‖(fixedSpinTrial (fun i => (y i).2) (boxSlater (fun i => f y i)) z : ℂ)‖^2 *
                ‖chamberColumn S e U v y b‖^2)) ∂fermionConfigMeasure S m ∂fermionConfigMeasure S n) := by
  classical
  filter_upwards [chamberWave_weighted S e U hU v hv] with y hy
  intro V mV V0 Vsym
  rcases (p0 y).eq_or_lt with h0 | pos
  · simp [weightedWindowExtension, ← h0]
  let old := fun i => (y i).2
  let wave : C(SectorConfig n,ℂ) :=
    ⟨fun z => (fixedSpinTrial old (boxSlater (fun i => f y i)) z : ℂ), Interacting.continuous_fixedSpinSlater old (f y)⟩
  have hw := hy wave
    (by
      intro z hz
      obtain ⟨i,hi⟩ : ∃ i, (z i).1 ∉ U := by simpa [chamberPositions] using hz
      have h₁ := boxSlater_eq_zero_outside (fun i => (f y i : Cell → ℝ)) U (supp y pos) (fun i => (z i).1) i hi
      simp [wave,fixedSpinTrial,h₁])
    (by
      intro α z
      change (fixedSpinTrial old _ (z ∘ α) : ℂ) = _ * _
      rw [fixedSpinTrial_antisymmetric]
      push_cast
      rfl) V mV V0 Vsym
  have amp : ∀ x, ‖weightedWindowExtension S e U v p f y x‖^2 =
      p y * ‖chamberWaveExtension S e U v y wave x‖^2 := fun x => by
    simp only [weightedWindowExtension, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (p0 y)]
    rfl
  have e1 : ∫⁻ x, ENNReal.ofReal (V x * ‖weightedWindowExtension S e U v p f y x‖^2) ∂fermionConfigMeasure S N =
      ENNReal.ofReal (p y) * ∫⁻ x, ENNReal.ofReal (V x * ‖chamberWaveExtension S e U v y wave x‖^2)
        ∂fermionConfigMeasure S N := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [amp, ← ENNReal.ofReal_mul (p0 y)]
    ring_nf
  rw [e1, hw]
  rfl

end Wave

end ThermalCrystals.Interacting
