import ThermalCrystals.SharedWardDirectionalGraph
import ThermalCrystals.SharedWardPairProfile
import ThermalCrystals.SharedWardPlateauPair
import ThermalCrystals.GibbsLocalKinetic

/-! # The pair shear of the physical configuration space (WF)

Moving one partner `c` by an integer multiple of the position of a tag `t ≠ c`
preserves the physical space–spin measure. Its pullback acts on the many-body
Fourier basis by the transposed shear of frequencies `n_t ↦ n_t - n_c`. Hence it
preserves the many-body `H¹` and `H²` domains, commutes with the Cartesian
derivative of the partner, and turns the relative pair cutoff `P(x_c - x_t)` into
the one-body cutoff `P(x_c)` of the partner. This is the change of variables that
centres the short-partner Hardy inequality at the tag. -/

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate ENNReal
namespace ThermalCrystals.SharedWard
open PhysicalBoundary
variable {N : ℕ}

/-- Move the partner `c` by `s` times the position of the tag `t`; spins are kept. -/
def pairShear (t c : Fin N) (s : ℤ) (q : SectorConfig N) : SectorConfig N :=
  Function.update q c ((q c).1 + s • (q t).1, (q c).2)

theorem pairShear_ne (t c : Fin N) (s : ℤ) (q : SectorConfig N) {i : Fin N} (h : i ≠ c) :
    pairShear t c s q i = q i := Function.update_of_ne h _ _

theorem pairShear_self (t c : Fin N) (s : ℤ) (q : SectorConfig N) :
    pairShear t c s q c = ((q c).1 + s • (q t).1, (q c).2) := Function.update_self _ _ _

theorem pairShear_add {t c : Fin N} (ht : t ≠ c) (s r : ℤ) (q : SectorConfig N) :
    pairShear t c s (pairShear t c r q) = pairShear t c (s + r) q := by
  funext i
  by_cases h : i = c
  · subst h
    rw [pairShear_self, pairShear_self, pairShear_self, pairShear_ne _ _ _ _ ht, add_smul,
      add_assoc, add_comm (s • (q t).1)]
  · rw [pairShear_ne _ _ _ _ h, pairShear_ne _ _ _ _ h, pairShear_ne _ _ _ _ h]

theorem pairShear_zero (t c : Fin N) (q : SectorConfig N) : pairShear t c 0 q = q := by
  funext i
  by_cases h : i = c
  · subst h; rw [pairShear_self, zero_smul, add_zero]
  · rw [pairShear_ne _ _ _ _ h]

theorem continuous_pairShear (t c : Fin N) (s : ℤ) : Continuous (pairShear t c s) := by
  apply continuous_pi
  intro i
  by_cases h : i = c
  · subst h
    simp only [pairShear_self]
    fun_prop
  · simp only [pairShear_ne _ _ _ _ h]
    fun_prop

/-- A translation of the spatial label preserves the physical space–spin measure. -/
theorem spaceSpin_translate (S : Lattice) (v : Cell) :
    MeasurePreserving (fun x : Cell × Fin 2 => (x.1 + v, x.2)) (spaceSpinMeasure S)
      (spaceSpinMeasure S) := by
  have h : MeasurePreserving (v + ·) μcell μcell := by
    unfold μcell
    exact measurePreserving_add_left _ v
  have h' : MeasurePreserving (· + v) μcell μcell := by
    simpa only [add_comm v] using h
  have hh : MeasurePreserving (· + v) (cellMeasure S) (cellMeasure S) := h'.smul_measure _
  exact hh.prod (MeasurePreserving.id (Measure.count : Measure (Fin 2)))

theorem pairShear_preserving (S : Lattice) {t c : Fin N} (ht : t ≠ c) (s : ℤ) :
    MeasurePreserving (pairShear t c s) (fermionConfigMeasure S N) (fermionConfigMeasure S N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := c.pos; omega⟩
  obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq ht
  let μ1 := spaceSpinMeasure S
  let μn := fermionConfigMeasure S n
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cell × Fin 2) c
  have he : MeasurePreserving e (fermionConfigMeasure S (n+1)) (μ1.prod μn) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) c
  let g : SectorConfig n → Cell × Fin 2 → Cell × Fin 2 := fun r x => (x.1 + s • (r t').1, x.2)
  have hg : Measurable (Function.uncurry g) := by
    have : Continuous (Function.uncurry g) := by
      dsimp only [g, Function.uncurry]
      fun_prop
    exact this.measurable
  have sk : MeasurePreserving (fun p : SectorConfig n × (Cell × Fin 2) => (p.1, g p.1 p.2))
      (μn.prod μ1) (μn.prod μ1) :=
    (MeasurePreserving.id μn).skew_product hg
      (ae_of_all _ fun r => (spaceSpin_translate S (s • (r t').1)).map_eq)
  have F := (Measure.measurePreserving_swap (μ := μn) (ν := μ1)).comp
    (sk.comp (Measure.measurePreserving_swap (μ := μ1) (ν := μn)))
  have all := (he.symm e).comp (F.comp he)
  convert all using 1
  funext q i
  simp only [Function.comp_apply, Prod.swap, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
    MeasurableEquiv.piFinSuccAbove_apply, g]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth]
  rcases Fin.eq_self_or_eq_succAbove c i with rfl | ⟨j, rfl⟩
  · rw [pairShear_self, Fin.insertNth_apply_same]
  · rw [pairShear_ne _ _ _ _ (Fin.succAbove_ne c j), Fin.insertNth_apply_succAbove]
    rfl

/-- Pullback of a configuration wave by the pair shear. -/
def shearPull (S : Lattice) {t c : Fin N} (ht : t ≠ c) (s : ℤ) :
    SpaceSpinL2 S N →ₗᵢ[ℂ] SpaceSpinL2 S N :=
  Lp.compMeasurePreservingₗᵢ ℂ (pairShear t c s) (pairShear_preserving S ht s)

theorem shearPull_ae (S : Lattice) {t c : Fin N} (ht : t ≠ c) (s : ℤ) (f : SpaceSpinL2 S N) :
    ⇑(shearPull S ht s f) =ᵐ[fermionConfigMeasure S N] fun q => f (pairShear t c s q) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem shearPull_shearPull (S : Lattice) {t c : Fin N} (ht : t ≠ c) (s r : ℤ)
    (f : SpaceSpinL2 S N) : shearPull S ht r (shearPull S ht s f) = shearPull S ht (s + r) f := by
  apply Lp.ext
  filter_upwards [shearPull_ae S ht r (shearPull S ht s f),
    (pairShear_preserving S ht r).quasiMeasurePreserving.ae (shearPull_ae S ht s f),
    shearPull_ae S ht (s + r) f] with q h₁ h₂ h₃
  rw [h₁, h₂, h₃, pairShear_add ht]

theorem shearPull_inv (S : Lattice) {t c : Fin N} (ht : t ≠ c) (f : SpaceSpinL2 S N) :
    shearPull S ht (-1) (shearPull S ht 1 f) = f := by
  rw [shearPull_shearPull]
  apply Lp.ext
  filter_upwards [shearPull_ae S ht (1 + -1) f] with q h
  rw [h, show (1:ℤ) + -1 = 0 by norm_num, pairShear_zero]

/-! ## Action on the Fourier basis -/

/-- The transposed shear of frequencies. -/
def shearFreq (t c : Fin N) (n : SectorFreq N) : SectorFreq N :=
  Function.update n t (n t - n c)

theorem shearFreq_ne {t c : Fin N} (n : SectorFreq N) {i : Fin N} (h : i ≠ t) :
    shearFreq t c n i = n i := Function.update_of_ne h _ _

theorem shearFreq_self (t c : Fin N) (n : SectorFreq N) :
    shearFreq t c n t = n t - n c := Function.update_self _ _ _

/-- The frequency shear is a bijection. -/
def shearFreqEquiv {t c : Fin N} (ht : t ≠ c) : SectorFreq N ≃ SectorFreq N where
  toFun := shearFreq t c
  invFun n := Function.update n t (n t + n c)
  left_inv n := by
    funext i
    dsimp only
    by_cases h : i = t
    · subst h
      simp only [Function.update_self, shearFreq_self, shearFreq_ne _ ht.symm, sub_add_cancel]
    · rw [Function.update_of_ne h, shearFreq_ne _ h]
  right_inv n := by
    funext i
    dsimp only
    by_cases h : i = t
    · subst h
      simp only [shearFreq_self, Function.update_self, Function.update_of_ne ht.symm, add_sub_cancel_right]
    · rw [shearFreq_ne _ h, Function.update_of_ne h]

private theorem mFourier_sub (k : Fin 3 → ℤ) (x y : Cell) :
    UnitAddTorus.mFourier k (x - y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
  have one (t : ℤ) (x y : UnitAddCircle) :
      fourier (T := 1) t (x - y) = fourier (T := 1) t x * fourier (T := 1) (-t) y := by
    rw [sub_eq_add_neg, fourier_apply, smul_add, smul_neg, AddCircle.toCircle_add, Circle.coe_mul,
      ← fourier_apply, ← neg_smul, ← fourier_apply]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.neg_apply, one,
    Finset.prod_mul_distrib]

private theorem mFourier_mul (a b : Fin 3 → ℤ) (x : Cell) :
    UnitAddTorus.mFourier a x * UnitAddTorus.mFourier b x = UnitAddTorus.mFourier (a + b) x := by
  have one (s r : ℤ) (x : UnitAddCircle) :
      fourier (T := 1) s x * fourier (T := 1) r x = fourier (T := 1) (s + r) x := by
    rw [fourier_apply, fourier_apply, fourier_apply, add_smul, AddCircle.toCircle_add, Circle.coe_mul]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← one,
    Finset.prod_mul_distrib]

private theorem mFourier_neg_mul (k : Fin 3 → ℤ) (x : Cell) :
    UnitAddTorus.mFourier (-k) x * UnitAddTorus.mFourier k x = 1 := by
  rw [mFourier_mul, neg_add_cancel]
  simp [UnitAddTorus.mFourier]

theorem modeValue_shear (S : Lattice) {t c : Fin N} (ht : t ≠ c) (σ : SectorSpin N)
    (n : SectorFreq N) (q : SectorConfig N) :
    sectorModeValue S σ n (pairShear t c (-1) q) = sectorModeValue S σ (shearFreq t c n) q := by
  classical
  let A := UnitAddTorus.mFourier (-(n c)) (q t).1
  let B := UnitAddTorus.mFourier (n c) (q t).1
  let φ : Fin N → ℂ := fun i => (if i = c then A else 1) * (if i = t then B else 1)
  change (∏ i, (constantOrbitalValue S * UnitAddTorus.mFourier (n i) (pairShear t c (-1) q i).1) *
      (if (pairShear t c (-1) q i).2 = σ i then (1:ℂ) else 0)) =
    ∏ i, (constantOrbitalValue S * UnitAddTorus.mFourier (shearFreq t c n i) (q i).1) *
      (if (q i).2 = σ i then (1:ℂ) else 0)
  have term (i : Fin N) :
      (constantOrbitalValue S * UnitAddTorus.mFourier (n i) (pairShear t c (-1) q i).1) *
        (if (pairShear t c (-1) q i).2 = σ i then (1:ℂ) else 0) =
      ((constantOrbitalValue S * UnitAddTorus.mFourier (shearFreq t c n i) (q i).1) *
        (if (q i).2 = σ i then (1:ℂ) else 0)) * φ i := by
    by_cases hc : i = c
    · subst hc
      have hf : shearFreq t i n i = n i := shearFreq_ne n (Ne.symm ht)
      simp only [pairShear_self, φ, ↓reduceIte, if_neg (Ne.symm ht), mul_one, hf, neg_smul, one_smul,
        ← sub_eq_add_neg, mFourier_sub, A]
      ring
    · rw [pairShear_ne _ _ _ _ hc]
      by_cases htt : i = t
      · subst htt
        simp only [φ, if_neg hc, ↓reduceIte, one_mul, shearFreq_self, B]
        rw [show n i = (n i - n c) + n c by abel, ← mFourier_mul, add_sub_cancel_right]
        ring
      · simp only [φ, if_neg hc, if_neg htt, mul_one, shearFreq_ne _ htt]
  rw [Finset.prod_congr rfl (fun i _ => term i), Finset.prod_mul_distrib]
  have hφ : ∏ i, φ i = 1 := by
    simp only [φ, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    exact mFourier_neg_mul _ _
  rw [hφ, mul_one]

theorem shearPull_mode (S : Lattice) {t c : Fin N} (ht : t ≠ c) (σ : SectorSpin N)
    (n : SectorFreq N) : shearPull S ht (-1) (sectorMode S σ n) = sectorMode S σ (shearFreq t c n) := by
  apply Lp.ext
  filter_upwards [shearPull_ae S ht (-1) (sectorMode S σ n),
    (pairShear_preserving S ht (-1)).quasiMeasurePreserving.ae (sectorMode_apply_ae S σ n),
    sectorMode_apply_ae S σ (shearFreq t c n)] with q h₁ h₂ h₃
  rw [h₁, h₂, h₃, modeValue_shear S ht]

/-- The Fourier coefficients of the sheared wave are those of the original wave at
the sheared frequency. -/
theorem sectorCoeff_shearPull (S : Lattice) {t c : Fin N} (ht : t ≠ c) (f : SpaceSpinL2 S N)
    (σ : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (shearPull S ht 1 f) σ n = sectorCoeff S f σ (shearFreq t c n) := by
  unfold sectorCoeff
  rw [← (shearPull S ht (-1)).inner_map_map, shearPull_mode, shearPull_inv]

/-! ## Sobolev domains -/

private theorem shear_momentum_add (S : Lattice) (a b : Fin 3 → ℤ) :
    S.momentum 0 (a + b) = S.momentum 0 a + S.momentum 0 b := by
  unfold Lattice.momentum
  have : (fun i => ((a + b) i : ℝ) + (0 : Fin 3 → ℝ) i) =
      (fun i => (a i : ℝ) + (0 : Fin 3 → ℝ) i) + (fun i => (b i : ℝ) + (0 : Fin 3 → ℝ) i) := by
    funext i; simp
  rw [this, Matrix.mulVec_add, smul_add]

theorem kin_add_le (S : Lattice) (a b : Fin 3 → ℤ) :
    S.kin 0 (a + b) ≤ 2 * S.kin 0 a + 2 * S.kin 0 b := by
  unfold Lattice.kin
  rw [shear_momentum_add]
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg (S.momentum 0 a i - S.momentum 0 b i)]

theorem sectorSymbol_shear_le (S : Lattice) {t c : Fin N} (ht : t ≠ c) (n : SectorFreq N) :
    sectorSymbol S n ≤ 3 * sectorSymbol S (shearFreq t c n) := by
  classical
  set m := shearFreq t c n
  have hn : n t = m t + m c := by
    simp only [m, shearFreq_self, shearFreq_ne n ht.symm, sub_add_cancel]
  have split (k : SectorFreq N) : sectorSymbol S k =
      S.kin 0 (k t) + ∑ i ∈ Finset.univ.erase t, S.kin 0 (k i) := by
    unfold sectorSymbol
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have rest : ∑ i ∈ Finset.univ.erase t, S.kin 0 (n i) = ∑ i ∈ Finset.univ.erase t, S.kin 0 (m i) :=
    Finset.sum_congr rfl fun i hi => by
      show S.kin 0 (n i) = S.kin 0 (shearFreq t c n i)
      rw [shearFreq_ne n (Finset.ne_of_mem_erase hi)]
  have hc : S.kin 0 (m c) ≤ ∑ i ∈ Finset.univ.erase t, S.kin 0 (m i) :=
    Finset.single_le_sum (f := fun i => S.kin 0 (m i)) (fun i _ => by unfold Lattice.kin; positivity)
      (Finset.mem_erase.mpr ⟨ht.symm, Finset.mem_univ c⟩)
  have k0 : 0 ≤ S.kin 0 (m t) := by unfold Lattice.kin; positivity
  have r0 : 0 ≤ ∑ i ∈ Finset.univ.erase t, S.kin 0 (m i) :=
    Finset.sum_nonneg fun i _ => by unfold Lattice.kin; positivity
  rw [split n, split m, rest, hn]
  linarith [kin_add_le S (m t) (m c)]

theorem shearPull_memH1 (S : Lattice) {t c : Fin N} (ht : t ≠ c) {f : SpaceSpinL2 S N}
    (hf : sectorMemH1 S f) : sectorMemH1 S (shearPull S ht 1 f) := by
  intro σ
  have base := ((shearFreqEquiv ht).summable_iff.mpr ((hf σ).mul_left 3))
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by linarith [sectorSymbol_nonneg S n])
    (sq_nonneg _)) (fun n => ?_) base
  rw [sectorCoeff_shearPull]
  change _ ≤ 3 * ((1 + 2 * sectorSymbol S (shearFreq t c n)) * _)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [sectorSymbol_shear_le S ht n, sectorSymbol_nonneg S (shearFreq t c n)]

theorem shearPull_memH2 (S : Lattice) {t c : Fin N} (ht : t ≠ c) {f : SpaceSpinL2 S N}
    (hf : sectorMemH2 S f) : sectorMemH2 S (shearPull S ht 1 f) := by
  intro σ
  have base := ((shearFreqEquiv ht).summable_iff.mpr ((hf σ).mul_left 9))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) base
  rw [sectorCoeff_shearPull]
  change _ ≤ 9 * ((1 + 2 * sectorSymbol S (shearFreq t c n)) ^ 2 * _)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h1 := sectorSymbol_shear_le S ht n
  have h0 := sectorSymbol_nonneg S n
  have h2 := sectorSymbol_nonneg S (shearFreq t c n)
  nlinarith

/-- The partner derivative commutes with the pair shear. -/
theorem first_shearPull (S : Lattice) {t c : Fin N} (ht : t ≠ c) {f : SpaceSpinL2 S N}
    (hf : sectorMemH1 S f) (e : Fin 3) :
    WardPilot.first S (shearPull S ht 1 f) c e = shearPull S ht 1 (WardPilot.first S f c e) := by
  apply sector_ext_coeff
  intro σ n
  rw [first_coefficient S _ (shearPull_memH1 S ht hf), sectorCoeff_shearPull, sectorCoeff_shearPull,
    first_coefficient S _ hf, shearFreq_ne n ht.symm]

/-- The pair shear carries multiplication by a gate to multiplication by the sheared gate. -/
theorem shearPull_mult (S : Lattice) {t c : Fin N} (ht : t ≠ c) (g : GateKinetic.Rep N)
    (f : SpaceSpinL2 S N) :
    shearPull S ht 1 (GateKinetic.mult S g f) =
      GateKinetic.mult S ⟨fun q => g (pairShear t c 1 q), g.continuous.comp (continuous_pairShear t c 1)⟩
        (shearPull S ht 1 f) := by
  apply Lp.ext
  filter_upwards [shearPull_ae S ht 1 (GateKinetic.mult S g f),
    (pairShear_preserving S ht 1).quasiMeasurePreserving.ae (GateKinetic.mult_ae S g f),
    GateKinetic.mult_ae S _ (shearPull S ht 1 f), shearPull_ae S ht 1 f] with q h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- The relative pair cutoff becomes the partner cutoff after the shear. -/
theorem pairProfile_shear {t c : Fin N} (ht : t ≠ c) (P : C(Cell, ℝ)) (q : SectorConfig N) :
    pairProfile c t P (pairShear t c 1 q) = tagCut c P q := by
  simp only [pairProfile, tagCut, ContinuousMap.coe_mk, pairShear_self, pairShear_ne _ _ _ _ ht,
    one_smul, add_sub_cancel_right]

end ThermalCrystals.SharedWard
