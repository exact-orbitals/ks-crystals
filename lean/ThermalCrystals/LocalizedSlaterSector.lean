module

public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.CanonicalGibbsWeights
public import ThermalCrystals.BoxSlaterDeterminant

/-! Slater determinants of real orbitals with a spin for each orbital, as functions in the
`N`-electron space. They are normalized, lie in the spin sector of their number of up spins, and
are in `H²` for smooth orbitals, with the sum of the orbital kinetic energies as kinetic energy.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Interacting

/-- The `i`-th orbital with spin `sᵢ`. -/
def spinRow {N : ℕ} (f : Fin N → C(Cell,ℝ)) (s : Fin N → Fin 2)
    (i : Fin N) (z : Cell × Fin 2) : ℝ := if z.2 = s i then f i z.1 else 0

theorem spinRow_continuous {N : ℕ} (f : Fin N → C(Cell,ℝ)) (s : Fin N → Fin 2)
    (i : Fin N) : Continuous (spinRow f s i) := by
  have h : Continuous (fun k : Fin 2 => if k = s i then (1:ℝ) else 0) := continuous_of_discreteTopology
  change Continuous (fun z : Cell × Fin 2 => if z.2 = s i then f i z.1 else 0)
  simpa only [Pi.mul_def, Function.comp_def, mul_ite, mul_one, mul_zero] using
    ((f i).continuous.comp continuous_fst).mul (h.comp continuous_snd)

theorem spinRow_inner (S : Lattice) {N : ℕ} (f : Fin N → C(Cell,ℝ))
    (s : Fin N → Fin 2) (i j : Fin N)
    (horth : ∀ i j, (∫ x, f i x * f j x ∂cellMeasure S) = if i=j then 1 else 0) :
    (∫ z, spinRow f s i z * spinRow f s j z ∂spaceSpinMeasure S) = if i=j then 1 else 0 := by
  let w (k : Fin 2) := (if k=s i then (1:ℝ) else 0)*(if k=s j then 1 else 0)
  have eqn (z : Cell × Fin 2) : spinRow f s i z * spinRow f s j z =
      (f i z.1 * f j z.1) * w z.2 := by
    by_cases hi : z.2=s i <;> by_cases hj : z.2=s j <;> simp [spinRow,w,hi,hj]
  simp only [eqn, spaceSpinMeasure]
  rw [integral_prod_mul (fun x : Cell => f i x * f j x) w,horth]
  by_cases hij : i=j
  · subst j; simp [w,integral_fintype]
  · simp [hij]

/-- The normalized Slater determinant of the orbitals `f` with spins `s`. -/
def localizedSlater {N : ℕ} (f : Fin N → C(Cell,ℝ)) (s : Fin N → Fin 2) :
    C(SectorConfig N, ℂ) where
  toFun x := (boxSlater (spinRow f s) x : ℂ)
  continuous_toFun := by
    apply Complex.continuous_ofReal.comp
    unfold boxSlater
    rw [show (fun x : SectorConfig N => (Real.sqrt N.factorial)⁻¹ *
      (Matrix.of (fun i j => spinRow f s i (x j))).det) =
      (fun x => (Real.sqrt N.factorial)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℤ) * ∏ i, spinRow f s (σ i) (x i)) by
          funext x; simp [Matrix.det_apply']]
    exact continuous_const.mul (continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd Finset.univ fun i _ => (spinRow_continuous f s (σ i)).comp (continuous_apply i)))

private theorem count_on_support {N : ℕ} (f : Fin N → C(Cell,ℝ)) (s : Fin N → Fin 2)
    (x : SectorConfig N) (h : boxSlater (spinRow f s) x ≠ 0) :
    upSpinCount x = (Finset.univ.filter fun i => s i = 0).card := by
  classical
  obtain ⟨σ,hσ⟩ : ∃ σ : Equiv.Perm (Fin N), (∏ i, spinRow f s (σ i) (x i)) ≠ 0 := by
    by_contra! hn
    apply h
    simp [boxSlater,Matrix.det_apply',hn]
  have e (i) : (x i).2 = s (σ i) := by
    by_contra ne
    exact (Finset.prod_ne_zero_iff.mp hσ i (Finset.mem_univ _)) (by simp [spinRow,ne])
  rw [upSpinCount, Finset.card_filter, Finset.card_filter]
  simp_rw [e]
  exact Equiv.sum_comp σ (fun i => if s i = 0 then (1:ℕ) else 0)

/-- The determinant lies in the sector with as many up spins as there are in `s`. -/
theorem localizedSlater_spinSector (S : Lattice) {N : ℕ} (f : Fin N → C(Cell,ℝ))
    (s : Fin N → Fin 2) :
    continuousSectorLp S (localizedSlater f s) ∈
      SpinSector S N (Finset.univ.filter fun i => s i = 0).card := by
  classical
  let u := localizedSlater f s
  let v := continuousSectorLp S u
  let μ := fermionConfigMeasure S N
  have rep : ⇑v =ᵐ[μ] u := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ u
  apply (mem_spinSector _ _).mpr
  constructor
  · apply (mem_fermionSpace _).mpr
    intro σ
    have mp : MeasurePreserving (fun x : SectorConfig N => x ∘ σ) μ μ :=
      measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
        σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
    apply Lp.ext
    filter_upwards [fermionPerm_apply_ae σ v,mp.quasiMeasurePreserving.ae rep,rep,
      Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ)) v] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₄]
    change (boxSlater (spinRow f s) (x ∘ σ) : ℂ) = _ * v x
    rw [h₃,boxSlater_permute]
    push_cast
    rfl
  · filter_upwards [rep] with x hx
    intro hn
    rw [hx]
    change (boxSlater (spinRow f s) x : ℂ) = 0
    exact_mod_cast (by_contra (fun h => hn (count_on_support f s x h)) :
      boxSlater (spinRow f s) x = 0)

/-- For orthonormal orbitals the determinant is normalized. -/
theorem localizedSlater_unit (S : Lattice) {N : ℕ} (f : Fin N → C(Cell,ℝ))
    (s : Fin N → Fin 2)
    (horth : ∀ i j, (∫ x, f i x * f j x ∂cellMeasure S) = if i=j then 1 else 0) :
    ‖continuousSectorLp S (localizedSlater f s)‖ = 1 := by
  let u := localizedSlater f s
  let v := continuousSectorLp S u
  let μ := fermionConfigMeasure S N
  have rep : ⇑v =ᵐ[μ] u := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ u
  have mass := boxSlater_normalized (spaceSpinMeasure S) (spinRow f s)
    (fun i => (spinRow_continuous f s i).memLp_of_hasCompactSupport (.of_compactSpace _))
    (spinRow_inner S f s · · horth)
  have norm : ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
    exact integral_congr_ae (ae_of_all _ fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (v x))
  have val : ‖v‖^2 = 1 := by
    rw [norm]
    apply Eq.trans _ mass
    apply integral_congr_ae
    filter_upwards [rep] with x hx
    rw [hx]
    change ‖(boxSlater (spinRow f s) x : ℂ)‖^2 = _
    simp [Real.norm_eq_abs]
  change ‖v‖ = 1
  nlinarith [norm_nonneg v]

/-- The determinant is bounded. -/
theorem localizedSlater_bounded (S : Lattice) {N : ℕ} (f : Fin N → C(Cell,ℝ))
    (s : Fin N → Fin 2) :
    MemLp (⇑(continuousSectorLp S (localizedSlater f s))) ∞ (fermionConfigMeasure S N) := by
  let u := localizedSlater f s
  let μ := fermionConfigMeasure S N
  exact (memLp_top_of_bound u.continuous.aestronglyMeasurable ‖u‖
    (ae_of_all μ u.norm_coe_le_norm)).ae_eq (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ u).symm

/-- For every spin sector there is a choice of spins for which the determinant lies in the sector.
-/
theorem localizedSlater_trace (S : Lattice) {N : ℕ} (f : Fin N → C(Cell,ℝ)) (t : SpinTrace N) :
    ∃ s : Fin N → Fin 2, continuousSectorLp S (localizedSlater f s) ∈ t.space S := by
  classical
  cases t with
  | full =>
    exact ⟨fun _ => 0, ((mem_spinSector _ _).mp (localizedSlater_spinSector S f _)).1⟩
  | fixed k =>
    obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin N))) (n := k.val) (by simpa using Nat.le_of_lt_succ k.isLt)
    let s (i : Fin N) : Fin 2 := if i ∈ T then 0 else 1
    have eqn : (Finset.univ.filter fun i => s i = 0) = T := by ext i; simp [s]
    exact ⟨s, by simpa only [SpinTrace.space, eqn, hT] using localizedSlater_spinSector S f s⟩

end ThermalCrystals.Interacting

/-! # Regularity and kinetic energy of the determinant -/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.Interacting
variable {N : ℕ}

/-- The value one for equal spins and zero otherwise. -/
private def spinDelta (a b : Fin 2) : ℂ := if a=b then 1 else 0

/-- The product of the orbitals `fᵢ` with spins `sᵢ`. -/
private def tensor (s : Fin N → Fin 2) (f : Fin N → C(Cell,ℂ)) : C(SectorConfig N,ℂ) where
  toFun x := ∏ i, f i (x i).1 * spinDelta (x i).2 (s i)
  continuous_toFun := continuous_finsetProd Finset.univ fun i _ =>
    ((f i).continuous.comp (continuous_fst.comp (continuous_apply i))).mul
      ((continuous_of_discreteTopology (f := fun t => spinDelta t (s i))).comp (continuous_snd.comp (continuous_apply i)))

/-- The Fourier coefficient of one orbital with spin. -/
private def oneCoeff (S : Lattice) (s t : Fin 2) (f : C(Cell,ℂ)) (n : Fin 3 → ℤ) : ℂ :=
  ((constantOrbitalValue S : ℂ)*(S.vol:ℂ)*spinDelta s t) * coeff f n

private theorem tensor_coeff (S : Lattice) (s t : SectorSpin N) (f : Fin N → C(Cell,ℂ))
    (n : SectorFreq N) : sectorCoeff S (continuousSectorLp S (tensor t f)) s n =
      ∏ i, oneCoeff S (s i) (t i) (f i) (n i) := by
  classical
  let μ := fermionConfigMeasure S N
  let v (i : Fin N) (z : Cell × Fin 2) := conj ((constantOrbitalValue S : ℂ) * UnitAddTorus.mFourier (n i) z.1 *
    spinDelta z.2 (s i)) * (f i z.1 * spinDelta z.2 (t i))
  have scalar (i : Fin N) : (∫ z, v i z ∂spaceSpinMeasure S) = oneCoeff S (s i) (t i) (f i) (n i) := by
    let F := fun θ : Cell => UnitAddTorus.mFourier (-(n i)) θ * f i θ
    have eqn (z : Cell × Fin 2) : v i z = ((constantOrbitalValue S:ℂ)*F z.1) *
        (spinDelta z.2 (s i)*spinDelta z.2 (t i)) := by
      by_cases hs : z.2 = s i <;> by_cases ht : z.2 = t i <;>
        simp_all [v,F,spinDelta,UnitAddTorus.mFourier_neg,constantOrbitalValue,mul_assoc]
    simp_rw [eqn]
    rw [integral_prod_mul (fun θ : Cell => (constantOrbitalValue S:ℂ)*F θ)
      (fun z : Fin 2 => spinDelta z (s i)*spinDelta z (t i)),integral_const_mul,cellMeasure,integral_smul_measure,
      ENNReal.toReal_ofReal (vol_pos S).le,Complex.real_smul,integral_count]
    change _ = _ * coeff (f i) (n i)
    have spin : (∑ z, spinDelta z (s i)*spinDelta z (t i)) = spinDelta (s i) (t i) := by
      simp [spinDelta,eq_comm]
    rw [spin]
    change _ * ((S.vol:ℂ)*coeff (f i) (n i)) * _ = _
    ring
  rw [sectorCoeff,L2.inner_def]
  calc
    _ = ∫ x, ∏ i, v i (x i) ∂μ := by
      apply integral_congr_ae
      filter_upwards [sectorMode_apply_ae S s n,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (tensor t f)]
        with x hx hy
      rw [RCLike.inner_apply,hx,hy]
      change (∏ i, f i (x i).1 * spinDelta (x i).2 (t i)) * conj (∏ i,
        (constantOrbitalValue S:ℂ) * UnitAddTorus.mFourier (n i) (x i).1 * spinDelta (x i).2 (s i)) = _
      rw [map_prod,mul_comm,← Finset.prod_mul_distrib]
    _ = _ := by rw [integral_fintype_prod_eq_prod v]; simp only [scalar]

/-- The function `w` is `-Δu`, expressed in Fourier coefficients. -/
private def LapGraph (S : Lattice) (u w : SpaceSpinL2 S N) : Prop :=
  ∀ s n, sectorCoeff S w s n = ((2*sectorSymbol S n : ℝ):ℂ) * sectorCoeff S u s n

private theorem LapGraph.memH2 {S : Lattice} {u w : SpaceSpinL2 S N} (g : LapGraph S u w) :
    sectorMemH2 S u := by
  intro s
  have h := (sectorMode_orthonormal S s).inner_products_summable (u+w)
  apply h.congr
  intro n
  change ‖inner ℂ (sectorMode S s n) (u+w)‖^2 = _
  rw [inner_add_right]
  change ‖sectorCoeff S u s n + sectorCoeff S w s n‖^2 = _
  rw [g,← one_add_mul,← Complex.ofReal_one,← Complex.ofReal_add,norm_mul,
    Complex.norm_real,Real.norm_eq_abs, mul_pow,sq_abs]

private theorem tensor_graph (S : Lattice) (t : SectorSpin N) (f g : Fin N → C(Cell,ℂ))
    (h : ∀ i n, coeff (g i) n = ((-S.lapSymbol n : ℝ):ℂ)*coeff (f i) n) :
    LapGraph S (continuousSectorLp S (tensor t f))
      (∑ j, continuousSectorLp S (tensor t (Function.update f j (g j)))) := by
  classical
  intro s n
  simp only [sectorCoeff,inner_sum]
  change (∑ j, sectorCoeff S (continuousSectorLp S (tensor t (Function.update f j (g j)))) s n) =
    ((2*sectorSymbol S n : ℝ):ℂ) * sectorCoeff S (continuousSectorLp S (tensor t f)) s n
  simp only [tensor_coeff]
  have one (j i) : oneCoeff S (s i) (t i) (Function.update f j (g j) i) (n i) =
      (if i=j then ((2*S.kin 0 (n i):ℝ):ℂ) else 1)*oneCoeff S (s i) (t i) (f i) (n i) := by
    by_cases he : i=j
    · subst i; simp [oneCoeff,h,Lattice.lapSymbol]; ring
    · simp [he]
  simp only [one,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_mul]
  change _ = ((2*sectorSymbol S n : ℝ):ℂ) * _
  congr 1
  simp [sectorSymbol,Finset.mul_sum]

/-- A real function as a complex one. -/
private def realRow (f : C(Cell,ℝ)) : C(Cell,ℂ) := ⟨_, Complex.continuous_ofReal.comp f.continuous⟩

/-- The coefficient of a permutation in the determinant. -/
private def permWeight (σ : Equiv.Perm (Fin N)) : ℂ :=
  ((Real.sqrt (N.factorial:ℝ))⁻¹ : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)

private theorem slater_expansion (S : Lattice) (f : Fin N → C(Cell,ℝ)) (s : SectorSpin N) :
    continuousSectorLp S (localizedSlater f s) = ∑ σ : Equiv.Perm (Fin N),
      permWeight σ • continuousSectorLp S (tensor (s ∘ σ) ((realRow ∘ f) ∘ σ)) := by
  classical
  let F := realRow ∘ f
  let c := @permWeight N
  let U (σ : Equiv.Perm (Fin N)) := continuousSectorLp S (tensor (s ∘ σ) (F ∘ σ))
  have point : localizedSlater f s = ∑ σ, c σ • tensor (s ∘ σ) (F ∘ σ) := by
    ext x
    simp only [localizedSlater,ContinuousMap.coe_mk,boxSlater,Matrix.det_apply',Matrix.of_apply,
      Complex.ofReal_mul,Complex.ofReal_sum, Complex.ofReal_intCast,Complex.ofReal_prod,
      Finset.mul_sum,ContinuousMap.sum_apply,ContinuousMap.coe_smul,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro σ _
    have row (i) : ((spinRow f s (σ i) (x i):ℝ):ℂ) =
        F (σ i) (x i).1 * spinDelta (x i).2 (s (σ i)) := by
      by_cases h : (x i).2=s (σ i) <;> simp [spinRow,spinDelta,h,F,realRow]
    simp only [row,c,permWeight,tensor,Function.comp_apply,ContinuousMap.coe_mk]
    ring
  rw [point]
  exact (map_sum (ContinuousMap.toLp (E:=ℂ) 2 (fermionConfigMeasure S N) ℂ) _ _).trans (by
    simp only [map_smul]
    rfl)

/-- The determinant expansion of the Laplacian, with one orbital replaced by `gᵢ` in each term. -/
private def lapAction (S : Lattice) (f : Fin N → C(Cell,ℝ)) (s : SectorSpin N) (g : Fin N → C(Cell,ℂ)) :=
  ∑ σ : Equiv.Perm (Fin N), permWeight σ • ∑ j, continuousSectorLp S
    (tensor (s ∘ σ) (Function.update ((realRow ∘ f) ∘ σ) j (g (σ j))))

private theorem slater_graph (S : Lattice) (f : Fin N → C(Cell,ℝ)) (s : SectorSpin N)
    (g : Fin N → C(Cell,ℂ)) (hg : ∀ i n, coeff (g i) n =
      ((-S.lapSymbol n : ℝ):ℂ)*coeff (realRow (f i)) n) :
    LapGraph S (continuousSectorLp S (localizedSlater f s)) (lapAction S f s g) := by
  classical
  let U (σ : Equiv.Perm (Fin N)) := continuousSectorLp S (tensor (s ∘ σ) ((realRow ∘ f) ∘ σ))
  let W (σ : Equiv.Perm (Fin N)) := ∑ j, continuousSectorLp S
    (tensor (s ∘ σ) (Function.update ((realRow ∘ f) ∘ σ) j (g (σ j))))
  have graphs (σ) : LapGraph S (U σ) (W σ) :=
    tensor_graph S (s ∘ σ) ((realRow ∘ f) ∘ σ) (g ∘ σ) (fun i n => hg (σ i) n)
  rw [slater_expansion]
  intro t n
  change sectorCoeff S (∑ σ, permWeight σ • W σ) t n =
    ((2*sectorSymbol S n : ℝ):ℂ) * sectorCoeff S (∑ σ, permWeight σ • U σ) t n
  simp only [sectorCoeff,inner_sum,inner_smul_right]
  change (∑ σ, permWeight σ * sectorCoeff S (W σ) t n) = _ * ∑ σ, permWeight σ * sectorCoeff S (U σ) t n
  simp_rw [fun σ => graphs σ t n]
  rw [Finset.mul_sum]
  congr 1; ext σ; ring

/-- For smooth orbitals the determinant is in `H²`. -/
theorem localizedSlater_memH2 (S : Lattice) (f : Fin N → C(Cell,ℝ)) (s : SectorSpin N)
    (hs : ∀ i, IsSmoothCell (⇑(f i))) : sectorMemH2 S (continuousSectorLp S (localizedSlater f s)) := by
  have hF (i) : IsSmoothCell (⇑(realRow (f i))) := Complex.ofRealCLM.contDiff.comp (hs i)
  choose G _ hG using fun i => periodicGreen_smooth_laplacian S (realRow (f i)) (hF i)
  exact (slater_graph S f s G hG).memH2

private theorem LapGraph.kinetic {S : Lattice} {u w : SpaceSpinL2 S N} (g : LapGraph S u w) :
    (2:ℂ)*sectorKin S u u = inner ℂ u w := by
  have dom := g.memH2
  let z := (2:ℂ) • sectorKinOp S u dom
  have same (t n) : sectorCoeff S w t n = sectorCoeff S z t n := by
    rw [g]
    change _ = inner ℂ (sectorMode S t n) ((2:ℂ) • sectorKinOp S u dom)
    rw [inner_smul_right]
    change _ = 2*sectorCoeff S (sectorKinOp S u dom) t n
    rw [sectorCoeff_kinOp]
    push_cast
    ring
  have eqn : w = z := sector_ext_coeff S same
  rw [sectorKin_eq_inner_kinOp S u u dom.memH1 dom,eqn,inner_smul_right]

/-- The inner product of two orbitals with spin. -/
private def rowPair (S : Lattice) (s t : Fin 2) (f g : C(Cell,ℂ)) : ℂ :=
  (∫ θ, (starRingEnd ℂ) (f θ)*g θ ∂cellMeasure S) * spinDelta s t

private theorem tensor_inner (S : Lattice) (s t : SectorSpin N) (f g : Fin N → C(Cell,ℂ)) :
    inner ℂ (continuousSectorLp S (tensor s f)) (continuousSectorLp S (tensor t g)) =
      ∏ i, rowPair S (s i) (t i) (f i) (g i) := by
  let μ := fermionConfigMeasure S N
  let v (i : Fin N) (z : Cell × Fin 2) := ((starRingEnd ℂ) (f i z.1) * g i z.1) *
    (spinDelta z.2 (s i)*spinDelta z.2 (t i))
  have spin (i) : (∑ z, spinDelta z (s i)*spinDelta z (t i)) = spinDelta (s i) (t i) := by simp [spinDelta,eq_comm]
  have single (i) : (∫ z, v i z ∂spaceSpinMeasure S) = rowPair S (s i) (t i) (f i) (g i) := by
    change (∫ z : Cell × Fin 2, _ ∂(cellMeasure S).prod Measure.count) = _
    rw [show v i = fun z => ((starRingEnd ℂ) (f i z.1)*g i z.1) *
      (spinDelta z.2 (s i)*spinDelta z.2 (t i)) from rfl,integral_prod_mul (fun x => (starRingEnd ℂ) (f i x)*g i x)
      (fun z => spinDelta z (s i)*spinDelta z (t i)), integral_count,spin]
    rfl
  rw [L2.inner_def]
  calc
    _ = ∫ x, ∏ i, v i (x i) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (tensor s f),
        ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (tensor t g)] with x hx hy
      rw [RCLike.inner_apply,hx,hy]
      change (∏ i, g i (x i).1 * spinDelta (x i).2 (t i)) * (starRingEnd ℂ)
        (∏ i, f i (x i).1 * spinDelta (x i).2 (s i)) = _
      rw [map_prod,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have cm (a b : Fin 2) : (starRingEnd ℂ) (spinDelta a b) = spinDelta a b := by
        by_cases h : a=b <;> simp [spinDelta,h]
      simp only [v,map_mul,cm]
      ring
    _ = _ := by rw [integral_fintype_prod_eq_prod v]; simp only [single]

private theorem rowPair_orth (S : Lattice) (f : Fin N → C(Cell,ℝ)) (s : SectorSpin N)
    (orth : ∀ i j, (∫ θ, f i θ * f j θ ∂cellMeasure S) = if i=j then 1 else 0) (i j) :
    rowPair S (s i) (s j) (realRow (f i)) (realRow (f j)) = if i=j then 1 else 0 := by
  have val : (∫ θ, (starRingEnd ℂ) (realRow (f i) θ)*realRow (f j) θ ∂cellMeasure S) =
      ((∫ θ, f i θ*f j θ ∂cellMeasure S : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by simp [realRow]
  rw [rowPair,val,orth i j]
  by_cases h : i=j <;> simp [h,spinDelta]

/-- A permutation distinct from another one must differ outside every specified column. -/
theorem other_difference (σ τ : Equiv.Perm (Fin N)) (h : σ ≠ τ) (j : Fin N) :
    ∃ i, i ≠ j ∧ σ i ≠ τ i := by
  by_contra! agree
  have last : σ j = τ j := by
    obtain ⟨k,hk⟩ := τ.surjective (σ j)
    by_cases e : k = j
    · simpa [e] using hk.symm
    · exact (e (σ.injective ((agree k e).trans hk))).elim
  apply h
  ext i
  by_cases e : i = j <;> simp [e,last,agree i]

/-- Twice the kinetic energy of the determinant is the sum over the orbitals of `∫ fᵢ (-Δfᵢ)`. -/
theorem localizedSlater_kinetic_trace (S : Lattice) (f : Fin N → C(Cell,ℝ)) (s : SectorSpin N)
    (g : Fin N → C(Cell,ℂ))
    (hg : ∀ i n, coeff (g i) n = ((-S.lapSymbol n : ℝ):ℂ)*coeff (fun θ => (f i θ : ℂ)) n)
    (orth : ∀ i j, (∫ θ, f i θ*f j θ ∂cellMeasure S) = if i=j then 1 else 0) :
    (2:ℂ)*sectorKin S (continuousSectorLp S (localizedSlater f s)) (continuousSectorLp S (localizedSlater f s)) =
      ∑ i, ∫ θ, (f i θ:ℂ)*g i θ ∂cellMeasure S := by
  classical
  let F := realRow ∘ f
  let e (i : Fin N) := ∫ θ, (f i θ:ℂ)*g i θ ∂cellMeasure S
  let U (σ : Equiv.Perm (Fin N)) := continuousSectorLp S (tensor (s ∘ σ) (F ∘ σ))
  let D (τ : Equiv.Perm (Fin N)) j := continuousSectorLp S (tensor (s ∘ τ) (Function.update (F ∘ τ) j (g (τ j))))
  have ip (σ τ : Equiv.Perm (Fin N)) j : inner ℂ (U σ) (D τ j) =
      if σ=τ then e (τ j) else 0 := by
    rw [show inner ℂ (U σ) (D τ j) = _ from tensor_inner S (s ∘ σ) (s ∘ τ) (F ∘ σ)
      (Function.update (F ∘ τ) j (g (τ j)))]
    by_cases same : σ=τ
    · subst τ
      rw [ite_eq_left rfl,Finset.prod_eq_single j]
      · simp [rowPair,spinDelta,e,F,realRow]
      · intro i _ hi
        simpa [Function.update_of_ne hi, F] using rowPair_orth S f s orth (σ i) (σ i)
      · simp
    · rw [ite_eq_right same]
      obtain ⟨i,hi,hx⟩ := other_difference σ τ same j
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [Function.update_of_ne hi,hx,F] using rowPair_orth S f s orth (σ i) (τ i)
  have weight (σ : Equiv.Perm (Fin N)) :
      (starRingEnd ℂ) (permWeight σ) * permWeight σ = ((N.factorial:ℂ))⁻¹ := by
    have hh : (Real.sqrt (N.factorial:ℝ))^2 = (N.factorial:ℝ) := Real.sq_sqrt (by positivity)
    have c (σ : Equiv.Perm (Fin N)) : (starRingEnd ℂ) (permWeight σ) * permWeight σ =
        (((Real.sqrt (N.factorial:ℝ))⁻¹)^2:ℝ) := by
      obtain he|he := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [permWeight,he,sq]
    rw [c,inv_pow,hh]
    simp
  rw [(slater_graph S f s g hg).kinetic,slater_expansion]
  change inner ℂ (∑ σ, permWeight σ • U σ) (∑ τ, permWeight τ • ∑ j, D τ j) = ∑ i, e i
  have innerτ (τ : Equiv.Perm (Fin N)) :
      inner ℂ (∑ σ, permWeight σ • U σ) (permWeight τ • ∑ j, D τ j) =
        ((N.factorial:ℂ))⁻¹ * ∑ i, e i := by
    rw [sum_inner,Finset.sum_eq_single τ]
    · simp only [inner_smul_left,inner_smul_right,inner_sum,ip,ite_true,← Finset.mul_sum,Equiv.sum_comp]
      rw [← mul_assoc,mul_comm (permWeight τ),weight]
    · intro σ _ ne
      simp [inner_smul_left,inner_smul_right,inner_sum,ip,ne]
    · simp
  rw [inner_sum]
  simp only [innerτ,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_pos N).ne'),one_mul]

end ThermalCrystals.Interacting
