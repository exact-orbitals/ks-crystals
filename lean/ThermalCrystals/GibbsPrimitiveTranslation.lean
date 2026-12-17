import ThermalCrystals.GibbsEigenBlocks
import ThermalCrystals.GibbsFieldComparison

/-! # Primitive translations on the actual canonical graph -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {N : ℕ}

private def leftShift (t : Cell) (x : SectorConfig N) : SectorConfig N :=
  fun i => (t+(x i).1,(x i).2)

private theorem leftShift_preserving (S : Lattice) (t : Cell) :
    MeasurePreserving (leftShift (N:=N) t) (fermionConfigMeasure S N) (fermionConfigMeasure S N) := by
  have h : MeasurePreserving (t+·) μcell μcell := by unfold μcell; exact measurePreserving_add_left _ t
  exact measurePreserving_pi (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    (fun _ => (h.smul_measure _).prod (MeasurePreserving.id (Measure.count : Measure (Fin 2))))

private theorem shift_eq (t : Cell) : leftShift (N:=N) t = translateConfig t := by
  funext x i
  simp only [leftShift,translateConfig,add_comm]

theorem translateConfig_preserving (S : Lattice) (t : Cell) :
    MeasurePreserving (translateConfig (N:=N) t) (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
  shift_eq t ▸ leftShift_preserving S t

theorem spatialTranslate_config_ae (S : Lattice) (t : Cell) (f : SpaceSpinL2 S N) :
    ⇑(spatialTranslate S t f) =ᵐ[fermionConfigMeasure S N] fun x => f (translateConfig t x) := by
  rw [← shift_eq t]
  exact Lp.coeFn_compMeasurePreserving f (leftShift_preserving S t)

private theorem trace_translate (S : Lattice) (T : SpinTrace N) (t : Cell) (f : SpaceSpinL2 S N)
    (hf : f ∈ T.space S) : spatialTranslate S t f ∈ T.space S := by
  cases T with
  | fixed k => exact spinSector_translate t _ hf
  | full =>
    apply (mem_fermionSpace _).mpr
    intro σ
    have mp : MeasurePreserving (fun x : SectorConfig N => x ∘ σ) (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
      measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
        σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
    have comm : fermionPerm S σ (spatialTranslate S t f) = spatialTranslate S t (fermionPerm S σ f) :=
      (Lp.compMeasurePreserving_comp_apply f (leftShift_preserving S t) mp).symm.trans
        (Lp.compMeasurePreserving_comp_apply f mp (leftShift_preserving S t))
    rw [comm,(mem_fermionSpace f).mp hf σ,map_smul]

private def phase (n : SectorFreq N) (t : Cell) : ℂ := ∏ i, UnitAddTorus.mFourier (n i) t

private theorem phase_norm (n : SectorFreq N) (t : Cell) : ‖phase n t‖=1 := by
  simp [phase,norm_prod,norm_mFourier_apply]

private theorem mode_shift (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) (t : Cell) :
    spatialTranslate S t (sectorMode S s n) = phase n t • sectorMode S s n := by
  apply Lp.ext
  filter_upwards [spatialTranslate_config_ae S t (sectorMode S s n),
    (translateConfig_preserving S t).quasiMeasurePreserving.ae (sectorMode_apply_ae S s n),
    Lp.coeFn_smul (phase n t) (sectorMode S s n),sectorMode_apply_ae S s n] with x hx hy hz hw
  rw [hx,hy,hz]
  change sectorModeValue S s n (translateConfig t x) = phase n t*(sectorMode S s n x)
  rw [hw]
  change (∏ i, (constantOrbitalValue S * UnitAddTorus.mFourier (n i) ((x i).1+t)) *
      (if (x i).2=s i then (1:ℂ) else 0)) = (∏ i, UnitAddTorus.mFourier (n i) t) *
      ∏ i, (constantOrbitalValue S*UnitAddTorus.mFourier (n i) (x i).1)*(if (x i).2=s i then 1 else 0)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have χ : UnitAddTorus.mFourier (n i) ((x i).1+t) =
      UnitAddTorus.mFourier (n i) (x i).1 * UnitAddTorus.mFourier (n i) t := by
    simp [UnitAddTorus.mFourier,fourier_apply,AddCircle.toCircle_add,Finset.prod_mul_distrib]
  rw [χ]
  ring

private theorem coeff_shift (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) (t : Cell)
    (f : SpaceSpinL2 S N) :
    sectorCoeff S (spatialTranslate S t f) s n = phase n t * sectorCoeff S f s n := by
  have h := (spatialTranslate S t).inner_map_map (sectorMode S s n) f
  rw [mode_shift,inner_smul_left] at h
  have cancel : phase n t * conj (phase n t) = 1 := by rw [Complex.mul_conj']; simp [phase_norm]
  unfold sectorCoeff
  rw [← h,← mul_assoc,cancel,one_mul]

theorem spatialTranslate_memH2 (S : Lattice) (t : Cell) (f : SpaceSpinL2 S N)
    (hf : sectorMemH2 S f) : sectorMemH2 S (spatialTranslate S t f) := by
  intro s
  simpa only [coeff_shift,norm_mul,phase_norm,one_mul] using
    (show Summable (fun n => (1+2*sectorSymbol S n)^2 * ‖sectorCoeff S f s n‖^2) from hf s)

theorem spatialTranslate_kinOp (S : Lattice) (t : Cell) (f : SpaceSpinL2 S N) (hf : sectorMemH2 S f) :
    sectorKinOp S (spatialTranslate S t f) (spatialTranslate_memH2 S t f hf) =
      spatialTranslate S t (sectorKinOp S f hf) := by
  let u := sectorKinOp S (spatialTranslate S t f) (spatialTranslate_memH2 S t f hf)
  let v := spatialTranslate S t (sectorKinOp S f hf)
  have hs (s n) : sectorCoeff S u s n = sectorCoeff S v s n := by
    simp only [u,v,coeff_shift,sectorCoeff_kinOp]
    ring
  have trunc (m) : sectorTruncate S m u = sectorTruncate S m v := by simp only [sectorTruncate,hs]
  exact tendsto_nhds_unique (sectorTruncate_tendsto_L2 S u)
    ((sectorTruncate_tendsto_L2 S v).congr (fun m => (trunc m).symm))

/-- Every translated eigenvector lies in the same finite physical energy
block. The translation acts on the actual bare Hamiltonian of the trace. -/
theorem GibbsCell.translated_block {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (t : Cell) (ht : l • t=0) (i : ℕ) :
    let S := Λ.supercell l hl
    let u := spatialTranslate S t (B.ψ i)
    u = ∑ j ∈ B.energyBlock (B.levels.energy i), inner ℂ (B.ψ j) u • B.ψ j := by
  intro S u
  let f := B.ψ i
  have g := B.graph i
  apply B.block_expansion _ u (trace_translate S B.trace t f (B.member i)) (spatialTranslate_memH2 S t f g)
  filter_upwards [spatialTranslate_config_ae S t f,spatialTranslate_config_ae S t (sectorKinOp S f g),
    (translateConfig_preserving S t).quasiMeasurePreserving.ae (B.eigen i)] with x hu hk he
  change sectorKinOp S (spatialTranslate S t f) _ x + _*(spatialTranslate S t f x) = _*(spatialTranslate S t f x)
  rw [spatialTranslate_kinOp S t f g,hu,hk,← coulomb_primitive_translation M l hl B.green t ht x]
  exact he

/-- The canonical configuration measure is invariant under every primitive
translation. Finite energy blocks have constant Boltzmann weight, and the
comparison of their local densities applies even at exact degeneracies. -/
theorem GibbsCell.configurationLaw_primitive {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (t : Cell) (ht : l • t=0) :
    Measure.map (translateConfig t) B.configurationLaw = B.configurationLaw := by
  classical
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let T := translateConfig (N:=N) t
  let R := translateConfig (N:=N) (-t)
  let v (i) := spatialTranslate S (-t) (B.ψ i)
  have hT := translateConfig_preserving (N:=N) S t
  have hR := translateConfig_preserving (N:=N) S (-t)
  have inv (x) : R (T x) = x := by funext i; simp [R,T,translateConfig]
  have orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact ((spatialTranslate S (-t)).inner_map_map _ _).trans (orthonormal_iff_ite.mp B.ortho i j)
  have dens (e) := B.block_density_le e v orth (fun i hi => by
    have he := (B.mem_energyBlock e i).mp hi
    simpa only [← he] using B.translated_block (-t) (by simp [ht]) i)
  let D (j : ℕ) (x : SectorConfig N) := ENNReal.ofReal (‖B.ψ j x‖^2)
  have hD (j) : Measurable (D j) := ((Lp.stronglyMeasurable (B.ψ j)).measurable.norm.pow_const 2).ennreal_ofReal
  let Dc (j : ℕ) (x : SectorConfig N) := D j (R x)
  have dc (j) : Measurable (Dc j) := (hD j).comp hR.measurable
  have aeV : ∀ᵐ x ∂μ, ∀ i, v i x = B.ψ i (R x) :=
    ae_all_iff.mpr fun i => spatialTranslate_config_ae S (-t) (B.ψ i)
  apply Measure.eq_of_le_of_measure_univ_eq
  · apply Measure.le_iff.mpr
    intro A hA
    let m (j : ℕ) := ∫⁻ x in A, D j x ∂μ
    let mc (j : ℕ) := ∫⁻ x in A, Dc j x ∂μ
    have move (j) : (∫⁻ x in T ⁻¹' A, D j x ∂μ) = mc j := by
      have shifted := hT.setLIntegral_comp_preimage hA (dc j)
      change (∫⁻ x in T ⁻¹' A, D j (R (T x)) ∂μ) = mc j at shifted
      simpa only [inv] using shifted
    have blockBound (e : ℝ) : (∑ j ∈ B.energyBlock e, mc j) ≤ ∑ j ∈ B.energyBlock e, m j := by
      rw [← lintegral_finsetSum (B.energyBlock e) (fun j _ => dc j),
        ← lintegral_finsetSum (B.energyBlock e) (fun j _ => hD j)]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (s:=A) (dens e),ae_restrict_of_ae (s:=A) aeV] with x hx hval
      change (∑ j ∈ B.energyBlock e, ENNReal.ofReal (‖B.ψ j (R x)‖^2)) ≤ ∑ j ∈ B.energyBlock e, ENNReal.ofReal (‖B.ψ j x‖^2)
      change ∀ i : ℕ, v i x = B.ψ i (R x) at hval
      simp_rw [← hval]
      simpa only [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)] using ENNReal.ofReal_le_ofReal hx
    let w (j : ℕ) := ENNReal.ofReal (canonicalGibbs B.levels j)
    have grp (a : ℕ → ℝ≥0∞) (e : ℝ) :
        (∑' j : B.levels.energy ⁻¹' {e}, w j*a j) =
          ENNReal.ofReal (Real.exp (-B.levels.β*e)/canonicalPartition B.levels) * ∑ j ∈ B.energyBlock e, a j := by
      have setEq : B.levels.energy ⁻¹' {e} = (B.energyBlock e : Set ℕ) :=
        Set.ext fun i => (B.mem_energyBlock e i).symm
      rw [setEq]
      refine (Finset.tsum_subtype (B.energyBlock e) (fun j => w j*a j)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [w,canonicalGibbs,(B.mem_energyBlock e j).mp hj]
    have collect (a : ℕ → ℝ≥0∞) := tsum_fiberwise (fun j => w j*a j) B.levels.energy
    have law (A : Set (SectorConfig N)) (hA : MeasurableSet A) :
        B.configurationLaw A = ∑' j, w j * ∫⁻ x in A, D j x ∂μ := by
      simp only [GibbsCell.configurationLaw,Measure.sum_apply _ hA,smul_apply,smul_eq_mul,
        withDensity_apply _ hA,D,w,μ,N,S]
    rw [Measure.map_apply hT.measurable hA,law _ (hT.measurable hA),law A hA]
    change (∑' j, w j * ∫⁻ x in T ⁻¹' A, D j x ∂μ) ≤ ∑' j, w j*m j
    simp_rw [move]
    rw [← collect mc,← collect m]
    apply tsum_le_tsum
    intro e
    exact (grp mc e).le.trans ((mul_le_mul_of_nonneg_left (blockBound e) bot_le).trans_eq (grp m e).symm)
  · rw [Measure.map_apply hT.measurable MeasurableSet.univ,Set.preimage_univ]

end ThermalCrystals.PhysicalBoundary
