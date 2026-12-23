module

public import ThermalCrystals.TrialOrbitalGrid
public import ThermalCrystals.LocalizedSlaterSector
public import ThermalCrystals.GibbsTrialCoulomb

/-! A trial determinant of localized orbitals for each supercell. It is bounded, normalized and in
`H²`, and its kinetic energy is at most a constant times the number of cells. It gives a lower
bound for the partition function. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Laplacian ContDiff
namespace ThermalCrystals.Interacting

/-- The orbitals: the translates of the localized functions, one for each electron. -/
def TrialBump.rows {Λ q l} (b : TrialBump Λ q) (hl : 1 ≤ l) :
    Fin (q*l^3) → C(Cell,ℝ) :=
  fun i => let a := (Fintype.equivFinOfCardEq (trialSites_card q l)).symm i
    ⟨b.orbital l hl a, continuous_of_isSmoothCell (b.orbital_smooth l hl a)⟩

/-- The orbitals are orthonormal. -/
theorem TrialBump.rows_orthonormal {Λ q l} (b : TrialBump Λ q) (hq : 0 < q) (hl : 1 ≤ l)
    (i j : Fin (q*l^3)) :
    (∫ θ, b.rows hl i θ*b.rows hl j θ ∂cellMeasure (Λ.supercell l hl)) = if i=j then 1 else 0 := by
  simpa only [rows,ContinuousMap.coe_mk,Equiv.apply_eq_iff_eq] using
    b.orbital_orthonormal hq hl ((Fintype.equivFinOfCardEq (trialSites_card q l)).symm i)
      ((Fintype.equivFinOfCardEq (trialSites_card q l)).symm j)

/-- The sum of the squares of the orbitals is a periodic density of smeared charges. -/
theorem TrialBump.rows_density {Λ q l} (b : TrialBump Λ q) (hq : 0 < q) (hl : 1 ≤ l) (θ : Cell) :
    (∑ i, (b.rows hl i θ)^2) =
      smearedCharge (Λ.supercell l hl) b.cloud (clampedCharges (occupiedMotif Λ q hq) l hl) θ := by
  rw [← b.density_eq_occupied hq hl]
  exact (Fintype.equivFinOfCardEq (trialSites_card q l)).symm.sum_comp (fun a => (b.orbital l hl a θ)^2)

/-- Different orbitals have disjoint supports. -/
theorem TrialBump.rows_disjoint {Λ q l} (b : TrialBump Λ q) (hq : 0 < q) (hl : 1 ≤ l)
    {i j : Fin (q*l^3)} (hij : i ≠ j) (θ : Cell) : b.rows hl i θ * b.rows hl j θ = 0 := by
  let E := (Fintype.equivFinOfCardEq (trialSites_card q l)).symm
  exact b.orbital_mul_of_ne hq hl (show E i ≠ E j from fun h => hij (E.injective h)) θ

private theorem rows_nonneg {Λ q l} (b : TrialBump Λ q) (hl : 1 ≤ l) (i : Fin (q*l^3)) (θ : Cell) :
    0 ≤ b.rows hl i θ := tsum_nonneg fun _ => b.nonneg _

/-- The sum of all orbitals. -/
private def totalWave {Λ q l} (b : TrialBump Λ q) (hl : 1 ≤ l) : C(Cell,ℂ) :=
  ∑ i, ⟨fun θ => (b.rows hl i θ : ℂ), Complex.continuous_ofReal.comp (b.rows hl i).continuous⟩

private theorem totalWave_smooth {Λ q l} (b : TrialBump Λ q) (hl : 1 ≤ l) :
    IsSmoothCell (⇑(totalWave b hl)) := by
  change ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => totalWave b hl (toCell x))
  simp only [totalWave,ContinuousMap.sum_apply,ContinuousMap.coe_mk]
  exact ContDiff.sum (fun i _ => Complex.ofRealCLM.contDiff.comp (b.orbital_smooth l hl _))

/-- The sum of all orbitals, lifted to `ℝ³`, is the same function for every supercell. -/
private theorem totalWave_lift {Λ q l} (b : TrialBump Λ q) (hq : 0 < q) (hl : 1 ≤ l) :
    (Λ.supercell l hl).lift (totalWave b hl) =
      Λ.lift (fun θ => ((Real.sqrt (smearedCharge Λ b.cloud (motifCharges (occupiedMotif Λ q hq)) θ)):ℂ)) := by
  let S := Λ.supercell l hl
  funext x
  let θ := toCell (toCoord S x)
  have disj (i j : Fin (q*l^3)) : b.rows hl i θ * b.rows hl j θ =
      if i=j then b.rows hl i θ ^ 2 else 0 := by
    by_cases h : i=j <;> simp [h,sq,b.rows_disjoint hq hl]
  have sqn : (∑ i, b.rows hl i θ)^2 =
      smearedCharge S b.cloud (clampedCharges (occupiedMotif Λ q hq) l hl) θ := by
    rw [← b.rows_density hq hl,sq,Finset.sum_mul]
    simp only [Finset.mul_sum,disj,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have fold := congrFun (primitive_lift_fold Λ l hl
    (smearedCharge Λ b.cloud (motifCharges (occupiedMotif Λ q hq)))) x
  rw [clamped_charge_fold (occupiedMotif Λ q hq) b.cloud l hl] at sqn
  have rt := Real.sqrt_sq (Finset.sum_nonneg (s := Finset.univ) fun i _ => rows_nonneg b hl i θ)
  change (totalWave b hl θ) = _
  simp only [totalWave,ContinuousMap.sum_apply,ContinuousMap.coe_mk,← Complex.ofReal_sum]
  apply Complex.ofReal_injective.eq_iff.mpr
  rw [← rt,sqn]
  exact congrArg Real.sqrt fold

/-- For functions with disjoint supports, the sum of the products `fᵢ (-Δfᵢ)` is `F (-ΔF)` for
their sum `F`. -/
private theorem lapPair_lift {ι : Type*} [Fintype ι]
    (f g : ι → Phys → ℂ) (F G : Phys → ℂ)
    (hc : ∀ i, Continuous (f i)) (total : ∀ v, F v = ∑ i, f i v)
    (disjoint : ∀ i j, i ≠ j → ∀ v, f i v*f j v = 0)
    (hg : ∀ i v, g i v = -(Δ (f i)) v) (hG : ∀ v, G v = -(Δ F) v)
    (v : Phys) : (∑ i, f i v*g i v) = F v*G v := by
  classical
  by_cases active : ∃ i, f i v ≠ 0
  · obtain ⟨k,hk⟩ := active
    have eqAt (u : Phys) (hu : f k u ≠ 0) : F u = f k u :=
      (total u).trans (Finset.sum_eq_single k (fun j _ h =>
        (mul_eq_zero.mp (disjoint k j h.symm u)).resolve_left hu) (by simp))
    have localEq : F =ᶠ[𝓝 v] f k :=
      ((hc k).continuousAt.eventually_ne hk).mono fun u hu => eqAt u hu
    have lap := (InnerProductSpace.laplacian_congr_nhds localEq).eq_of_nhds
    rw [Finset.sum_eq_single k,eqAt v hk,hG,hg,lap]
    · intro i _ ne
      exact mul_eq_zero_of_left ((mul_eq_zero.mp (disjoint k i ne.symm v)).resolve_left hk) _
    · simp
  · push Not at active
    simp only [total,active,zero_mul,Finset.sum_const_zero]

/-- The kinetic energy of the determinant is at most `K l³`, for every choice of spins. -/
theorem TrialBump.kinetic_extensive {Λ q} (b : TrialBump Λ q) (hq : 0 < q) :
    ∃ K : ℝ, ∀ l (hl : 1 ≤ l) (s : SectorSpin (q*l^3)), let S := Λ.supercell l hl
      let u := continuousSectorLp S (localizedSlater (b.rows hl) s)
      (sectorKin S u u).re ≤ K*(l:ℝ)^3 := by
  classical
  let S₁ := Λ.supercell 1 (by decide)
  let F₁ := totalWave b (l:=1) (by decide)
  obtain ⟨G₁,phys₁,_⟩ := periodicGreen_smooth_laplacian S₁ F₁ (totalWave_smooth b _)
  let A := ‖F₁‖*‖G₁‖
  refine ⟨Λ.vol*A/2,fun l hl s => ?_⟩
  let S := Λ.supercell l hl
  let f := b.rows hl
  let F (i : Fin (q*l^3)) : C(Cell,ℂ) := ⟨fun θ => (f i θ:ℂ),Complex.continuous_ofReal.comp (f i).continuous⟩
  have sm (i) : IsSmoothCell (⇑(F i)) := Complex.ofRealCLM.contDiff.comp (b.orbital_smooth l hl _)
  choose g phys freq using fun i => periodicGreen_smooth_laplacian S (F i) (sm i)
  let z (θ : Cell) := ∑ i, (f i θ:ℂ)*g i θ
  have kinetic := localizedSlater_kinetic_trace S f s g freq (b.rows_orthonormal hq hl)
  have hi (i) : Integrable (fun θ => (f i θ:ℂ)*g i θ) (cellMeasure S) :=
    ((F i).continuous.mul (g i).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ fun i _ => hi i] at kinetic
  have lifts : S.lift (totalWave b hl) = S₁.lift F₁ :=
    (totalWave_lift b hq hl).trans (totalWave_lift b hq (l:=1) (by decide)).symm
  have bound (θ : Cell) : ‖z θ‖ ≤ A := by
    obtain ⟨t,rfl⟩ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
      ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective θ
    let v := fromCoord S t
    have point := lapPair_lift (fun i => S.lift (F i)) (fun i => S.lift (g i))
      (S₁.lift F₁) (S₁.lift G₁)
      (fun i => by
        have hh : ContDiff ℝ ∞ (S.lift (F i)) := (sm i).comp
          ((Matrix.mulVecLin S.A⁻¹).toContinuousLinearMap.contDiff.comp
            (contDiff_pi.mpr (fun i => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Phys →L[ℝ] ℝ).contDiff)))
        exact hh.continuous)
      (fun y => by rw [← lifts]; simp [Lattice.lift,totalWave,F,f])
      (fun i j h y => by
        change (f i _ : ℂ)*(f j _ : ℂ) = 0
        exact_mod_cast b.rows_disjoint hq hl h (toCell (toCoord S y)))
      phys phys₁ v
    change z (toCell (toCoord S v)) = S₁.lift F₁ v * S₁.lift G₁ v at point
    rw [show toCoord S v=t from toCoord_fromCoord S _] at point
    change ‖z (toCell t)‖ ≤ A
    rw [point,norm_mul]
    exact mul_le_mul (F₁.norm_coe_le_norm _) (G₁.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have lim := norm_integral_le_of_norm_le (f:=z) (integrable_const (μ:=cellMeasure S) A) (ae_of_all _ bound)
  rw [integral_const,Measure.real,cellMeasure_univ,ENNReal.toReal_ofReal (vol_pos S).le,smul_eq_mul,
    supercell_volume] at lim
  have re := (Complex.re_le_norm (∫ θ, z θ ∂cellMeasure S)).trans lim
  have eqn := congrArg Complex.re kinetic
  change _ ≤ Λ.vol*A/2*(l:ℝ)^3
  change (2*sectorKin S _ _).re = (∫ θ, z θ ∂cellMeasure S).re at eqn
  rw [Complex.mul_re] at eqn
  norm_num at eqn
  linarith

/-- For every supercell and every spin sector there is a choice of spins for which the determinant
is in the sector, normalized, bounded and in `H²`. The partition function is at least `exp(-β E)`,
where `E` is its expected energy. -/
theorem localized_gibbs_trial {Λ : Lattice} (M : NeutralMotif Λ) :
    ∃ b : TrialBump Λ M.q, ∀ l (hl : 1 ≤ l) β (B : GibbsCell M β l hl),
      ∃ s : SectorSpin (M.q*l^3),
        let S := Λ.supercell l hl
        let u := continuousSectorLp S (localizedSlater (b.rows hl) s)
        let μ := fermionConfigMeasure S (M.q*l^3)
        u ∈ B.trace.space S ∧ ‖u‖ = 1 ∧ sectorMemH2 S u ∧ MemLp (⇑u) ∞ μ ∧
          Real.exp (-β*((sectorKin S u u).re +
            ∫ x, coulomb M l hl B.green x * ‖u x‖^2 ∂μ)) ≤ canonicalPartition B.levels := by
  obtain ⟨b⟩ := trialBump_exists Λ M.q_pos
  refine ⟨b, fun l hl β B => ?_⟩
  let S := Λ.supercell l hl
  let f := b.rows hl
  obtain ⟨s,hsec⟩ := localizedSlater_trace S f B.trace
  have unit := localizedSlater_unit S f s (b.rows_orthonormal M.q_pos hl)
  have hs (i) : IsSmoothCell (⇑(f i)) := b.orbital_smooth l hl _
  have graph := localizedSlater_memH2 S f s hs
  have bound := localizedSlater_bounded S f s
  exact ⟨s,hsec,unit,graph,bound,B.partition_lower_of_bounded_trial _ graph hsec unit bound⟩

end ThermalCrystals.Interacting
