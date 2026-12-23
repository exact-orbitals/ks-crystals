module

public import ThermalCrystals.LocalWeightedWindowKets
public import ThermalCrystals.LocalGibbsAcceptedMass

/-! # The reduced density matrix of the outside electrons

In a trial vector the inside electrons are replaced by a determinant of orthonormal orbitals
supported in the ball. Integrating out the new inside electrons leaves the product of the exterior
columns of the old wave function, times the probability of the outcome. Summed over the outcomes
and integrated over the old inside positions, the reduced density matrix of the outside electrons
is that of the old wave function restricted to the accepted inside lists. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate InnerProductSpace ENNReal
namespace ThermalCrystals.Interacting
variable {N n m : ℕ}

/-- The trial vector on the configurations of one chart, with the inside electrons in `U` and the
others outside. -/
def chartTrialVector (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (v : SpaceSpinL2 S N) (p : SectorConfig n → ℝ) (f : SectorConfig n → Fin n → C(Cell,ℝ))
    (y : SectorConfig n) (q : SectorConfig n × SectorConfig m) : ℂ :=
  ((chamberPositions U) ×ˢ (chamberPositions Uᶜ)).indicator
    (fun t => weightedWindowExtension S e U v p f y (chamberJoin e t)) q

/-- For almost every inside list, integrating out the new inside electrons gives the outcome
probability times the product of the exterior columns, for all weights and all orthonormal
orbitals supported in `U`. -/
theorem chartTrialVector_kernel (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) (v : SpaceSpinL2 S N) (hv : v ∈ FermionSpace S N) :
    let μ := fermionConfigMeasure S n
    let ν := fermionConfigMeasure S m
    ∀ᵐ y ∂μ, ∀ (p : SectorConfig n → ℝ) (f : SectorConfig n → Fin n → C(Cell,ℝ)),
      0 ≤ p y →
      (0 < p y → ∀ i j, (∫ θ, f y i θ * f y j θ ∂cellMeasure S)=if i=j then 1 else 0) →
      (0 < p y → ∀ i θ, θ ∉ U → f y i θ=0) →
      let col := chartTrialVector S e U v p f y
      ∀ᵐ b ∂ν, ∀ᵐ c ∂ν, (∫ z, conj (col (z,b)) * col (z,c) ∂μ) =
        (p y:ℂ)*(conj (chamberColumn S e U v y b)*chamberColumn S e U v y c) := by
  classical
  intro μ ν
  filter_upwards [fixedSpinSlater_chamber_wedge_in S e U hU (Or.inl rfl) v hv] with y good
  intro p f nn orth supp col
  by_cases pos : 0 < p y
  · let d : ℂ := Real.sqrt (p y)
    let φ := fun z : SectorConfig n => (fixedSpinTrial (fun i => (y i).2) (boxSlater (fun i => f y i)) z : ℂ)
    obtain ⟨w,_,rep,_,ref⟩ := good (f y) (orth pos) (supp pos)
    have h : ∀ᵐ q ∂μ.prod ν, col q = d * (φ q.1 * chamberColumn S e U v y q.2) := by
      filter_upwards [(chamberJoin_preserving S e).quasiMeasurePreserving.ae rep,ref] with q hw hq
      by_cases hi : q.1 ∈ chamberPositions U
      · by_cases ho : q.2 ∈ chamberPositions Uᶜ
        · change ((((chamberPositions U) ×ˢ (chamberPositions Uᶜ)).indicator _) q) = _
          rw [indicator_of_mem (mk_mem_prod hi ho)]
          apply congrArg (d * ·)
          exact hw.symm.trans (hq hi ho)
        · simp [col,chartTrialVector,chamberColumn,Set.indicator,hi,ho]
      · obtain ⟨i,miss⟩ : ∃ i, (q.1 i).1 ∉ U := by simpa [chamberPositions] using hi
        have zero := boxSlater_eq_zero_outside (fun i => (f y i : Cell → ℝ)) U (supp pos)
          (fun i => (q.1 i).1) i miss
        simp [col,chartTrialVector,Set.indicator,hi,φ,fixedSpinTrial,zero]
    have sections := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
    filter_upwards [sections] with b hb
    filter_upwards [sections] with c hc
    have base := fixedSpinSlater_exterior S e U v y b c (fun i => (f y i : Cell → ℝ))
      (fun i => (f y i).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)) (orth pos)
    have sq : conj d * d = (p y:ℂ) := by
      rw [Complex.conj_ofReal,← Complex.ofReal_mul,← sq,Real.sq_sqrt nn]
    rw [← base,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hb,hc] with z hbz hcz
    change col (z,b) = d * (φ z * chamberColumn S e U v y b) at hbz
    change col (z,c) = d * (φ z * chamberColumn S e U v y c) at hcz
    rw [hbz,hcz,map_mul,← sq]
    change conj d * conj (φ z * chamberColumn S e U v y b) * (d * (φ z * chamberColumn S e U v y c)) =
      (conj d * d) * (conj (φ z * chamberColumn S e U v y b) * (φ z * chamberColumn S e U v y c))
    ring
  · have zero : p y=0 := le_antisymm (le_of_not_gt pos) nn
    have vanish q : col q=0 := by
      simp [col,chartTrialVector,weightedWindowExtension,zero,Set.indicator]
    filter_upwards with b
    filter_upwards with c
    simp [vanish,zero]

/-- Summed over the outcomes, the product of the exterior columns is multiplied by the indicator
of the accepted inside lists. -/
theorem chartTrialVector_sum {J : Type} [Countable J] (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (hU : MeasurableSet U) (v : SpaceSpinL2 S N) (hv : v ∈ FermionSpace S N)
    (E : Set (SectorConfig n)) (p : J → SectorConfig n → ℝ) (f : J → SectorConfig n → Fin n → C(Cell,ℝ))
    (nn : ∀ j y, 0 ≤ p j y) (sum : ∀ y, HasSum (fun j => p j y) (E.indicator (fun _ => (1:ℝ)) y))
    (orth : ∀ j y, 0 < p j y → ∀ i i', (∫ θ, f j y i θ*f j y i' θ ∂cellMeasure S)=if i=i' then 1 else 0)
    (supp : ∀ j y, 0 < p j y → ∀ i θ, θ ∉ U → f j y i θ=0) :
    let μ := fermionConfigMeasure S n
    let ν := fermionConfigMeasure S m
    let col := fun j => chartTrialVector S e U v (p j) (f j)
    ∀ᵐ y ∂μ, ∀ᵐ b ∂ν, ∀ᵐ c ∂ν, HasSum
      (fun j => ∫ z, conj (col j y (z,b)) * col j y (z,c) ∂μ)
      (((E.indicator (fun _ => (1:ℝ)) y:ℝ):ℂ)*(conj (chamberColumn S e U v y b)*chamberColumn S e U v y c)) := by
  intro μ ν col
  filter_upwards [chartTrialVector_kernel S e U hU v hv] with y hy
  let K := fun b c => conj (chamberColumn S e U v y b)*chamberColumn S e U v y c
  let q := fun j (b c : SectorConfig m) => ∫ z, conj (col j y (z,b)) * col j y (z,c) ∂μ
  have each (j : J) : ∀ᵐ b ∂ν, ∀ᵐ c ∂ν, q j b c = (p j y:ℂ)*K b c :=
    hy (p j) (f j) (nn j y) (orth j y) (supp j y)
  have allB : ∀ᵐ b ∂ν, ∀ j : J, ∀ᵐ c ∂ν, q j b c = (p j y:ℂ)*K b c := ae_all_iff.mpr each
  filter_upwards [allB] with b hb
  have allC : ∀ᵐ c ∂ν, ∀ j : J, q j b c = (p j y:ℂ)*K b c := ae_all_iff.mpr hb
  filter_upwards [allC] with c hc
  have weight : HasSum (fun j => (p j y:ℂ)) ((E.indicator (fun _ => (1:ℝ)) y:ℝ):ℂ) :=
    Complex.ofRealCLM.hasSum (sum y)
  exact (weight.mul_right (K b c)).congr_fun hc

/-- The reduced density matrix of the outside electrons after the replacement: the sum over the
outcomes, integrated over the old inside lists. -/
def windowExteriorKernel {J : Type} (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (v : SpaceSpinL2 S N) (p : J → SectorConfig n → ℝ) (f : J → SectorConfig n → Fin n → C(Cell,ℝ))
    (b c : SectorConfig m) : ℂ :=
  let col := fun j => chartTrialVector S e U v (p j) (f j)
  let μ := fermionConfigMeasure S n
  ∫ y, ∑' j, ∫ z, conj (col j y (z,b)) * col j y (z,c) ∂μ ∂μ

/-- **The replacement does not change the outside electrons.** Their reduced density matrix is the
integral of the products of the exterior columns over the accepted inside lists. -/
theorem windowExteriorKernel_eq {J : Type} [Countable J] (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (hU : MeasurableSet U) (v : SpaceSpinL2 S N) (E : Set (SectorConfig n)) (hE : MeasurableSet E)
    (p : J → SectorConfig n → ℝ) (mp : ∀ j, Measurable (p j))
    (f : J → SectorConfig n → Fin n → C(Cell,ℝ))
    (mf : ∀ j i, Measurable (fun z : SectorConfig n × Cell => f j z.1 i z.2)) :
    let μ := fermionConfigMeasure S n
    let ν := fermionConfigMeasure S m
    let col := fun j => chartTrialVector S e U v (p j) (f j)
    let a := chamberColumn S e U v
    (∀ᵐ y ∂μ, ∀ᵐ b ∂ν, ∀ᵐ c ∂ν, HasSum
      (fun j => ∫ z, conj (col j y (z,b))*col j y (z,c) ∂μ)
      (((E.indicator (fun _ => (1:ℝ)) y:ℝ):ℂ)*(conj (a y b)*a y c))) →
    ∀ᵐ b ∂ν, ∀ᵐ c ∂ν, windowExteriorKernel S e U v p f b c =
      ∫ y in E, conj (a y b)*a y c ∂μ := by
  classical
  intro μ ν col a fibers
  let X := SectorConfig n × (SectorConfig m × SectorConfig m)
  let P := fun (y : SectorConfig n) (t : SectorConfig m × SectorConfig m) =>
    (∑' j, ∫ z, conj (col j y (z,t.1))*col j y (z,t.2) ∂μ) =
      E.indicator (fun s => conj (a s t.1)*a s t.2) y
  have mcol j : Measurable (Function.uncurry (col j)) := by
    let W := (chamberPositions (n:=n) U) ×ˢ (chamberPositions (n:=m) Uᶜ)
    have mW : MeasurableSet W := (measurableSet_chamberPositions U hU).prod (measurableSet_chamberPositions Uᶜ hU.compl)
    let h := (measurable_weightedWindowExtension S e U hU v (p j) (mp j) (f j) (mf j)).comp
      (measurable_fst.prodMk ((chamberJoin e).measurable.comp measurable_snd))
    exact h.indicator (measurable_snd mW)
  have measurableP : MeasurableSet {q : X | P q.1 q.2} := by
    have old := measurable_chamberColumn S e U hU v
    have y : Measurable (fun q : X × SectorConfig n => q.1.1) := measurable_fst.comp measurable_fst
    have b : Measurable (fun q : X × SectorConfig n => q.1.2.1) := measurable_fst.comp (measurable_snd.comp measurable_fst)
    have c : Measurable (fun q : X × SectorConfig n => q.1.2.2) := measurable_snd.comp (measurable_snd.comp measurable_fst)
    have entry (j : J) : Measurable (fun q : X => ∫ z, conj (col j q.1 (z,q.2.1))*col j q.1 (z,q.2.2) ∂μ) := by
      have u := (mcol j).comp (y.prodMk (measurable_snd.prodMk b))
      have w := (mcol j).comp (y.prodMk (measurable_snd.prodMk c))
      exact (((Complex.continuous_conj.measurable.comp u).mul w).stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
    apply measurableSet_eq_fun (Measurable.tsum entry)
    have h := ((Complex.continuous_conj.measurable.comp (old.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
      (old.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    exact h.indicator (measurable_fst hE)
  have yfirst : ∀ᵐ y ∂μ, ∀ᵐ t ∂ν.prod ν, P y t := by
    filter_upwards [fibers] with y hy
    apply (Measure.ae_prod_iff_ae_ae ((measurable_const.prodMk measurable_id) measurableP)).2
    filter_upwards [hy] with b hb
    filter_upwards [hb] with c hc
    change (∑' j, ∫ z, conj (col j y (z,b))*col j y (z,c) ∂μ) = E.indicator _ y
    rw [hc.tsum_eq]
    by_cases mem : y∈E <;> simp [mem]
  have flipped := (Measure.ae_ae_comm measurableP).1 yfirst
  filter_upwards [Measure.ae_ae_of_ae_prod flipped] with b hb
  filter_upwards [hb] with c hc
  rw [← integral_indicator hE]
  exact integral_congr_ae hc

private theorem slice_bound {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (E : Set Y) :
    ‖∫ y in E, conj (f y)*g y ∂μ‖ ≤ (∫ y, ‖f y‖^2 ∂μ) + ∫ y, ‖g y‖^2 ∂μ := by
  have i₁ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have i₂ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have pair : Integrable (fun y => ‖f y‖*‖g y‖) μ := hf.norm.integrable_mul hg.norm
  rw [← integral_add i₁ i₂]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,Complex.norm_conj]
  apply (setIntegral_le_integral pair (ae_of_all _ fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
  apply integral_mono pair (i₁.add i₂)
  intro y
  change ‖f y‖*‖g y‖ ≤ ‖f y‖^2 + ‖g y‖^2
  nlinarith [sq_nonneg (‖f y‖-‖g y‖),sq_nonneg ‖f y‖,sq_nonneg ‖g y‖]

/-- The reduced density matrices of the Gibbs levels, restricted to the accepted inside lists, are
absolutely summable with the Gibbs weights. -/
theorem GibbsCell.accepted_chamber_kernel_summable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1≤l} (B : GibbsCell M β l hl) (e : Fin n ⊕ Fin m ≃ Fin (M.q*l^3))
    (U : Set Cell) (hU : MeasurableSet U) (E : Set (SectorConfig n))
    (g : SectorConfig (M.q*l^3) → ℝ) (hm : Measurable g) (hg : ∀ x, |g x|≤1)
    (hp : (B.truncatedLaw g) univ≠0) :
    let S := Λ.supercell l hl
    let v := B.radialTruncatedEigenfunction g hm hg
    ∀ᵐ b ∂fermionConfigMeasure S m, ∀ᵐ c ∂fermionConfigMeasure S m,
      Summable (fun j => ‖(canonicalGibbs B.levels j:ℂ) * ∫ y in E, conj (chamberColumn S e U (v j) y b) *
        chamberColumn S e U (v j) y c ∂fermionConfigMeasure S n‖) := by
  intro S v
  let p := ((B.truncatedLaw g) univ).toReal
  have pp : 0 < p := ENNReal.toReal_pos hp ((B.truncatedLaw_le hg univ).trans_lt (measure_lt_top _ _)).ne
  have hd := B.radialChamber_summable e U hU g hm hg hp
  have hs := ae_all_iff.2 (fun j => chamberColumn_slices S e U hU (v j))
  filter_upwards [hd,hs] with b hb fb
  filter_upwards [hd,hs] with c hc fc
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((hb.add hc).mul_left p)
  intro j
  let w := canonicalGibbs B.levels j
  have pos : 0 ≤ w := (canonicalGibbs_pos _ _).le
  have bound := mul_le_mul_of_nonneg_left (slice_bound (fb j) (fc j) E) pos
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
  apply bound.trans_eq
  change w*(_+_) = p*(w/p*_+w/p*_)
  field_simp [pp.ne']
  ring

end ThermalCrystals.Interacting
