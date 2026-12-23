module

public import ThermalCrystals.EnsembleOperator
public import ThermalCrystals.LocalFixedSpinWindowWedge

/-! The trial states obtained by replacing the inside electrons by one determinant, weighted with
its probability, as a measurable family of vectors, and the positive operator that they define. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace ThermalCrystals.Interacting
variable {N n m : ℕ}

/-- The antisymmetric extension of the determinant and `v(y, ·)`, times the square root of the
probability `p(y)`. -/
def weightedWindowExtension (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (v : SpaceSpinL2 S N) (p : SectorConfig n → ℝ) (f : SectorConfig n → Fin n → C(Cell,ℝ))
    (y : SectorConfig n) (x : SectorConfig N) : ℂ :=
  (Real.sqrt (p y):ℂ) * chamberWaveExtension S e U v y
    (fun z => (fixedSpinTrial (fun i => (y i).2) (boxSlater (fun i => f y i)) z : ℂ)) x

theorem measurable_window_slater (f : SectorConfig n → Fin n → C(Cell,ℝ))
    (mf : ∀ i, Measurable (fun z : SectorConfig n × Cell => f z.1 i z.2)) :
    Measurable (fun z : SectorConfig n × SectorConfig n =>
      boxSlater (fun i => f z.1 i) (fun i => (z.2 i).1)) := by
  classical
  have entry (i j : Fin n) : Measurable (fun z : SectorConfig n × SectorConfig n => f z.1 i (z.2 j).1) :=
    (mf i).comp (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)))
  simp only [boxSlater,Matrix.det_apply',Matrix.of_apply]
  exact (Finset.measurable_sum Finset.univ fun σ _ =>
    (Finset.measurable_prod Finset.univ fun i _ => entry (σ i) i).const_mul _).const_mul _

private theorem measurable_window_spin (f : SectorConfig n → Fin n → C(Cell,ℝ))
    (mf : ∀ i, Measurable (fun z : SectorConfig n × Cell => f z.1 i z.2)) :
    Measurable (fun z : SectorConfig n × SectorConfig n =>
      (fixedSpinTrial (fun i => (z.1 i).2) (boxSlater (fun i => f z.1 i)) z.2 : ℂ)) := by
  let word := fun z : SectorConfig n => fun i => (z i).2
  have mw : Measurable word := Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have words : Measurable (fun z : SectorConfig n × SectorConfig n => (word z.1,word z.2)) :=
    (mw.comp measurable_fst).prodMk (mw.comp measurable_snd)
  have spin : Measurable (fun t : (Fin n → Fin 2) × (Fin n → Fin 2) => symmetricSpin t.1 t.2) :=
    measurable_of_countable _
  exact Complex.continuous_ofReal.measurable.comp ((spin.comp words).mul (measurable_window_slater f mf))

/-- This extension is jointly measurable in the old inside configuration and the new
configuration. -/
theorem measurable_weightedWindowExtension (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (hU : MeasurableSet U) (v : SpaceSpinL2 S N)
    (p : SectorConfig n → ℝ) (mp : Measurable p) (f : SectorConfig n → Fin n → C(Cell,ℝ))
    (mf : ∀ i, Measurable (fun z : SectorConfig n × Cell => f z.1 i z.2)) :
    Measurable (Function.uncurry (weightedWindowExtension S e U v p f)) := by
  let E := chamberJoin e
  let φ := fun (y z : SectorConfig n) => (fixedSpinTrial (fun i => (y i).2) (boxSlater (fun i => f y i)) z : ℂ)
  have each (σ : Equiv.Perm (Fin N)) : Measurable (fun q : SectorConfig n × SectorConfig N =>
      ((Equiv.Perm.sign σ:ℤ):ℂ) * (φ q.1 (E.symm (q.2 ∘ σ)).1 *
        chamberColumn S e U v q.1 (E.symm (q.2 ∘ σ)).2)) := by
    have perm : Measurable (fun q : SectorConfig n × SectorConfig N => q.2 ∘ σ) :=
      Measurable.of_eval fun i => (measurable_pi_apply (σ i)).comp measurable_snd
    have coords := E.symm.measurable.comp perm
    have wave := (measurable_window_spin f mf).comp (measurable_fst.prodMk coords.fst)
    have col := (measurable_chamberColumn S e U hU v).comp (measurable_fst.prodMk coords.snd)
    exact (wave.mul col).const_mul _
  have weight : Measurable (fun q : SectorConfig n × SectorConfig N => (Real.sqrt (p q.1):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp (mp.comp measurable_fst))
  exact weight.mul ((Finset.measurable_sum Finset.univ (fun σ _ => each σ)).const_mul _)

/-- The weighted extensions are measurable vectors in the spin sector of `v`, and their squared
norms are integrable in `y`. -/
theorem weightedWindowKet_data_in (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) {V : Submodule ℂ (SpaceSpinL2 S N)} (hV : IsFermionOrSpinSector V)
    (v : SpaceSpinL2 S N) (hv : v ∈ V)
    (p : SectorConfig n → ℝ) (mp : Measurable p) (range : ∀ y, p y ∈ Icc (0:ℝ) 1)
    (f : SectorConfig n → Fin n → C(Cell,ℝ))
    (mf : ∀ i, Measurable (fun z : SectorConfig n × Cell => f z.1 i z.2))
    (orth : ∀ y, 0<p y → ∀ i j, (∫ θ, f y i θ*f y j θ ∂cellMeasure S) = if i=j then 1 else 0)
    (supp : ∀ y, 0<p y → ∀ i θ, θ ∉ U → f y i θ=0) :
    let μ := fermionConfigMeasure S n
    let ν := fermionConfigMeasure S m
    let amp := weightedWindowExtension S e U v p f
    let w := fun y => toL2 S (amp y)
    let mult := (Fintype.card (Equiv.Perm (Fin N)):ℝ)/(chamberStabilizer (insideLabels e)).card
    AEStronglyMeasurable w μ ∧ Integrable (fun y => ‖w y‖^2) μ ∧
      ∀ᵐ y ∂μ, w y ∈ V ∧ ⇑(w y) =ᵐ[fermionConfigMeasure S N] amp y ∧
        ‖w y‖^2 = p y*(mult*∫ b, ‖chamberColumn S e U v y b‖^2 ∂ν) := by
  classical
  intro μ ν amp w mult
  let ρ := fermionConfigMeasure S N
  have data : ∀ᵐ y ∂μ, ∃ u ∈ V, ⇑u =ᵐ[ρ] amp y ∧
      ‖u‖^2 = p y*(mult*∫ b, ‖chamberColumn S e U v y b‖^2 ∂ν) := by
    filter_upwards [fixedSpinSlater_chamber_wedge_in S e U hU hV v hv] with y hy
    by_cases pos : 0<p y
    · obtain ⟨u,member,rep,norm,_⟩ := hy (f y) (orth y pos) (supp y pos)
      let c : ℂ := Real.sqrt (p y)
      refine ⟨c • u,V.smul_mem c member,?_,?_⟩
      · filter_upwards [Lp.coeFn_smul c u,rep] with x hx hu
        exact hx.trans (congrArg (c * ·) hu)
      · rw [norm_smul,mul_pow,norm]
        simp [c,mult,ν,Real.sq_sqrt (range y).1,Complex.norm_real]
    · have zero := le_antisymm (le_of_not_gt pos) (range y).1
      refine ⟨0,Submodule.zero_mem _,?_,?_⟩
      · filter_upwards [Lp.coeFn_zero ℂ (p:=2) (μ:=ρ)] with x hx
        simpa [amp,weightedWindowExtension,zero] using hx
      · simp [zero]
  have exactKet : ∀ᵐ y ∂μ, w y ∈ V ∧ ⇑(w y) =ᵐ[ρ] amp y ∧
      ‖w y‖^2 = p y*(mult*∫ b, ‖chamberColumn S e U v y b‖^2 ∂ν) := by
    filter_upwards [data] with y ⟨u,member,rep,norm⟩
    change toL2 S (amp y) ∈ _ ∧ _
    rw [show w y=u from toL2_eq_of_ae S rep,toL2_eq_of_ae S rep]
    exact ⟨member,rep,norm⟩
  refine ⟨toL2_measurable μ S amp (measurable_weightedWindowExtension S e U hU v p mp f mf)
    (data.mono fun _ ⟨u,_,rep,_⟩ => MemLp.ae_eq rep (Lp.memLp u)),?_,exactKet⟩
  have base := (memLp_two_iff_integrable_sq_norm (measurable_chamberColumn S e U hU v).aestronglyMeasurable).1
    (chamberColumn_memLp S e U hU v)
  have bound : ∀ᵐ y ∂μ, ‖p y‖ ≤ 1 := ae_of_all _ fun y => by simpa [Real.norm_eq_abs,abs_of_nonneg (range y).1] using (range y).2
  have integ := (base.integral_prod_left.const_mul mult).bdd_mul mp.aestronglyMeasurable bound
  exact integ.congr (exactKet.mono fun _ hy => hy.2.2.symm)

/-- The integral over `y` of the rank-one operators of these vectors is a positive operator in the
spin sector of `v`. Its trace is the integral of `p(y)` times the squared norm of `v(y, ·)`, times
the number of choices of labels. -/
theorem weightedWindow_outcome_operator_in (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) {V : Submodule ℂ (SpaceSpinL2 S N)} (hV : IsFermionOrSpinSector V)
    (v : SpaceSpinL2 S N) (hv : v ∈ V)
    (p : SectorConfig n → ℝ) (mp : Measurable p) (range : ∀ y, p y ∈ Icc (0:ℝ) 1)
    (f : SectorConfig n → Fin n → C(Cell,ℝ))
    (mf : ∀ i, Measurable (fun z : SectorConfig n × Cell => f z.1 i z.2))
    (orth : ∀ y, 0<p y → ∀ i j, (∫ θ, f y i θ*f y j θ ∂cellMeasure S) = if i=j then 1 else 0)
    (supp : ∀ y, 0<p y → ∀ i θ, θ ∉ U → f y i θ=0) :
    let μ := fermionConfigMeasure S n
    let ν := fermionConfigMeasure S m
    let w := fun y => toL2 S (weightedWindowExtension S e U v p f y)
    let A := ensembleOperator μ w
    let mult := (Fintype.card (Equiv.Perm (Fin N)):ℝ)/(chamberStabilizer (insideLabels e)).card
    A.IsPositive ∧ (∀ z, A z ∈ V) ∧
      ∀ {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ (SpaceSpinL2 S N)),
        HasSum (fun j => (inner ℂ (b j) (A (b j))).re)
          (∫ y, p y*(mult*∫ z, ‖chamberColumn S e U v y z‖^2 ∂ν) ∂μ) := by
  intro μ ν w A mult
  obtain ⟨hm,hi,data⟩ := weightedWindowKet_data_in S e U hU hV v hv p mp range f mf orth supp
  refine ⟨?_,fun z => ensembleOperator_mem μ w hm hi _ hV.isClosed
    (data.mono fun _ hy => hy.1) z,?_⟩
  · rw [ContinuousLinearMap.isPositive_iff_complex]
    intro z
    dsimp only [A]
    rw [← inner_conj_symm (𝕜:=ℂ) (ensembleOperator μ w z) z,
      ensembleOperator_quad μ w hm hi,Complex.conj_ofReal]
    exact ⟨rfl,integral_nonneg fun _ => sq_nonneg _⟩
  · intro ι _ b
    have trace := ensembleOperator_trace μ w hm hi b
    rwa [integral_congr_ae (data.mono fun _ hy => hy.2.2)] at trace

end ThermalCrystals.Interacting
