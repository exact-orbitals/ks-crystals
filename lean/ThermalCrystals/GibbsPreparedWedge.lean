import ThermalCrystals.GibbsChamberWedge
/-! # Fully antisymmetric conditional prepared vectors -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
variable {N n m : ℕ}

def insideLabels (e : Fin n ⊕ Fin m ≃ Fin N) : Finset (Fin N) :=
  Finset.univ.image (fun i : Fin n => e (Sum.inl i))

lemma isInside (e : Fin n ⊕ Fin m ≃ Fin N) (j : Fin n ⊕ Fin m) :
    e j ∈ insideLabels e ↔ j ∈ Set.range Sum.inl := by simp [insideLabels,Set.mem_range]

lemma chart_at (e : Fin n ⊕ Fin m ≃ Fin N) (q : SectorConfig n × SectorConfig m) (j : Fin n ⊕ Fin m) :
    chamberJoin e q (e j) = Sum.elim q.1 q.2 j := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e _ (e j) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j <;> rfl

theorem chamberJoin_mem_labelChamber (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell) (q : SectorConfig n × SectorConfig m) :
    chamberJoin e q ∈ labelChamber (insideLabels e) U ↔ q.1 ∈ chamberPositions U ∧ q.2 ∈ chamberPositions Uᶜ := by
  constructor
  · intro h
    constructor
    · intro i
      have h₁ := h (e (Sum.inl i))
      simpa only [chart_at,Sum.elim_inl] using h₁.mpr ((isInside e _).2 ⟨i,rfl⟩)
    · intro i hi
      have h₁ := h (e (Sum.inr i))
      have out := (isInside e _).1 (h₁.mp (by simpa only [chart_at,Sum.elim_inr] using hi))
      obtain ⟨_,hbad⟩ := out
      cases hbad
  · rintro ⟨hi,ho⟩ k
    obtain ⟨j,rfl⟩ := e.surjective k
    rw [chart_at,isInside]
    cases j with
    | inl i => exact ⟨fun _ => ⟨i,rfl⟩,fun _ => hi i⟩
    | inr i => simpa using ho i

private lemma split_stab (e : Fin n ⊕ Fin m ≃ Fin N) (σ : Equiv.Perm (Fin N))
    (hs : σ ∈ chamberStabilizer (insideLabels e)) :
    ∃ (α : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)), σ = e.permCongr (Equiv.sumCongr α τ) := by
  classical
  let p := e.symm.permCongr σ
  have maps : Set.MapsTo p (Set.range Sum.inl) (Set.range Sum.inl) := by
    intro j hj
    apply (isInside e (p j)).mp
    have h := (Finset.mem_filter.mp hs).2 (e j)
    simpa [p,Equiv.permCongr_apply] using h.mpr ((isInside e j).2 hj)
  obtain ⟨⟨α,τ⟩,ht⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl maps
  refine ⟨α,τ,?_⟩
  change Equiv.sumCongr α τ = p at ht
  rw [ht]
  ext k
  simp [p,Equiv.permCongr_apply]

private lemma chart_permute (e : Fin n ⊕ Fin m ≃ Fin N) (α : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (q : SectorConfig n × SectorConfig m) :
    chamberJoin e (q.1 ∘ α,q.2 ∘ τ) = chamberJoin e q ∘ e.permCongr (Equiv.sumCongr α τ) := by
  funext k
  obtain ⟨j,rfl⟩ := e.surjective k
  simp only [chart_at,Function.comp_apply,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  cases j <;> rfl


/-- Explicit representative of the signed conditional extension. The same
normalization is used on every labelled choice of the interior. -/
def chamberExtended (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (v : SpaceSpinL2 S N) (f : SectorConfig n → Fin n → C(Cell,ℝ)) (y : SectorConfig n)
    (x : SectorConfig N) : ℂ :=
  ((chamberStabilizer (insideLabels e)).card:ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign σ:ℤ):ℂ) * chamberPrepared S e U v f y ((chamberJoin e).symm (x ∘ σ)).1
      ((chamberJoin e).symm (x ∘ σ)).2

/-- Full alternating extension of a specified interior wave on the original exterior slice. -/
def chamberWaveExtension (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (v : SpaceSpinL2 S N) (y : SectorConfig n) (φ : SectorConfig n → ℂ) (x : SectorConfig N) : ℂ :=
  ((chamberStabilizer (insideLabels e)).card:ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign σ:ℤ):ℂ) * (φ ((chamberJoin e).symm (x ∘ σ)).1 *
      chamberColumn S e U v y ((chamberJoin e).symm (x ∘ σ)).2)

/-- Preparing the interior preserves fermionic antisymmetry and every fixed-spin
sector which contained the original vector. The exterior column, norm and
recovery are common to these assertions, even for a full-trace eigenvector
with more than one spin population. -/
theorem chamberWave_wedge_sectors (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) (v : SpaceSpinL2 S N) (hv : v ∈ FermionSpace S N) :
    ∀ᵐ y ∂fermionConfigMeasure S n, ∀ (φ : C(SectorConfig n,ℂ)),
      (∫ z, ‖φ z‖^2 ∂fermionConfigMeasure S n) = 1 →
      (∀ z, z ∉ chamberPositions U → φ z=0) →
      (∀ (α : Equiv.Perm (Fin n)) z, φ (z ∘ α) = ((Equiv.Perm.sign α:ℤ):ℂ)*φ z) →
      (∀ᵐ z ∂fermionConfigMeasure S n, upSpinCount z ≠ upSpinCount y → φ z=0) →
      ∃ w ∈ FermionSpace S N, (∀ k, v ∈ SpinSector S N k → w ∈ SpinSector S N k) ∧
        (⇑w =ᵐ[fermionConfigMeasure S N] chamberWaveExtension S e U v y φ) ∧
        (‖w‖^2 = ((Fintype.card (Equiv.Perm (Fin N)):ℝ) / (chamberStabilizer (insideLabels e)).card) *
          ∫ b, ‖chamberColumn S e U v y b‖^2 ∂fermionConfigMeasure S m) ∧
        ∀ᵐ q ∂(fermionConfigMeasure S n).prod (fermionConfigMeasure S m),
          q.1 ∈ chamberPositions U → q.2 ∈ chamberPositions Uᶜ →
            w (chamberJoin e q) = φ q.1 * chamberColumn S e U v y q.2 := by
  classical
  let μ := fermionConfigMeasure S n
  let ν := fermionConfigMeasure S m
  let ρ := fermionConfigMeasure S N
  let E := chamberJoin e
  let I := insideLabels e
  have mp := chamberJoin_preserving S e
  have perm (σ : Equiv.Perm (Fin N)) : MeasurePreserving (fun x : SectorConfig N => x ∘ σ) ρ ρ :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have old : ∀ᵐ y ∂μ, ∀ k, v ∈ SpinSector S N k →
      ∀ᵐ b ∂ν, upSpinCount (E (y,b)) ≠ k → v (E (y,b)) = 0 := by
    apply ae_all_iff.mpr
    intro k
    by_cases h : v ∈ SpinSector S N k
    · exact (Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae
        ((mem_spinSector _ _).1 h).2)).mono fun _ hi _ => hi
    · exact ae_of_all _ fun _ hk => (h hk).elim
  have joint := (memLp_two_iff_integrable_sq_norm (measurable_chamberColumn S e U hU v).aestronglyMeasurable).1
    (chamberColumn_memLp S e U hU v)
  filter_upwards [joint.prod_right_ae, chamberColumn_exterior_antisymmetric S e U v hv, old] with y hext ha hy
  intro φ mass support sign sp
  let exterior := chamberColumn S e U v y
  let F := fun q : SectorConfig n × SectorConfig m => φ q.1 * exterior q.2
  have me : Measurable exterior := (measurable_chamberColumn S e U hU v).comp (measurable_const.prodMk measurable_id)
  have mf : Measurable F := (φ.continuous.measurable.comp measurable_fst).mul (me.comp measurable_snd)
  have sqF (q : SectorConfig n × SectorConfig m) : ‖F q‖^2 = ‖φ q.1‖^2*‖exterior q.2‖^2 := by simp [F,mul_pow]
  have hL : MemLp F 2 (μ.prod ν) ∧ (∫ q, ‖F q‖^2 ∂μ.prod ν) = ∫ b, ‖exterior b‖^2 ∂ν := by
    refine ⟨(memLp_two_iff_integrable_sq_norm mf.aestronglyMeasurable).2 ?_,?_⟩ <;> simp_rw [sqF]
    · exact ((φ.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).mul_prod hext
    · rw [integral_prod_mul (μ:=μ) (ν:=ν) (fun z => ‖φ z‖^2) (fun b => ‖exterior b‖^2),mass,one_mul]
  have integr : MemLp (F ∘ E.symm) 2 ρ := hL.1.comp_measurePreserving mp.symm
  let u := integr.toLp _
  have rep : ⇑u =ᵐ[ρ] F ∘ E.symm := integr.coeFn_toLp
  have ref : ∀ᵐ x ∂ρ, x ∉ labelChamber I U → u x = 0 := by
    filter_upwards [rep] with x hx
    obtain ⟨q,rfl⟩ := E.surjective x
    rw [hx,Function.comp_apply,E.symm_apply_apply,chamberJoin_mem_labelChamber]
    intro hout
    by_cases hz : q.1 ∈ chamberPositions U
    · have hb : q.2 ∉ chamberPositions Uᶜ := fun h => hout ⟨hz,h⟩
      simp [F,exterior,chamberColumn,hb]
    · simp [F,support _ hz]
  have equiv (σ) (hσ : σ ∈ chamberStabilizer I) : fermionPerm S σ u = ((Equiv.Perm.sign σ:ℤ):ℂ) • u := by
    obtain ⟨α,τ,rfl⟩ := split_stab e σ hσ
    let π := e.permCongr (Equiv.sumCongr α τ)
    have hsign : ((Equiv.Perm.sign π:ℤ):ℂ) =
        ((Equiv.Perm.sign α:ℤ):ℂ)*((Equiv.Perm.sign τ:ℤ):ℂ) := by simp [π,Equiv.Perm.sign_sumCongr]
    have snd : QuasiMeasurePreserving Prod.snd (μ.prod ν) ν := Measure.quasiMeasurePreserving_snd
    have eqn := mp.symm.quasiMeasurePreserving.ae (snd.ae (ha τ))
    apply Lp.ext
    filter_upwards [fermionPerm_apply_ae π u,Lp.coeFn_smul (((Equiv.Perm.sign π:ℤ):ℂ)) u,
      rep,(perm π).quasiMeasurePreserving.ae rep,eqn] with x hx hs hu hτ he
    obtain ⟨q,rfl⟩ := E.surjective x
    change chamberColumn S e U v y ((E.symm (E q)).2 ∘ τ) = _ at he
    simp only [E,MeasurableEquiv.symm_apply_apply] at he
    change ((((Equiv.Perm.sign π:ℤ):ℂ) • u) (E q)) = ((Equiv.Perm.sign π:ℤ):ℂ) * u (E q) at hs
    rw [hx,hs,hτ,hu]
    change F (E.symm (E q ∘ π)) = ((Equiv.Perm.sign π:ℤ):ℂ)*F (E.symm (E q))
    rw [← chart_permute e α τ q,E.symm_apply_apply,E.symm_apply_apply]
    dsimp only [F,exterior]
    rw [sign,hsign,he]
    ring
  have hfst : QuasiMeasurePreserving Prod.fst (μ.prod ν) μ := Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd (μ.prod ν) ν := Measure.quasiMeasurePreserving_snd
  have spin (k : ℕ) (hk : v ∈ SpinSector S N k) : ∀ᵐ x ∂ρ, upSpinCount x ≠ k → u x = 0 := by
    filter_upwards [rep,mp.symm.quasiMeasurePreserving.ae ((hfst.ae sp).and (hsnd.ae (hy k hk)))] with x hx hh
    obtain ⟨q,rfl⟩ := E.surjective x
    simp only [E,MeasurableEquiv.symm_apply_apply,Function.comp_apply] at hh hx
    rw [hx,chamberJoin_upSpinCount]
    intro bad
    dsimp only [F,exterior]
    by_cases hz : upSpinCount q.1 = upSpinCount y
    · have hbad := hh.2 (by simpa only [chamberJoin_upSpinCount,← hz] using bad)
      by_cases hc : (y,q.2) ∈ ((chamberPositions U) ×ˢ (chamberPositions Uᶜ) : Set (SectorConfig n × SectorConfig m))
      · simp [chamberColumn,hc,hbad]
      · simp [chamberColumn,hc]
    · rw [hh.1 hz,zero_mul]
  refine ⟨chamberWedge S I u, chamberWedge_fermionic _ _ _,
    fun k hk => chamberWedge_spinSector _ _ _ _ (spin k hk), ?_, ?_, ?_⟩
  · have reps := ae_all_iff.2 (fun σ => (perm σ).quasiMeasurePreserving.ae rep)
    filter_upwards [chamberWedge_apply_ae S I u,reps] with x hx hr
    rw [hx]
    change _ * _ = _ * _
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [hr σ]
    rfl

  · rw [chamberWedge_mass S I U u ref equiv,← hL.2]
    congr 1
    calc
      ‖u‖^2 = (inner ℂ u u).re := (inner_self_eq_norm_sq (𝕜:=ℂ) u).symm
      _ = ∫ x, ‖u x‖^2 ∂ρ := by
        exact (integral_re (L2.integrable_inner (𝕜:=ℂ) u u)).symm.trans
          (integral_congr_ae (ae_of_all _ fun x => inner_self_eq_norm_sq (𝕜:=ℂ) (u x)))
      _ = ∫ x, ‖F (E.symm x)‖^2 ∂ρ := integral_congr_ae (rep.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
      _ = _ := mp.symm.integral_comp' (fun q => ‖F q‖^2)
  have recovery := mp.quasiMeasurePreserving.ae (chamberWedge_restrict S I U u ref equiv)
  filter_upwards [recovery,mp.quasiMeasurePreserving.ae rep] with q hw hu
  intro hi ho
  rw [hw ((chamberJoin_mem_labelChamber e U q).2 ⟨hi,ho⟩),hu,Function.comp_apply,E.symm_apply_apply]

end ThermalCrystals.PhysicalBoundary
