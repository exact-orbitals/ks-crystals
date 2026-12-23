module

public import ThermalCrystals.GibbsLocalSpinRegion

/-! Spin count and antisymmetry when the electrons are split into those inside a set `U` and those
outside. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Interacting
variable {N n m : ℕ}

lemma chamberJoin_at (e : Fin n ⊕ Fin m ≃ Fin N) (y : SectorConfig n) (b : SectorConfig m)
    (a : Fin n ⊕ Fin m) : chamberJoin e (y,b) (e a) = Sum.elim y b a := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e _ (e a) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases a <;> rfl

/-- The numbers of electrons with spin up inside and outside add up to the total. -/
theorem chamberJoin_upSpinCount (e : Fin n ⊕ Fin m ≃ Fin N) (y : SectorConfig n) (b : SectorConfig m) :
    upSpinCount (chamberJoin e (y,b)) = upSpinCount y + upSpinCount b := by
  classical
  simp only [upSpinCount,Finset.card_filter]
  rw [← Equiv.sum_comp e (fun k => if (chamberJoin e (y,b) k).2 = 0 then (1:ℕ) else 0)]
  simp only [chamberJoin_at,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

private lemma positions_comp {U : Set Cell} (b : SectorConfig m) (τ : Equiv.Perm (Fin m)) :
    b ∘ τ ∈ chamberPositions U ↔ b ∈ chamberPositions U := by
  constructor
  · intro h i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (τ.symm i)
  · exact fun h i => h (τ i)

/-- An antisymmetric function remains antisymmetric in the outside electrons when the inside
electrons are fixed, for almost every position of the inside electrons. -/
theorem chamberColumn_exterior_antisymmetric (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (v : SpaceSpinL2 S N) (hv : v ∈ FermionSpace S N) :
    ∀ᵐ y ∂fermionConfigMeasure S n, ∀ τ : Equiv.Perm (Fin m), ∀ᵐ b ∂fermionConfigMeasure S m,
      chamberColumn S e U v y (b ∘ τ) =
        ((Equiv.Perm.sign τ : ℤ):ℂ) * chamberColumn S e U v y b := by
  classical
  apply ae_all_iff.2
  intro τ
  let π := e.permCongr (Equiv.sumCongr (Equiv.refl (Fin n)) τ)
  have join (q : SectorConfig n × SectorConfig m) :
      chamberJoin e (q.1,q.2 ∘ τ) = chamberJoin e q ∘ π := by
    funext k
    obtain ⟨a,rfl⟩ := e.surjective k
    rw [chamberJoin_at]
    simp only [Function.comp_apply,π,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    rw [chamberJoin_at]
    cases a <;> rfl
  have sign : Equiv.Perm.sign π = Equiv.Perm.sign τ := by simp [π,Equiv.Perm.sign_sumCongr]
  let c : ℂ := ((Equiv.Perm.sign π : ℤ):ℂ)
  have anti := (mem_fermionSpace v).1 hv π
  have physically : ∀ᵐ x ∂fermionConfigMeasure S N, v (x ∘ π) = c*v x := by
    filter_upwards [fermionPerm_apply_ae π v,Lp.coeFn_smul c v] with x hx hs
    change (c • v) x = c * v x at hs
    rw [← hx,anti,hs]
  have pulled := (chamberJoin_preserving S e).quasiMeasurePreserving.ae physically
  apply Measure.ae_ae_of_ae_prod (p:=fun q : SectorConfig n × SectorConfig m =>
    chamberColumn S e U v q.1 (q.2 ∘ τ) = ((Equiv.Perm.sign τ : ℤ):ℂ) * chamberColumn S e U v q.1 q.2)
  filter_upwards [pulled] with q hq
  dsimp only [chamberColumn]
  by_cases hy : q.1 ∈ chamberPositions U
  · by_cases hb : q.2 ∈ chamberPositions Uᶜ
    · have hb' := (positions_comp q.2 τ).2 hb
      simp only [Set.indicator_of_mem (Set.mk_mem_prod hy hb'),Set.indicator_of_mem (Set.mk_mem_prod hy hb)]
      rw [join, hq]
      simp [c,sign]
    · have hb' := mt (positions_comp q.2 τ).1 hb
      simp [Set.indicator,hy,hb,hb']
  · simp [Set.indicator,hy]

end ThermalCrystals.Interacting
