import ThermalCrystals.LocalWindowEventOperator
import ThermalCrystals.DirectCountGramBank
import ThermalCrystals.LocalGatedChamberPotential

/-! # Physical orbital selection and its full-sector operator on an accepted event -/
noncomputable section
open MeasureTheory Set Finset Filter
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
namespace ThermalCrystals.BlobBudget
open PhysicalBoundary CanonicalOccupations

abbrev WindowOutcome (n : ℕ) := (t : Fin n → ℕ) × Finset (WindowRowIndex t)

private def maskEnum {α : Type} [Fintype α] {n : ℕ} (I : Finset α) (h : I.card=n) : Fin n ≃ ↥I :=
  (Fintype.equivFinOfCardEq (show Fintype.card (↥I)=n from (Fintype.card_coe I).trans h)).symm

/-- A count-correct mask uses exactly its own normalized rows. An impossible
mask of a different size contributes zero to the ensemble. -/
def maskRows {n : ℕ} {t : Fin n → ℕ} (I : Finset (WindowRowIndex t))
    (f : WindowRowIndex t → C(Cell,ℝ)) (i : Fin n) : C(Cell,ℝ) :=
  if h : I.card=n then f (maskEnum I h i).val else 0

/-- The active allocation is unique on each old list. Its finite law gives
unit mass on the countable space of all allocation/mask outcomes. -/
private theorem allocation_mass {n : ℕ} (m : Fin n → ℕ) (p : WindowOutcome n → ℝ)
    (off : ∀ j, m ≠ j.1 → p j=0) (one : ∑ I, p ⟨m,I⟩ = 1) : HasSum p 1 := by
  classical
  let incl : Finset (WindowRowIndex m) ↪ WindowOutcome n :=
    ⟨fun I => ⟨m,I⟩,fun I J h => by cases h; rfl⟩
  let s := Finset.univ.map incl
  have sum : ∑ j ∈ s, p j = 1 := by
    rw [Finset.sum_map]
    exact one
  rw [← sum]
  apply hasSum_sum_of_ne_finset_zero
  rintro ⟨j,I⟩ out
  apply off
  rintro rfl
  exact out (Finset.mem_map.mpr ⟨I,Finset.mem_univ _,rfl⟩)

/-- A measurable gate in the original labelled chamber gives an explicit
positive operator on the entire supercell spin sector. Its trace is the old
chamber mass restricted to this gate. Its orbital law is the same witness
that satisfies the signed conducting-Green estimate. -/
theorem gated_physical_event_rotation_sectors (Λ : Lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N n m l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G → ∀ (e : Fin (n+2) ⊕ Fin m ≃ Fin N)
      (D : Set Phys) (hD : MeasurableSet (greenProjection (Λ.supercell l hl) '' D))
      (E : Set (SectorConfig (n+2))) (hE : MeasurableSet E)
      {u : Phys → ℝ}, UnitBlob u → ∀ {U : ℝ}, (∀ x, |u x| ≤ U) →
      ∀ (a : E → Fin (n+2) → ℝ) (y : E → Fin (n+2) → Phys),
      (∀ i, Measurable (fun t => a t i)) → (∀ i, Measurable (fun t => y t i)) →
      ∀ {r K B H c₀ : ℝ}, (∀ t, GatedRadii (a t) r K B H c₀) →
      (∀ t i, a t i ≤ greenInjectivityRadius (Λ.supercell l hl)) →
      (∀ t i, tsupport (blobRoot u (a t i) (y t i)) ⊆ D) →
      let S := Λ.supercell l hl
      let alloc := fun t => blobModeCount (max 1 (64*U^2)) (fun i => (a t i)^(-(6/5):ℝ))
      let ρ := fun t θ => ∑ i, periodizedSmear S (fun x => (blobRoot u (a t i) (y t i) x)^2) θ
      let gate := greenProjection S '' D
      ∃ (p : WindowOutcome (n+2) → SectorConfig (n+2) → ℝ)
        (F : (t : Fin (n+2) → ℕ) → WindowRowIndex t → SectorConfig (n+2) → C(Cell,ℝ)),
        (∀ j, Measurable (p j)) ∧
        (∀ t i, Measurable (fun z : SectorConfig (n+2) × Cell => F t i z.1 z.2)) ∧
        (∀ j z, p j z ∈ Icc (0:ℝ) 1) ∧
        (∀ z, HasSum (fun j => p j z) (E.indicator (fun _ => (1:ℝ)) z)) ∧
        (∀ z : E, SignedWindowRotation (n:=n) S G (C/(l:ℝ))
          (blockColumn (alloc z) S u (a z) (y z))
          (fun i => F (alloc z) i z.val) (fun I => p ⟨alloc z,I⟩ z.val) (ρ z)) ∧
        ∀ {V : Submodule ℂ (SpaceSpinL2 S N)}, IsPreparationSector V →
        ∀ (v : SpaceSpinL2 S N), v ∈ V →
          let μ := fermionConfigMeasure S (n+2)
          let ν := fermionConfigMeasure S m
          let w := fun (j : WindowOutcome (n+2)) z => preparedKet S (weightedWindowExtension S e gate v (p j)
            (fun x => maskRows j.2 (fun i => F j.1 i x)) z)
          let A := fun j => ensembleOperator μ (w j)
          let T := ∑' j, A j
          let mult := (Fintype.card (Equiv.Perm (Fin N)):ℝ)/(chamberStabilizer (insideLabels e)).card
          HasSum A T ∧ T.IsPositive ∧ (∀ z, T z ∈ V) ∧
            ∀ {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ (SpaceSpinL2 S N)),
              HasSum (fun j => (inner ℂ (b j) (T (b j))).re)
                (∫ z in E, mult*∫ x, ‖chamberColumn S e gate v z x‖^2 ∂ν ∂μ) := by
  classical
  obtain ⟨C,hC,greenBank⟩ := gated_green_rotation_bank Λ
  refine ⟨C,hC,?_⟩
  intro N n m l hl G green e D hD E hE u hu U bound a y ma my r K B H c₀ good small support S alloc ρ gate
  obtain ⟨q,f,mq,mf,off,bank⟩ := greenBank hu bound hl green a y ma my good small
  have cont (t i) (z : E) : Continuous (f t i z) := by
    by_cases eq : alloc z=t
    · subst t
      obtain ⟨_,_,_,hc,_⟩ := (bank z).1
      exact hc i
    · rw [show f t i z = fun _ => 0 from funext ((off z t eq).2 i)]
      exact continuous_const
  let p := fun (j : WindowOutcome (n+2)) (z : SectorConfig (n+2)) =>
    if hz : z ∈ E then q j.1 j.2 ⟨z,hz⟩ else 0
  let F := fun t i (z : SectorConfig (n+2)) =>
    if hz : z ∈ E then (⟨f t i ⟨z,hz⟩,cont t i ⟨z,hz⟩⟩ : C(Cell,ℝ)) else 0
  have mp j : Measurable (p j) := (mq j.1 j.2).dite measurable_const hE
  have mF t i : Measurable (fun z : SectorConfig (n+2) × Cell => F t i z.1 z.2) := by
    let Z := {z : SectorConfig (n+2) × Cell // z.1 ∈ E}
    let embed := fun z : Z => ((⟨z.val.1,z.property⟩ : E),z.val.2)
    have emb : Measurable embed :=
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_snd.comp measurable_subtype_coe)
    have ext := ((mf t i).comp emb).dite (measurable_const (a:=0)) (measurable_fst hE)
    convert ext using 1
    funext z
    by_cases hz : z.1 ∈ E <;> simp [F,embed,hz]
  have law (z : E) : SignedWindowRotation (n:=n) S G (C/(l:ℝ))
      (blockColumn (alloc z) S u (a z) (y z))
      (fun i => F (alloc z) i z.val) (fun I => p ⟨alloc z,I⟩ z.val) (ρ z) := by
    simpa only [p,F,dif_pos z.property,ContinuousMap.coe_mk] using bank z
  have offp (z : E) (j : WindowOutcome (n+2)) (ne : alloc z≠j.1) : p j z.val=0 := by
    simpa only [p,dif_pos z.property] using (off z j.1 ne).1 j.2
  have range j z : p j z ∈ Icc (0:ℝ) 1 := by
    by_cases hz : z ∈ E
    · let x : E := ⟨z,hz⟩
      obtain ⟨t,I⟩ := j
      by_cases eq : alloc x=t
      · subst t
        obtain ⟨_,P,hp,_⟩ := (law x).1
        have one : ∑ J, P.prob J = 1 := by simpa [moment] using P.mass
        rw [← show P.prob I=p ⟨alloc x,I⟩ z from hp I]
        exact ⟨P.nonneg I, (single_le_sum (f:=P.prob) (fun J _ => P.nonneg J) (mem_univ I)).trans_eq one⟩
      · rw [show p ⟨t,I⟩ z=0 from offp x ⟨t,I⟩ eq]
        exact ⟨le_rfl,zero_le_one⟩
    · simp [p,hz]
  have mass z : HasSum (fun j => p j z) (E.indicator (fun _ => (1:ℝ)) z) := by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
      let x : E := ⟨z,hz⟩
      apply allocation_mass (alloc x) _ (offp x)
      obtain ⟨_,P,hp,_⟩ := (law x).1
      simpa only [← hp] using (show ∑ I, P.prob I=1 by simpa [moment] using P.mass)
    · simpa [p,hz] using (hasSum_zero (β:=WindowOutcome (n+2)) (α:=ℝ))
  refine ⟨p,F,mp,mF,range,mass,law,?_⟩
  intro V hV v hv
  apply window_event_operator_in S e gate hD hV v hv E hE p mp range mass
  · intro j i
    by_cases h : j.2.card=n+2
    · simpa only [maskRows,dif_pos h] using mF j.1 (maskEnum j.2 h i).val
    · simpa only [maskRows,dif_neg h,ContinuousMap.zero_apply] using (measurable_const (a:=(0:ℝ)))
  all_goals
    intro j z hp
    have hz : z ∈ E := by by_contra bad; simp [p,bad] at hp
    let x : E := ⟨z,hz⟩
    obtain ⟨t,I⟩ := j
    have eq : alloc x = t := by by_contra ne; exact (ne_of_gt hp) (offp x ⟨t,I⟩ ne)
    subst t
    obtain ⟨_,P,prob,_,orth,_⟩ := (law x).1
    have pos : 0 < P.prob I := by rwa [prob]
    obtain ⟨card,orthI⟩ := orth I pos
    let enum := maskEnum I card
  · intro i j
    simpa [maskRows,card,enum] using orthI (enum i) (enum j)
  · intro i θ hθ
    have vanish := (law x).1.outside_physical_gate hu (a x) (good x).pos (small x) (y x) D
      (support x) hp (enum i).property hθ
    simpa only [maskRows,dif_pos card,enum] using vanish

theorem gated_physical_event_operator_sectors (Λ : Lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N n m l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G → ∀ (e : Fin (n+2) ⊕ Fin m ≃ Fin N)
      (D : Set Phys) (hD : MeasurableSet (greenProjection (Λ.supercell l hl) '' D))
      (E : Set (SectorConfig (n+2))) (hE : MeasurableSet E)
      {u : Phys → ℝ}, UnitBlob u → ∀ {U : ℝ}, (∀ x, |u x| ≤ U) →
      ∀ (a : E → Fin (n+2) → ℝ) (y : E → Fin (n+2) → Phys),
      (∀ i, Measurable (fun t => a t i)) → (∀ i, Measurable (fun t => y t i)) →
      ∀ {r K B H c₀ : ℝ}, (∀ t, GatedRadii (a t) r K B H c₀) →
      (∀ t i, a t i ≤ greenInjectivityRadius (Λ.supercell l hl)) →
      (∀ t i, tsupport (blobRoot u (a t i) (y t i)) ⊆ D) →
      let S := Λ.supercell l hl
      let alloc := fun t => blobModeCount (max 1 (64*U^2)) (fun i => (a t i)^(-(6/5):ℝ))
      let ρ := fun t θ => ∑ i, periodizedSmear S (fun x => (blobRoot u (a t i) (y t i) x)^2) θ
      let gate := greenProjection S '' D
      ∃ (p : WindowOutcome (n+2) → SectorConfig (n+2) → ℝ)
        (F : (t : Fin (n+2) → ℕ) → WindowRowIndex t → SectorConfig (n+2) → C(Cell,ℝ)),
        (∀ j, Measurable (p j)) ∧
        (∀ t i, Measurable (fun z : SectorConfig (n+2) × Cell => F t i z.1 z.2)) ∧
        (∀ j z, p j z ∈ Icc (0:ℝ) 1) ∧
        (∀ z, HasSum (fun j => p j z) (E.indicator (fun _ => (1:ℝ)) z)) ∧
        (∀ z : E, SignedSlaterMarginals (n:=n) S G (C/(l:ℝ))
          (fun i => F (alloc z) i z.val) (fun I => p ⟨alloc z,I⟩ z.val) (ρ z)) ∧
        ∀ {V : Submodule ℂ (SpaceSpinL2 S N)}, IsPreparationSector V →
        ∀ (v : SpaceSpinL2 S N), v ∈ V →
          let μ := fermionConfigMeasure S (n+2)
          let ν := fermionConfigMeasure S m
          let w := fun (j : WindowOutcome (n+2)) z => preparedKet S (weightedWindowExtension S e gate v (p j)
            (fun x => maskRows j.2 (fun i => F j.1 i x)) z)
          let A := fun j => ensembleOperator μ (w j)
          let T := ∑' j, A j
          let mult := (Fintype.card (Equiv.Perm (Fin N)):ℝ)/(chamberStabilizer (insideLabels e)).card
          HasSum A T ∧ T.IsPositive ∧ (∀ z, T z ∈ V) ∧
            ∀ {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ (SpaceSpinL2 S N)),
              HasSum (fun j => (inner ℂ (b j) (T (b j))).re)
                (∫ z in E, mult*∫ x, ‖chamberColumn S e gate v z x‖^2 ∂ν ∂μ) := by
  obtain ⟨C,hC,bank⟩ := gated_physical_event_rotation_sectors Λ
  refine ⟨C,hC,?_⟩
  intro N n m l hl G green e D hD E hE u hu U bound a y ma my r K B H c₀ good small support S alloc ρ gate
  obtain ⟨p,F,mp,mF,range,mass,law,operators⟩ := bank hl green e D hD E hE hu bound a y ma my good small support
  exact ⟨p,F,mp,mF,range,mass,fun z => (law z).signed,operators⟩

end ThermalCrystals.BlobBudget
