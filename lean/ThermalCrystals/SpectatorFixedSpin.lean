module

public import ThermalCrystals.SpectatorDamping

/-!
# The transfer preserves the number of electrons of each spin

An electron of spin `s` is removed and an electron of the same spin is inserted, and the damping
does not act on the spins. The transfer therefore acts within every sector of fixed spin. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace ThermalCrystals.Spectator

variable {S : Lattice} {n : ℕ}
/-- One for spin up and zero for spin down. -/
private abbrev upSpin (s : Fin 2) : ℕ := if s = 0 then 1 else 0

private theorem count_head (q : SectorConfig (n+1)) :
    upSpinCount q = upSpinCount (q ∘ Fin.succ) + upSpin (q 0).2 := by
  simp only [upSpinCount, Finset.card_filter, Fin.sum_univ_succ, Function.comp_apply, upSpin]
  omega

private theorem count_perm (σ : Equiv.Perm (Fin n)) (q : SectorConfig n) : upSpinCount (q ∘ σ) = upSpinCount q := by
  simp only [upSpinCount, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if (q i).2 = 0 then (1:ℕ) else 0)

private theorem grade_measurable (n k : ℕ) : MeasurableSet {q : SectorConfig n | upSpinCount q = k} := by
  let spin := fun (q : SectorConfig n) (i : Fin n) => (q i).2
  have hs : Measurable spin := Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have count : Measurable (upSpinCount : SectorConfig n → ℕ) := (measurable_of_finite
    (fun s : Fin n → Fin 2 => (Finset.univ.filter fun i => s i = 0).card)).comp hs
  exact count (measurableSet_singleton k)

/-- The part of a state with `k` electrons of spin up. -/
private def spinGrade (k : ℕ) (g : SpaceSpinL2 S n) : SpaceSpinL2 S n :=
  ((Lp.memLp g).indicator (grade_measurable n k).nullMeasurableSet).toLp _

private theorem grade_ae (k : ℕ) (g : SpaceSpinL2 S n) :
    ⇑(spinGrade k g) =ᵐ[fermionConfigMeasure S n] fun q => if upSpinCount q = k then g q else 0 :=
  by
    have h := ((Lp.memLp g).indicator (grade_measurable n k).nullMeasurableSet).coeFn_toLp
    filter_upwards [h] with q hq
    classical
    exact hq.trans (by simp [Set.indicator_apply])

private theorem grade_symmetric (k : ℕ) (f g : SpaceSpinL2 S n) :
    inner ℂ (spinGrade k f) g = inner ℂ f (spinGrade k g) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [grade_ae k f, grade_ae k g] with q hf hg
  rw [hf,hg]; split <;> simp

private theorem grade_smul (k : ℕ) (c : ℂ) (g : SpaceSpinL2 S n) :
    spinGrade k (c • g) = c • spinGrade k g := by
  apply Lp.ext
  filter_upwards [grade_ae k (c • g), grade_ae k g, Lp.coeFn_smul c g, Lp.coeFn_smul c (spinGrade k g)]
    with q h₁ h₂ h₃ h₄
  change (c • g) q = c * g q at h₃
  change (c • spinGrade k g) q = c * spinGrade k g q at h₄
  rw [h₁,h₄,h₂,h₃]; split <;> simp

private theorem grade_preserves (k : ℕ) (g : FermionSpace S n) : spinGrade k g.val ∈ FermionSpace S n := by
  apply (mem_fermionSpace _).mpr
  intro σ
  have perm : MeasurePreserving (fun q : SectorConfig n => q ∘ σ) (fermionConfigMeasure S n) (fermionConfigMeasure S n) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  let c : ℂ := Equiv.Perm.sign σ
  have alt := fermionPerm_apply_ae σ g.val
  rw [(mem_fermionSpace _).mp g.property σ] at alt
  have hAlt := alt.symm.trans (Lp.coeFn_smul c g.val)
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae σ (spinGrade k g.val), perm.quasiMeasurePreserving.ae (grade_ae k g.val),
    hAlt, grade_ae k g.val, Lp.coeFn_smul c (spinGrade k g.val)] with q h₁ h₂ h₃ h₄ h₅
  change spinGrade k g.val (q ∘ σ) = _ at h₂
  change g.val (q ∘ σ) = c * g.val q at h₃
  change (c • spinGrade k g.val) q = c * spinGrade k g.val q at h₅
  rw [h₁,h₂,count_perm,h₃,h₅,h₄]
  split <;> simp

/-- The part of an antisymmetric state with `k` electrons of spin up. -/
private def fermionSpinGrade (k : ℕ) (g : FermionSpace S n) : FermionSpace S n :=
  ⟨spinGrade k g.val, grade_preserves k g⟩

private theorem gradeF_eq_self_iff (k : ℕ) (g : FermionSpace S n) :
    fermionSpinGrade k g = g ↔ g.val ∈ SpinSector S n k := by
  constructor
  · intro e
    refine (mem_spinSector _ _).mpr ⟨g.property, ?_⟩
    have hv : spinGrade k g.val = g.val := congrArg Subtype.val e
    have rep := grade_ae k g.val
    rw [hv] at rep
    exact rep.mono fun q hq ne => hq.trans (ite_eq_right ne)
  · intro member
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [grade_ae k g.val, ((mem_spinSector _ _).mp member).2] with q h₁ h₂
    change spinGrade k g.val q = g.val q
    rw [h₁]; split <;> simp_all

/-- The orbital `u` has spin `s`. -/
def modeSpin (s : Fin 2) (u : Lp ℂ 2 (spaceSpinMeasure S)) : Prop :=
  ∀ᵐ t ∂spaceSpinMeasure S, t.2 ≠ s → u t = 0

private theorem insertion_grade (s : Fin 2) (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) (hs : modeSpin s u)
    (k : ℕ) (g : SpaceSpinL2 S n) :
    spinGrade (k+upSpin s) (tagInsertion S 0 u hu g) = tagInsertion S 0 u hu (spinGrade k g) := by
  have dis := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  have head := (Measure.quasiMeasurePreserving_fst.comp dis.quasiMeasurePreserving).ae hs
  have tail := (Measure.quasiMeasurePreserving_snd.comp dis.quasiMeasurePreserving).ae (grade_ae k g)
  apply Lp.ext
  filter_upwards [grade_ae (k+upSpin s) (tagInsertion S 0 u hu g), tagInsertion_ae S 0 u hu g,
    tagInsertion_ae S 0 u hu (spinGrade k g), head, tail] with q h₁ h₂ h₃ hup hg
  change (q 0).2 ≠ s → u (q 0) = 0 at hup
  change spinGrade k g (q ∘ Fin.succ) = (if upSpinCount (q ∘ Fin.succ) = k then g (q ∘ Fin.succ) else 0) at hg
  simp only [Fin.succAbove_zero] at h₂ h₃
  rw [h₁,h₂,h₃,hg,count_head]
  by_cases spin : (q 0).2 = s
  · simp [spin,mul_ite]
  · simp [hup spin]

private theorem annihilate_grade (s : Fin 2) (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (hs : modeSpin s u) (k : ℕ) (ψ : FermionSpace S (n+1)) :
    fermionSpinGrade k (annihilate S n u hu ψ) = annihilate S n u hu (fermionSpinGrade (k+upSpin s) ψ) := by
  let V := (tagInsertion S (0:Fin (n+1)) u hu).toContinuousLinearMap
  have adj : spinGrade k (V.adjoint ψ.val) = V.adjoint (spinGrade (k+upSpin s) ψ.val) := by
    apply ext_inner_left ℂ
    intro g
    rw [← grade_symmetric, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ← grade_symmetric]
    exact congrArg (fun v => inner ℂ v ψ.val) (insertion_grade s u hu hs k g).symm
  apply Subtype.ext
  change spinGrade k ((Real.sqrt (n+1) : ℂ) • V.adjoint ψ.val) =
    (Real.sqrt (n+1) : ℂ) • V.adjoint (spinGrade (k+upSpin s) ψ.val)
  rw [grade_smul, adj]

/-- Removing an electron of spin up lowers the number of electrons of spin up by one. Removing one
of spin down preserves it. -/
theorem annihilate_spinSector (s : Fin 2) (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (hs : modeSpin s u) (k : ℕ) (ψ : FermionSpace S (n+1))
    (member : ψ.val ∈ SpinSector S (n+1) (k + if s = 0 then 1 else 0)) :
    (annihilate S n u hu ψ).val ∈ SpinSector S n k := by
  apply (gradeF_eq_self_iff _ _).mp
  rw [annihilate_grade s u hu hs, (gradeF_eq_self_iff _ _).mpr member]

/-- Inserting an electron of spin up raises the number of electrons of spin up by one. Inserting
one of spin down preserves it. -/
theorem create_spinSector (s : Fin 2) (f : Lp ℂ 2 (spaceSpinMeasure S)) (hf : ‖f‖ = 1)
    (hs : modeSpin s f) (k : ℕ) (φ : FermionSpace S n) (member : φ.val ∈ SpinSector S n k) :
    ((annihilate S n f hf).adjoint φ).val ∈ SpinSector S (n+1) (k + if s = 0 then 1 else 0) := by
  apply (gradeF_eq_self_iff _ _).mp
  let A := annihilate S n f hf
  apply ext_inner_left ℂ
  intro g
  change inner ℂ g.val (spinGrade (k+upSpin s) (A.adjoint φ).val) = inner ℂ g (A.adjoint φ)
  rw [← grade_symmetric]
  change inner ℂ (fermionSpinGrade (k+upSpin s) g) (A.adjoint φ) = _
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, ← annihilate_grade s f hf hs]
  change inner ℂ (spinGrade k (A g).val) φ.val = _
  rw [grade_symmetric, show spinGrade k φ.val = φ.val from congrArg Subtype.val ((gradeF_eq_self_iff k φ).mpr member)]
  rfl

/-- The transfer preserves the number of electrons of spin up, if this number allows an electron
of spin `s`. -/
theorem dampedTransfer_spinSector (s : Fin 2) (f u : Lp ℂ 2 (spaceSpinMeasure S))
    (hf : ‖f‖ = 1) (hu : ‖u‖ = 1) (hfs : modeSpin s f) (hus : modeSpin s u)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (k : ℕ) (ψ : FermionSpace S (n+1)) (member : ψ.val ∈ SpinSector S (n+1) (k+if s = 0 then 1 else 0)) :
    (neutralTransfer S n f u hf hu (sectorDamping S n hε hh hp) ψ).val ∈
      SpinSector S (n+1) (k+if s = 0 then 1 else 0) :=
  create_spinSector s f hf hfs k _ (sectorDamping_spinSector S hε hh hp _ (annihilate_spinSector s u hu hus k ψ member))

/-- Without electrons of spin up, the annihilation of an electron of spin up gives zero. -/
theorem annihilate_zero_up (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (hs : modeSpin 0 u) (ψ : FermionSpace S (n+1)) (member : ψ.val ∈ SpinSector S (n+1) 0) :
    annihilate S n u hu ψ = 0 := by
  let V := (tagInsertion S (0:Fin (n+1)) u hu).toContinuousLinearMap
  have dis := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  have head := (Measure.quasiMeasurePreserving_fst.comp dis.quasiMeasurePreserving).ae hs
  have adj : V.adjoint ψ.val = 0 := by
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [tagInsertion_ae S 0 u hu g, head, ((mem_spinSector _ _).mp member).2] with q h₁ h₂ h₃
    change (q 0).2 ≠ (0 : Fin 2) → u (q 0) = 0 at h₂
    change inner ℂ (tagInsertion S 0 u hu g q) (ψ.val q) = 0
    rw [h₁]
    by_cases spin : (q 0).2 = 0
    · rw [h₃ (by simp [count_head, upSpin, spin]), inner_zero_right]
    · rw [h₂ spin, zero_mul, inner_zero_left]
  apply Subtype.ext
  change (Real.sqrt (n+1) : ℂ) • V.adjoint ψ.val = 0
  rw [adj, smul_zero]

/-- The transfer preserves every sector of fixed spin, also a sector without electrons of spin
`s`. -/
theorem dampedTransfer_all_spinSectors (s : Fin 2) (f u : Lp ℂ 2 (spaceSpinMeasure S))
    (hf : ‖f‖ = 1) (hu : ‖u‖ = 1) (hfs : modeSpin s f) (hus : modeSpin s u)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (k : ℕ) (ψ : FermionSpace S (n+1)) (member : ψ.val ∈ SpinSector S (n+1) k) :
    (neutralTransfer S n f u hf hu (sectorDamping S n hε hh hp) ψ).val ∈ SpinSector S (n+1) k := by
  by_cases hs : s = 0
  · subst s
    cases k with
    | zero =>
      simp only [neutralTransfer, ContinuousLinearMap.comp_apply, annihilate_zero_up u hu hus ψ member,
        map_zero, ZeroMemClass.coe_zero, Submodule.zero_mem]
    | succ k =>
      exact dampedTransfer_spinSector 0 f u hf hu hfs hus hε hh hp k ψ member
  · simpa only [ite_eq_right hs, Nat.add_zero] using dampedTransfer_spinSector s f u hf hu hfs hus hε hh hp k ψ
      (by simpa only [ite_eq_right hs, Nat.add_zero] using member)

end ThermalCrystals.Spectator
