module

public import ThermalCrystals.Ground.ConormalColumnFormSource
public import ThermalCrystals.Ground.ConormalScalarWord

/-! # Bounded chart forms representing every ordered conormal derivative -/

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.ColumnRegularity
local notation "Form" Q => Q →L⋆[ℂ] Q →L[ℂ] ℂ

theorem exists_word_form {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (word : List ConormalGenerator) (R : ℝ) {U : Set Phys} (ho : IsOpen U) (bounded : ∀ x∈U, ‖x‖≤R)
    (F : Phys → Form Q) {C : ℝ} (hC : 0≤C) (hs : ∀ a b, ContDiffOn ℝ word.length (fun x => F x a b) U)
    (jet : ∀ j≤word.length, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => F y f h) x‖≤C*‖f‖*‖h‖) :
    ∃ G : Phys → Form Q, ∀ x∈U, ∀ f h, G x f h=conormalScalarWord word (fun y => F y f h) x := by
  induction word with
  | nil => exact ⟨F,fun _ _ _ _ => rfl⟩
  | cons V w ih =>
    obtain ⟨G,actual⟩ := ih (fun f h => (hs f h).of_le (by simp)) (fun j hj => jet j (by simp;omega))
    obtain ⟨D,hD,one⟩ := conormalScalarWord_jets w 1 R
    have primitive (f h : Q) := one ho bounded (fun x => F x f h) (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _))
      (by simpa only [List.length_cons,Nat.add_comm] using hs f h) (fun j hj x hx => jet j (by simpa only [List.length_cons,Nat.add_comm] using hj) x hx f h)
    have gs (f h : Q) : ContDiffOn ℝ 1 (fun x => G x f h) U := (primitive f h).1.congr (fun x hx => actual x hx f h)
    have localEq (x : Phys) (hx : x∈U) (f h : Q) : (fun y => G y f h)=ᶠ[𝓝 x] conormalScalarWord w (fun y => F y f h) :=
      Filter.mem_of_superset (ho.mem_nhds hx) fun y hy => actual y hy f h
    have cap (x : Phys) (hx : x∈U) (f h : Q) : ‖fderiv ℝ (fun y => G y f h) x‖≤(D*C)*‖f‖*‖h‖ := by
      rw [(localEq x hx f h).fderiv_eq]
      simpa only [norm_iteratedFDeriv_one,mul_assoc] using (primitive f h).2 1 le_rfl x hx
    obtain ⟨J,row⟩ := V.exists_form_jet G ho gs (mul_nonneg hD hC) cap
    refine ⟨J,fun x hx f h => ?_⟩
    rw [(row x hx).2 f h,(localEq x hx f h).fderiv_eq];rfl

/-- Uniform construction of the bounded form coefficient for any conormal
word. Its scalar pairings are the ordered derivatives of the input form.
For a nonempty word the anchor at x=0 follows even for an unanchored primitive. -/
theorem exists_conormal_word_increment (word : List ConormalGenerator) (k : ℕ) (R : ℝ) :
    ∃ D : ℝ, 0≤D ∧ ∀ {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
      {U : Set Phys}, IsOpen U → 0∈U → (∀ x∈U, ‖x‖≤R) →
      ∀ (F : Phys → Form Q) {C : ℝ}, 0≤C → (word=[] → ∀ f h, F 0 f h=0) →
      (∀ f h, ContDiffOn ℝ (max k 1+word.length : ℕ) (fun x => F x f h) U) →
      (∀ j≤(max k 1+word.length), ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => F y f h) x‖≤C*‖f‖*‖h‖) →
      ∃ B : AngularChartIncrement Q U k (D*C), ∀ x∈U, ∀ f h, B.val x f h=conormalScalarWord word (fun y => F y f h) x := by
  obtain ⟨D,hD,bound⟩ := conormalScalarWord_jets word (max k 1) R
  refine ⟨D,hD,?_⟩
  intro Q _ _ U ho hzero ball F C hC anchored hs jet
  obtain ⟨J,row⟩ := exists_word_form word R ho ball F hC
    (fun f h => (hs f h).of_le (by exact_mod_cast Nat.le_add_left word.length (max k 1))) (fun j hj => jet j (by omega))
  have read (f h : Q) := bound ho ball (fun x => F x f h) (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _))
    (hs f h) (fun j hj x hx => jet j hj x hx f h)
  refine ⟨⟨J,?_,fun f h => (read f h).1.congr (fun x hx => row x hx f h),?_⟩,row⟩
  · intro f h
    rw [row 0 hzero]
    cases word with
    | nil => exact anchored rfl f h
    | cons v w => simp [conormalScalarWord]
  · intro j hj x hx f h
    have eq : (fun y => J y f h)=ᶠ[𝓝 x] conormalScalarWord word (fun y => F y f h) :=
      Filter.mem_of_superset (ho.mem_nhds hx) fun y hy => row y hy f h
    have e := (eq.iteratedFDeriv ℝ j).self_of_nhds
    rw [e]
    simpa only [mul_assoc] using (read f h).2 j hj x hx

end ThermalCrystals.Ground.ColumnRegularity
