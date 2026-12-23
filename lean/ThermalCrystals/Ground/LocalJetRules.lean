module

public import ThermalCrystals.Ground.FieldMultiplier

/-!
# Rules for weak derivatives on an open set

Local jets are preserved by restriction, sums, bounded operators on the values, and products with
smooth fields of operators (the product rule). A weak derivative that exists after multiplication
by every cutoff exists on the whole open set, and a jet extends to a larger set of multisets as
soon as one coordinate of each new multiset can be differentiated.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {U U' : Set (Euclid n)} {S S' : Set (Multiset (Fin n))}

/-! ## Weak derivatives of sums -/

theorem LocallyL2.mono {f : Euclid n → H} (h : LocallyL2 U f) (sub : U' ⊆ U) : LocallyL2 U' f :=
  fun φ hφ => h φ (hφ.trans sub)

theorem LocallyL2.integrable {f : Euclid n → H} (h : LocallyL2 U f) {φ : Cutoff n}
    (hφ : tsupport (⇑φ) ⊆ U) : Integrable (fun z => φ z • f z) volume := by
  have bounded : IsCompact (tsupport (⇑φ)) := φ.hasCompactSupport
  have finite : volume (tsupport (⇑φ)) ≠ ⊤ := bounded.measure_lt_top.ne
  refine (memLp_one_iff_integrable.mp ?_)
  refine (h φ hφ).mono_exponent_of_measure_support_ne_top (s := tsupport (⇑φ)) (fun z hz => ?_)
    finite (by norm_num)
  rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]

theorem LocallyL2.fibre {f : Euclid n → H} (h : LocallyL2 U f) (K : H →L[ℝ] V) :
    LocallyL2 U fun z => K (f z) := fun φ hφ =>
  (K.comp_memLp' (h φ hφ)).ae_eq (.of_forall fun _ => map_smul K _ _)

theorem locallyL2_zero : LocallyL2 U fun _ => (0 : H) := fun φ _ => by
  simpa only [smul_zero] using MemLp.zero'

theorem Lp.locallyL2 (f : Column n H) : LocallyL2 U f := fun φ _ =>
  (Lp.memLp (cutColumn φ f)).ae_eq (cutColumn_ae φ f)

theorem HasWeakDerivative.mono {b : Multiset (Fin n)} {f g : Euclid n → H}
    (h : HasWeakDerivative U b f g) (sub : U' ⊆ U) : HasWeakDerivative U' b f g :=
  fun φ hφ => h φ (hφ.trans sub)

theorem HasWeakDerivative.refl (f : Euclid n → H) : HasWeakDerivative U 0 f f := fun φ _ => by
  rw [cutDerivs_zero, Multiset.card_zero, pow_zero, one_smul]

theorem HasWeakDerivative.add {b : Multiset (Fin n)} {f f' g g' : Euclid n → H}
    (hf : LocallyL2 U f) (hf' : LocallyL2 U f') (hg : LocallyL2 U g) (hg' : LocallyL2 U g')
    (h : HasWeakDerivative U b f g) (h' : HasWeakDerivative U b f' g') :
    HasWeakDerivative U b (fun z => f z + f' z) (fun z => g z + g' z) := by
  intro φ hφ
  have hb := (tsupport_cutDerivs b φ).trans hφ
  simp only [smul_add]
  rw [integral_add (hf.integrable hb) (hf'.integrable hb), integral_add (hg.integrable hφ)
    (hg'.integrable hφ), h φ hφ, h' φ hφ, smul_add]

theorem HasWeakDerivative.fibre {b : Multiset (Fin n)} {f g : Euclid n → H} (hf : LocallyL2 U f)
    (hg : LocallyL2 U g) (h : HasWeakDerivative U b f g) (K : H →L[ℝ] V) :
    HasWeakDerivative U b (fun z => K (f z)) (fun z => K (g z)) := by
  intro φ hφ
  have hb := (tsupport_cutDerivs b φ).trans hφ
  have read {ψ : Cutoff n} {u : Euclid n → H} (hu : Integrable (fun z => ψ z • u z) volume) :
      ∫ z, ψ z • K (u z) = K (∫ z, ψ z • u z) := by
    rw [← K.integral_comp_comm hu]
    exact integral_congr_ae (.of_forall fun z => (map_smul K _ _).symm)
  rw [read (hf.integrable hb), read (hg.integrable hφ), h φ hφ, map_smul]

theorem HasWeakDerivative.zero {b : Multiset (Fin n)} :
    HasWeakDerivative U b (fun _ => (0 : H)) fun _ => 0 := fun φ _ => by
  simp only [smul_zero, integral_zero]

theorem LocallyL2.multisetSum {ι : Type*} (s : Multiset ι) {u : ι → Euclid n → V}
    (h : ∀ p ∈ s, LocallyL2 U (u p)) : LocallyL2 U fun z => (s.map fun p => u p z).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.sum_zero] using locallyL2_zero
  | cons p s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h p (Multiset.mem_cons_self p s)).add (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))

private theorem multisetSum {ι : Type*} {i : Fin n} (s : Multiset ι) {u v : ι → Euclid n → V}
    (h : ∀ p ∈ s, LocallyL2 U (u p) ∧ LocallyL2 U (v p) ∧ HasWeakDerivative U {i} (u p) (v p)) :
    HasWeakDerivative U {i} (fun z => (s.map fun p => u p z).sum)
      (fun z => (s.map fun p => v p z).sum) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero]
    exact .zero
  | cons p s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨a₁, a₂, a₃⟩ := h p (Multiset.mem_cons_self p s)
    have hs q (hq : q ∈ s) := h q (Multiset.mem_cons_of_mem hq)
    exact .add a₁ (.multisetSum s fun q hq => (hs q hq).1) a₂
      (.multisetSum s fun q hq => (hs q hq).2.1) a₃ (ih hs)

/-! ## Rules for jets -/

namespace LocalJet

variable {J J' : Multiset (Fin n) → Euclid n → H}

/-- A family in which each member is the weak derivative of the preceding one is a local jet. -/
theorem of_step (lower : IsLowerSet S) (mem : ∀ b ∈ S, LocallyL2 U (J b))
    (step : ∀ i b, i ::ₘ b ∈ S → HasWeakDerivative U {i} (J b) (J (i ::ₘ b))) :
    LocalJet U S J := by
  refine ⟨lower, mem, fun b hb => ?_⟩
  induction b using Multiset.induction_on with
  | empty => exact .refl _
  | cons i b ih => exact (ih (lower (Multiset.le_cons_self b i) hb)).cons (step i b hb)

theorem mono (jet : LocalJet U S J) (sub : U' ⊆ U) (lower : IsLowerSet S') (le : S' ⊆ S) :
    LocalJet U' S' J :=
  ⟨lower, fun b hb => (jet.mem b (le hb)).mono sub, fun b hb => (jet.weak b (le hb)).mono sub⟩

theorem fibre (jet : LocalJet U S J) (K : H →L[ℝ] V) : LocalJet U S fun b z => K (J b z) := by
  refine .of_step jet.lower (fun b hb => (jet.mem b hb).fibre K) fun i b hb => ?_
  exact HasWeakDerivative.fibre (jet.mem _ (jet.lower (Multiset.le_cons_self b i) hb))
    (jet.mem _ hb) (jet.step hb) K

theorem add (jet : LocalJet U S J) (jet' : LocalJet U S J') :
    LocalJet U S fun b z => J b z + J' b z := by
  refine .of_step jet.lower (fun b hb => (jet.mem b hb).add (jet'.mem b hb)) fun i b hb => ?_
  have hb' := jet.lower (Multiset.le_cons_self b i) hb
  exact HasWeakDerivative.add (jet.mem b hb') (jet'.mem b hb') (jet.mem _ hb) (jet'.mem _ hb)
    (jet.step hb) (jet'.step hb)

/-- The derivatives of the derivative along one coordinate. -/
theorem shift (jet : LocalJet U S J) (i : Fin n) :
    LocalJet U {c | i ::ₘ c ∈ S} fun c => J (i ::ₘ c) := by
  refine .of_step (fun b c le hb => jet.lower (Multiset.cons_le_cons i le) hb)
    (fun b hb => jet.mem _ hb) fun j b hb => ?_
  rw [Multiset.cons_swap]
  exact jet.step (Multiset.cons_swap i j b ▸ hb)

/-- The derivatives of the product of a field of operators and a function, by the product rule. -/
def leibniz (m : Multiset (Fin n) → Euclid n → H →L[ℝ] V) (J : Multiset (Fin n) → Euclid n → H)
    (b : Multiset (Fin n)) (z : Euclid n) : V :=
  (b.antidiagonal.map fun p => m p.1 z (J p.2 z)).sum

/-- **The product rule** for a smooth field of operators and a function with weak derivatives. -/
theorem field (openU : IsOpen U) (jet : LocalJet U S J)
    {m : Multiset (Fin n) → Euclid n → H →L[ℝ] V} (cont : ∀ c ∈ S, ContinuousOn (m c) U)
    (deriv : ∀ i c, i ::ₘ c ∈ S → ∀ z ∈ U,
      HasDerivAt (fun t : ℝ => m c (z + t • EuclideanSpace.single i (1:ℝ))) (m (i ::ₘ c) z) 0) :
    LocalJet U S (leibniz m J) := by
  have rule (i : Fin n) (b : Multiset (Fin n)) (hb : i ::ₘ b ∈ S) :
      ∀ p ∈ b.antidiagonal, LocallyL2 U (fun z => m p.1 z (J p.2 z)) ∧
        LocallyL2 U (fun z => m (i ::ₘ p.1) z (J p.2 z) + m p.1 z (J (i ::ₘ p.2) z)) ∧
        HasWeakDerivative U {i} (fun z => m p.1 z (J p.2 z))
          (fun z => m (i ::ₘ p.1) z (J p.2 z) + m p.1 z (J (i ::ₘ p.2) z)) := by
    intro p hp
    have eq := Multiset.mem_antidiagonal.mp hp
    have h₃ : i ::ₘ p.1 ∈ S :=
      jet.lower (Multiset.cons_le_cons i (eq ▸ Multiset.le_add_right _ _)) hb
    have h₄ : i ::ₘ p.2 ∈ S :=
      jet.lower (Multiset.cons_le_cons i (eq ▸ Multiset.le_add_left _ _)) hb
    have h₁ := jet.lower (Multiset.le_cons_self p.1 i) h₃
    have h₂ := jet.lower (Multiset.le_cons_self p.2 i) h₄
    exact ⟨(jet.mem _ h₂).field openU (cont _ h₁),
      ((jet.mem _ h₂).field openU (cont _ h₃)).add ((jet.mem _ h₄).field openU (cont _ h₁)),
      HasWeakDerivative.field openU (cont _ h₁) (cont _ h₃) (deriv i _ h₃) (jet.mem _ h₂)
        (jet.mem _ h₄) (jet.step h₄)⟩
  have total (i : Fin n) (b : Multiset (Fin n)) : leibniz m J (i ::ₘ b) = fun z =>
      (b.antidiagonal.map fun p => m (i ::ₘ p.1) z (J p.2 z) + m p.1 z (J (i ::ₘ p.2) z)).sum := by
    funext z
    simp only [leibniz, Multiset.antidiagonal_cons, Multiset.map_add, Multiset.map_map,
      Multiset.sum_add, Multiset.sum_map_add]
    exact add_comm _ _
  refine .of_step jet.lower (fun b hb => ?_) fun i b hb => ?_
  · refine LocallyL2.multisetSum _ fun p hp => ?_
    have eq := Multiset.mem_antidiagonal.mp hp
    exact (jet.mem _ (jet.lower (eq ▸ Multiset.le_add_left _ _) hb)).field openU
      (cont _ (jet.lower (eq ▸ Multiset.le_add_right _ _) hb))
  · rw [total]
    exact multisetSum _ (rule i b hb)

end LocalJet

end ThermalCrystals.Ground.LiftRegularity
