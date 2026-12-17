import ThermalCrystals.Ground.TwoHoleTailAssemblyT3MemLp
import ThermalCrystals.Ground.TwoHoleConormalSlice
import ThermalCrystals.Ground.TwoHoleDifferenceQuotientLimit

/-!
# Bundle the kinetic inputs of the T3 trace

Pack the thirteen ordered y-slots of the projected high tail and its dilation
successor into the Hilbert fibre read by T3. This step only combines kinetic
columns. It does not identify a projected limit or prove a shell rate.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- The empty, singleton, and ordered doubleton y-words, without unused slots. -/
abbrev T3JetSlot := Unit ⊕ (Fin 3 ⊕ (Fin 3 × Fin 3))

/-- The outer sum in the second-order jet adds the rightmost letter first. -/
def t3JetWord : T3JetSlot → List (Fin 3)
  | .inl _ => []
  | .inr (.inl i) => [i]
  | .inr (.inr (i, j)) => [j, i]

private theorem localJetNormSq_two_eq_sum {K : Type*} [NormedAddCommGroup K]
    (Y : Set Phys) (J : List (Fin 3) → Phys → K) :
    localJetNormSq Y J 2 = ∑ j : T3JetSlot, ∫ y in Y, ‖J (t3JetWord j) y‖ ^ 2 := by
  let f (w : List (Fin 3)) : ℝ := ∫ y in Y, ‖J w y‖ ^ 2
  calc
    localJetNormSq Y J 2 = f [] + (∑ i : Fin 3, f [i]) + ∑ i : Fin 3, ∑ j : Fin 3, f [j, i] := by
      simp [localJetNormSq, Finset.sum_range_succ, localJetIntegral, f]
    _ = ∑ j : T3JetSlot, f (t3JetWord j) := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, t3JetWord, add_assoc]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev SlotBundle (H : Type*) := PiLp 2 (fun _ : T3JetSlot => H)

private theorem slot_memLp (u : T3JetSlot → Lp H 2 μ) :
    MemLp (fun x : Phys => (WithLp.toLp 2 (fun j => u j x) : SlotBundle H)) 2 μ :=
  MemLp.of_eval_piLp (fun j => Lp.memLp (u j))

private def slotPack (u : T3JetSlot → Lp H 2 μ) : Lp (SlotBundle H) 2 μ :=
  (slot_memLp u).toLp _

private theorem slotPack_ae (u : T3JetSlot → Lp H 2 μ) :
    ∀ᵐ x ∂μ, slotPack u x = WithLp.toLp 2 (fun j => u j x) :=
  (slot_memLp u).coeFn_toLp

private theorem slotPack_norm_sq (u : T3JetSlot → Lp H 2 μ) :
    ∀ᵐ x ∂μ, ‖slotPack u x‖ ^ 2 = ∑ j, ‖u j x‖ ^ 2 := by
  filter_upwards [slotPack_ae u] with x hx
  rw [hx, PiLp.norm_sq_eq_of_L2] <;> rfl

private theorem slotPack_eNorm_sq (u : T3JetSlot → Lp H 2 μ) :
    (fun x => ‖slotPack u x‖ₑ ^ 2) =ᵐ[μ] fun x => ENNReal.ofReal (∑ j, ‖u j x‖ ^ 2) := by
  filter_upwards [slotPack_norm_sq u] with x hx
  rw [← hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem slotPack_weak {Ω : Set Phys} (u d : T3JetSlot → Lp H 2 μ)
    (hrow : ∀ j, ConormalGenerator.dilation.WeakDerivativeOn Ω (u j) (d j)) :
    ConormalGenerator.dilation.WeakDerivativeOn Ω (slotPack u) (slotPack d) := by
  intro φ hφ hc hΩ
  let g := ConormalSlice.testFn .dilation φ
  have hu : Integrable (fun x => g x • slotPack u x) μ :=
    ConormalSlice.pairing_integrable
      ((ConormalSlice.testFn_continuous .dilation hφ).memLp_of_hasCompactSupport
        (ConormalSlice.testFn_compactSupport .dilation hc)) (Lp.memLp (slotPack u))
  have hd : Integrable (fun x => φ x • slotPack d x) μ :=
    ConormalSlice.pairing_integrable (hφ.continuous.memLp_of_hasCompactSupport hc) (Lp.memLp (slotPack d))
  apply PiLp.ext
  intro j
  let P : SlotBundle H →L[ℝ] H :=
    (PiLp.proj 2 (fun _ : T3JetSlot => H) j : SlotBundle H →L[ℂ] H).restrictScalars ℝ
  change P (∫ x, g x • slotPack u x) = P (-∫ x, φ x • slotPack d x)
  rw [map_neg, ← P.integral_comp_comm hu, ← P.integral_comp_comm hd]
  have hun : (∫ x, P (g x • slotPack u x)) = ∫ x, g x • u j x := by
    apply integral_congr_ae
    filter_upwards [slotPack_ae u] with x hx
    rw [map_smul, hx] <;> rfl
  have hdn : (∫ x, P (φ x • slotPack d x)) = ∫ x, φ x • d j x := by
    apply integral_congr_ae
    filter_upwards [slotPack_ae d] with x hx
    rw [map_smul, hx] <;> rfl
  rw [hun, hdn]
  exact hrow j φ hφ hc hΩ

/-- Read a single restricted kinetic slot without elaborating the bundled fibre. -/
private theorem localSlotIntegral_le_norm_sq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (Y : Set Phys) (f : Lp K 2 (volume : Measure Phys)) (g : Phys → K)
    (hread : (fun y : Phys => f y) =ᵐ[(volume : Measure Phys).restrict Y] g) :
    (∫ y in Y, ‖g y‖ ^ (2 : ℕ) ∂(volume : Measure Phys)) ≤ ‖f‖ ^ (2 : ℕ) := by
  have here : (fun y : Phys => ‖g y‖ ^ (2 : ℕ)) =ᵐ[(volume : Measure Phys).restrict Y]
      (fun y : Phys => ‖f y‖ ^ (2 : ℕ)) :=
    hread.symm.mono fun _ hy => congrArg (fun z : K => ‖z‖ ^ (2 : ℕ)) hy
  have hf : Integrable (fun y : Phys => ‖f y‖ ^ (2 : ℕ)) (volume : Measure Phys) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h0 : ∀ᵐ y ∂(volume : Measure Phys), 0 ≤ ‖f y‖ ^ (2 : ℕ) :=
    ae_of_all _ fun y => sq_nonneg ‖f y‖
  calc
    (∫ y in Y, ‖g y‖ ^ (2 : ℕ) ∂(volume : Measure Phys)) =
        (∫ y in Y, ‖f y‖ ^ (2 : ℕ) ∂(volume : Measure Phys)) := integral_congr_ae here
    _ ≤ (∫ y, ‖f y‖ ^ (2 : ℕ) ∂(volume : Measure Phys)) :=
      setIntegral_le_integral (s := Y) hf h0
    _ = ‖f‖ ^ (2 : ℕ) :=
      DifferenceQuotientLimit.integral_norm_sq f

private theorem localJetNormSq_le_slot_sum {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (Y : Set Phys) (J : List (Fin 3) → Phys → K)
    (v : T3JetSlot → Lp K 2 μ)
    (hread : ∀ j : T3JetSlot,
      (fun y : Phys => v j y) =ᵐ[(volume : Measure Phys).restrict Y] J (t3JetWord j)) :
    localJetNormSq Y J 2 ≤ ∑ j, ‖v j‖ ^ 2 := by
  rw [localJetNormSq_two_eq_sum Y J]
  exact Finset.sum_le_sum fun j _ =>
    localSlotIntegral_le_norm_sq (K := K) Y (v j) (J (t3JetWord j)) (hread j)

private theorem slotPack_localJetNormSq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (X Y : Set Phys) (J : List (Fin 3) → Phys × Phys → K)
    (u : T3JetSlot → Lp (Lp K 2 μ) 2 μ)
    (hread : ∀ᵐ x ∂((volume : Measure Phys).restrict X), ∀ j : T3JetSlot,
      (fun y : Phys => u j x y) =ᵐ[(volume : Measure Phys).restrict Y]
        (fun y : Phys => J (t3JetWord j) (x, y))) :
    ∀ᵐ x ∂((volume : Measure Phys).restrict X),
      localJetNormSq Y (fun w y => J w (x, y)) 2 ≤ ‖slotPack (H := Lp K 2 μ) u x‖ ^ 2 := by
  have hnorm : ∀ᵐ x ∂((volume : Measure Phys).restrict X),
      ‖slotPack (H := Lp K 2 μ) u x‖ ^ 2 = ∑ j, ‖u j x‖ ^ 2 :=
    ae_restrict_of_ae (slotPack_norm_sq (H := Lp K 2 μ) u)
  filter_upwards [hread, hnorm] with x hx hn
  let v : T3JetSlot → Lp K 2 μ := fun j => u j x
  have hle : localJetNormSq Y (fun w y => J w (x, y)) 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
    localJetNormSq_le_slot_sum (K := K) Y (fun w y => J w (x, y)) v hx
  exact hle.trans_eq hn.symm

private theorem slotPack_shell_cap (R : ℝ) (u d : T3JetSlot → Lp H 2 μ)
    (cap : ℝ → ℝ≥0∞)
    (hshell : ∀ t : ℝ, 0 < t → t ≤ R / 2 →
      let A := {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}
      (∫⁻ x in A, ENNReal.ofReal (∑ j, ‖u j x‖ ^ 2)) +
        (∫⁻ x in A, ENNReal.ofReal (∑ j, ‖d j x‖ ^ 2)) ≤ cap t) :
    ∀ t : ℝ, 0 < t → t ≤ R / 2 →
      let A := {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}
      (∫⁻ x in A, ‖slotPack u x‖ₑ ^ 2) + (∫⁻ x in A, ‖slotPack d x‖ₑ ^ 2) ≤ cap t := by
  intro t ht htr
  dsimp only
  rw [lintegral_congr_ae (ae_restrict_of_ae (slotPack_eNorm_sq u)),
    lintegral_congr_ae (ae_restrict_of_ae (slotPack_eNorm_sq d))]
  exact hshell t ht htr

/-- Bundle already identified kinetic slots for `T3_ungauge_of_joint_memLp`.
The component rows are on the punctured chart. The shell estimate is the paid
sum of the actual kinetic slots of the high tail and its dilation. Only the
empty x-word needs the joint readout to dominate the local y-jet norm. -/
theorem T3_bundle_of_projected_slots {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (R s : ℝ) (J : List (Fin 3) → Phys × Phys → K)
    (u d : T3JetSlot → Lp (Lp K 2 μ) 2 μ) (cap : ℝ → ℝ≥0∞)
    (hrow : ∀ j, ConormalGenerator.dilation.WeakDerivativeOn (ball (0 : Phys) R \ {0}) (u j) (d j))
    (hshell : ∀ t : ℝ, 0 < t → t ≤ R / 2 →
      let A := {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}
      (∫⁻ x in A, ENNReal.ofReal (∑ j, ‖u j x‖ ^ 2)) +
        (∫⁻ x in A, ENNReal.ofReal (∑ j, ‖d j x‖ ^ 2)) ≤ cap t)
    (hread : ∀ᵐ x ∂((volume : Measure Phys).restrict (ball (0 : Phys) R)), ∀ j : T3JetSlot,
      (fun y => u j x y) =ᵐ[(volume : Measure Phys).restrict (ball (0 : Phys) s)] fun y => J (t3JetWord j) (x, y)) :
    ∃ U D : Lp (PiLp 2 (fun _ : T3JetSlot => Lp K 2 μ)) 2 μ,
      ConormalGenerator.dilation.WeakDerivativeOn (ball (0 : Phys) R \ {0}) U D ∧
      (∀ t : ℝ, 0 < t → t ≤ R / 2 →
        let A := {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}
        (∫⁻ x in A, ‖U x‖ₑ ^ 2) + (∫⁻ x in A, ‖D x‖ₑ ^ 2) ≤ cap t) ∧
      ∀ᵐ x ∂((volume : Measure Phys).restrict (ball (0 : Phys) R)),
        localJetNormSq (ball (0 : Phys) s) (fun w y => J w (x, y)) 2 ≤ ‖U x‖ ^ 2 := by
  let H₂ := Lp K 2 (volume : Measure Phys)
  let U : Lp (SlotBundle H₂) 2 μ := slotPack (H := H₂) u
  let D : Lp (SlotBundle H₂) 2 μ := slotPack (H := H₂) d
  exact ⟨U, D, slotPack_weak (H := H₂) u d hrow, slotPack_shell_cap (H := H₂) R u d cap hshell,
    slotPack_localJetNormSq (K := K) (ball (0 : Phys) R) (ball (0 : Phys) s) J u hread⟩

end ThermalCrystals.Ground.ColumnEngine
