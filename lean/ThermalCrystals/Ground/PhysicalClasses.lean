import ThermalCrystals.Ground.OriginDataLocal
import ThermalCrystals.Ground.TheoremJRows34
import ThermalCrystals.Ground.TheoremJRow6

/-! The prescribed source has the three required classes directly from its six rows. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

variable {k n₀ n₁ : ℕ} {L ζ : ℝ} {e₀ : Fin n₀ → ℕ} {e₁ : Fin n₁ → ℕ}

private theorem classes_sum {n : ℕ} (f : Fin n → Chart k → ℂ)
    (hf : ∀ i, TheoremJSourceClasses k L (f i)) :
    TheoremJSourceClasses k L (fun z => ∑ i, f i z) := by
  have h (s : Finset (Fin n)) : TheoremJSourceClasses k L (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (TheoremJSourceClasses.zero (d := k) (L := L))
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih
  exact (h Finset.univ).congr fun z _ => (Finset.sum_apply _ _ _).symm

-- TheoremJInstancePieces:107–118 specialized to the radial map.
private theorem transfer_gain {e : ℕ} {f : Chart e → ℂ} (hf : CentredGain f) :
    CentredGain (radialTransfer e k f) := by
  have ht := theoremJ_tendsto_radialMap e k
  have hn := theoremJ_radialMap_fst_norm e k
  constructor
  · refine (hf.small.comp_tendsto ht).congr' (Eventually.of_forall fun z => rfl)
      (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, hn]
  · refine (hf.holder.comp_tendsto ht).congr' (Eventually.of_forall fun z => rfl)
      (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, hn]
    rfl

/-- Only the local change of a multiplier in the second variable matters. -/
private theorem gain_mul {f m : Chart k → ℂ} (hf : CentredGain f) (hm : ContinuousAt m 0)
    (hδ : (fun z => m z - m (z.1,0)) =O[𝓝 0] fun z => ‖z.2‖ ^ (1/2 : ℝ)) :
    CentredGain (fun z => m z * f z) := by
  have hb := hm.tendsto.isBigO_one ℝ
  refine ⟨by simpa using hb.mul_isLittleO hf.small, ?_⟩
  have h₁ : (fun z => m z * (f z - f (z.1,0))) =o[𝓝 0]
      fun z => ‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ) := by
    simpa using hb.mul_isLittleO hf.holder
  have h₂ := (theoremJ_centred_zero_isLittleO hf).mul_isBigO hδ
  refine (h₁.add h₂).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only
  ring

private theorem gain_y {f : Chart k → ℂ} (hf : CentredGain f)
    {m : Phys → ℂ} (hm : Continuous m)
    (hδ : (fun y => m y - m 0) =O[𝓝 0] fun y => ‖y‖ ^ (1 : ℝ)) :
    CentredGain (fun z => m z.2 * f z) := by
  refine gain_mul (m := fun z => m z.2) hf (hm.comp continuous_snd).continuousAt ?_
  have ht : Tendsto (fun z : Chart k => z.2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_snd.tendsto (0 : Chart k))
  exact (hδ.trans (theoremJ_ynorm_rpow_mono (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num))).comp_tendsto ht

private theorem coord_change (i : Fin 3) :
    (fun y : Phys => (y i : ℂ) - ((0 : Phys) i : ℂ)) =O[𝓝 0] fun y => ‖y‖ ^ (1 : ℝ) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
  simp only [PiLp.zero_apply, Complex.ofReal_zero, sub_zero, Complex.norm_real,
    Real.rpow_one, norm_norm, one_mul]
  exact PiLp.norm_apply_le y i

private theorem pair_change {E : Fin 3 → Phys → ℝ} {E₀ : Fin 3 → ℝ}
    {H : Fin 3 → Fin 3 → ℝ} {Q : Fin 3 → Phys → ℝ} (h : PairFieldExpansion E E₀ H Q)
    (i : Fin 3) :
    (fun y => (E i y : ℂ) - (E i 0 : ℂ)) =O[𝓝 0] fun y => ‖y‖ ^ (1 : ℝ) := by
  have ho := theoremJ_pairField_sub_isBigO h i
  have at0 : ((E i 0 - E₀ i : ℝ) : ℂ) = 0 := ho.eq_zero_imp.self_of_nhds (by simp)
  rw [Complex.ofReal_sub] at at0
  exact ho.congr_left fun y => by rw [Complex.ofReal_sub, sub_eq_zero.mp at0]

private theorem cusp_change {ψ : Phys → ℂ} {β : Fin 3 → ℂ} (h : CuspData ζ ψ β) :
    (fun y => ψ y - ψ 0) =O[𝓝 0] fun y => ‖y‖ ^ (1 : ℝ) := by
  have hd : (fun y : Phys => (1 - ζ / 2 * ‖y‖ : ℝ) • cornerParent_dipole β y)
      =O[𝓝 0] fun y => ‖y‖ ^ (1 : ℝ) := by
    have hc : Continuous fun y : Phys => ((1 - ζ / 2 * ‖y‖ : ℝ) : ℂ) := by fun_prop
    simpa [Complex.real_smul] using theoremJ_ynorm_rpow_mul (p := 0) (q := 1)
      (by norm_num) (theoremJ_isBigO_one_of_continuous hc) (theoremJ_dipole_isBigO β)
  have hm : (fun y : Phys => (ζ * ‖y‖ : ℝ) • ψ 0) =O[𝓝 0] fun y => ‖y‖ ^ (1 : ℝ) := by
    refine IsBigO.of_bound (‖ζ‖ * ‖ψ 0‖) (Eventually.of_forall fun y => ?_)
    rw [norm_smul, norm_mul, norm_norm, Real.rpow_one, norm_norm]
    exact le_of_eq (by ring)
  have reduce : ∀ {p : ℝ}, 1 ≤ p → (fun y : Phys => ‖y‖ ^ p) =O[𝓝 0] fun y => ‖y‖ ^ (1 : ℝ) :=
    fun hp => theoremJ_ynorm_rpow_mono (by norm_num) hp
  refine ((((h.rest.trans (reduce (by norm_num))).add
    ((h.dipole.trans (reduce (by norm_num))).add hd)).add
    (h.mean.trans (reduce (by norm_num)))).sub hm).congr_left fun y => ?_
  simp only [sub_smul, one_smul]
  abel

private def pref (k : ℕ) (Z : ℝ) (z : Chart k) : ℂ :=
  ((-(2*(k:ℝ)+3)⁻¹ * ‖z.1‖ ^ 2 * Real.exp (-(Z/((k:ℝ)+2)) * ‖z.1‖) : ℝ) : ℂ)

private theorem pref_cont (k : ℕ) (Z : ℝ) : Continuous (pref k Z) := by unfold pref; fun_prop

private theorem pref_gain (Z : ℝ) : CentredGain (pref k Z) := by
  let g := fun z : Chart k => ((-(2*(k:ℝ)+3)⁻¹ * Real.exp
    (-(Z/((k:ℝ)+2)) * ‖z.1‖) : ℝ) : ℂ)
  have hg : Continuous g := by unfold g; fun_prop
  have ht : Tendsto (fun z : Chart k => ‖z.1‖ ^ (1/2 : ℝ)) (𝓝 0) (𝓝 0) := by
    have hc := (continuous_fst.norm : Continuous fun z : Chart k => ‖z.1‖).rpow_const
      (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1/2))
    simpa [Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0)] using hc.tendsto 0
  have ho := ((isLittleO_one_iff ℝ).mpr ht).mul_isBigO
    (isBigO_refl (fun z : Chart k => ‖z.1‖ ^ (3/2 : ℝ)) (𝓝 0))
  have hs : (fun z : Chart k => ((‖z.1‖ ^ 2 : ℝ) : ℂ)) =o[𝓝 0]
      fun z => ‖z.1‖ ^ (3/2 : ℝ) := by
    apply IsLittleO.of_norm_left
    refine ho.norm_left.congr' (Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => by simp)
    simp only
    rw [Complex.norm_real, ← Real.rpow_add' (norm_nonneg _) (by norm_num),
      show (1/2 : ℝ) + 3/2 = 2 by norm_num, Real.rpow_two]
  constructor
  · refine (((hg.tendsto 0).isBigO_one ℝ).mul_isLittleO hs).congr'
      (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => by simp)
    unfold pref g
    push_cast
    ring
  · simp [pref]

-- The r² factor supplies the gain in the pure cusp part; the remainder
-- already has it. No bound on the pair field away from the origin is needed.
private theorem pref_cusp (Z : ℝ) {ψ : Phys → ℂ} {β : Fin 3 → ℂ}
    (h : CuspData ζ ψ β) {ρ : Chart k → ℂ} (hr : CentredGain ρ) :
    CentredGain (fun z => pref k Z z * (ψ z.2 + ρ z)) := by
  have h₁ := gain_y (pref_gain (k := k) Z) h.cont (cusp_change h)
  have h₂ := gain_mul (m := pref k Z) hr (pref_cont k Z).continuousAt
    (IsBigO.of_bound 0 (Eventually.of_forall fun z => by simp [pref]))
  constructor
  · exact (h₁.small.add h₂.small).congr_left fun z => by ring
  · refine (h₁.holder.add h₂.holder).congr_left fun z => ?_
    ring

private theorem classes_six (P : Pieces k e₀ e₁ ζ L) (Z : ℝ) :
    TheoremJSourceClasses k L (fun z => pref k Z z *
      ((∑ i : Fin 3, (P.E i z.2 : ℂ) * (P.ψ i z.2 + P.ρψ i z)) +
        ∑ i : Fin 3, (P.φ i z.2 + P.ρφ i z))) := by
  have hψ := classes_sum (L := L) (k := k) (fun i z => pref k Z z *
      ((P.E i z.2 : ℂ) * (P.ψ i z.2 + P.ρψ i z))) (fun i => by
    have hc : Continuous (fun y => (P.E i y : ℂ)) := Complex.continuous_ofReal.comp (P.pair.cont i)
    have gain := gain_y (pref_cusp Z (P.cuspψ i) (P.ρψ_gain i)) hc (pair_change P.pair i)
    have cont := (hc.comp continuous_snd).continuousOn.mul
      ((pref_cont k Z).continuousOn.mul
        (((P.cuspψ i).cont.comp continuous_snd).continuousOn.add (P.ρψ_cont i)))
    exact (TheoremJSourceClasses.self cont gain).congr fun z _ => mul_left_comm _ _ _)
  have hφ := classes_sum (L := L) (k := k) (fun i z => pref k Z z * (P.φ i z.2 + P.ρφ i z))
    (fun i => TheoremJSourceClasses.self
      ((pref_cont k Z).continuousOn.mul
        (((P.cuspφ i).cont.comp continuous_snd).continuousOn.add (P.ρφ_cont i)))
      (pref_cusp Z (P.cuspφ i) (P.ρφ_gain i)))
  exact (hψ.add hφ).congr fun z _ => by simp only [Pi.add_apply, mul_add, Finset.mul_sum]

private theorem classes_three (P : Pieces k e₀ e₁ ζ L)
    {u : Chart k → ℂ} (cu : ContinuousOn u (ball 0 L)) (gu : CentredGain u)
    (v : Fin 3 → Chart k → ℂ) (cv : ∀ b, ContinuousOn (v b) (ball 0 L))
    (gv : ∀ b, CentredGain (v b)) :
    TheoremJSourceClasses k L (fun z =>
      (∑ b : Fin 3, (z.2 b : ℂ) * v b z) +
      (∑ b : Fin 3, ∑ c : Fin 3, (z.2 b : ℂ) * (z.2 c : ℂ) * P.σ b c z) +
      P.w z.2 * u z + P.r₃ z) := by
  have coord (b : Fin 3) : Continuous (fun y : Phys => (y b : ℂ)) := by fun_prop
  have hv := classes_sum (k := k) (L := L) (fun b z => (z.2 b : ℂ) * v b z)
    (fun b => TheoremJSourceClasses.self
      (((coord b).comp continuous_snd).continuousOn.mul (cv b))
      (gain_y (gv b) (coord b) (coord_change b)))
  have hσ := classes_sum (k := k) (L := L) (fun b : Fin 3 => fun z =>
      ∑ c : Fin 3, (z.2 b : ℂ) * (z.2 c : ℂ) * P.σ b c z) (fun b =>
    classes_sum (k := k) (L := L) (fun c z => (z.2 b : ℂ) * (z.2 c : ℂ) * P.σ b c z) (fun c => by
      have gain := gain_y (gain_y (P.σ_gain b c) (coord c) (coord_change c))
        (coord b) (coord_change b)
      have cont := ((coord b).comp continuous_snd).continuousOn.mul
        (((coord c).comp continuous_snd).continuousOn.mul (P.σ_cont b c))
      exact (TheoremJSourceClasses.self cont gain).congr fun z _ => mul_assoc _ _ _))
  have hw : TheoremJSourceClasses k L (fun z => P.w z.2 * u z) := by
    have h0 : P.w 0 = 0 := by simpa using P.w_bound 0
    exact (TheoremJSourceClasses.classA (q := 0) le_rfl (Cc := P.Cw) P.w_cont
      (fun y => by simpa [h0] using P.w_bound y) cu gu).congr fun z _ => by simp
  have hr := TheoremJSourceClasses.classC (CC := |P.C₃| * L ^ 2) P.r₃_cont (by
    intro z hz
    have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)
    refine (P.r₃_bound z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      _ ≤ |P.C₃| * ‖z.2‖ ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |P.C₃| * ‖z.2‖ ^ 2 * ‖z.2‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hy.le 2) (abs_nonneg _)) (norm_nonneg _))
  exact ((hv.add hσ).add hw).add hr

/-- The six physical rows already supply the source-class clause of Prescribed. -/
theorem Pieces.source_classes (P : Pieces k e₀ e₁ ζ L) (Z : ℝ) (hL : 0 < L) {θ : ℕ → ℕ}
    (mono : StrictMono θ) {r : Row k L} {aΞ : Chart k → ℂ}
    (main : r.Limit θ aΞ)
    (s : ∀ t, Row (degree k e₀ e₁ t) L) {a : Limits k e₀ e₁}
    (conv : ∀ t, (s t).Limit θ (a t)) :
    TheoremJSourceClasses k L (P.source Z aΞ a) := by
  have cg (t) := ((conv t).scalar hL mono).gain
  have cc (t) := (conv t).cont.mono ball_subset_closedBall
  have gu := (main.scalar hL mono).gain
  have cu := main.cont.mono ball_subset_closedBall
  have h₁ := (TheoremJSourceClasses.self cu gu).smul P.C
  have h₂ := (TheoremJSourceClasses.self (cc (.inl ())) (cg (.inl ()))).neg
  have h₃ := (classes_three P cu gu (fun b => a (.inr (.inl b)))
    (fun b => cc (.inr (.inl b))) (fun b => cg (.inr (.inl b)))).neg
  have ha := classes_sum (k := k) (L := L) (fun i z => P.c₀ i *
    radialTransfer (e₀ i) k (a (.inr (.inr (.inl i)))) z) (fun i =>
      (TheoremJSourceClasses.self
        (theoremJ_radialTransfer_continuousOn (k := k) (cc (.inr (.inr (.inl i)))))
        (transfer_gain (cg (.inr (.inr (.inl i)))))).smul (P.c₀ i))
  have hb := classes_sum (k := k) (L := L) (fun i z => P.p₁ i z.2 *
    radialTransfer (e₁ i) k (a (.inr (.inr (.inr i)))) z) (fun i =>
      (TheoremJSourceClasses.classA (q := 0) le_rfl (P.p₁_cont i) (P.p₁_lip i)
        (theoremJ_radialTransfer_continuousOn (k := k) (cc (.inr (.inr (.inr i)))))
        (transfer_gain (cg (.inr (.inr (.inr i)))))).congr fun z _ => by
          simp only [Real.rpow_zero, Complex.ofReal_one, one_mul] <;> rfl)
  have hc := classes_sum (k := k) (L := L)
    (fun i z => (‖z.1‖ ^ P.q₂ i : ℝ) * P.h₂ i z) (fun i =>
      (TheoremJSourceClasses.classA (le_trans (by norm_num : (0 : ℝ) ≤ 2) (P.q₂_ge i))
        (c := fun _ => 1) (Cc := 0) continuous_const (fun _ => by simp)
        (P.h₂_cont i) (P.h₂_gain i)).congr fun z _ => by simp)
  have h₄ := (ha.add hb).add hc
  have h₅ := TheoremJSourceClasses.classB (q := 4 - P.ε)
    (by linarith [P.ε_lt]) P.f₅_cont P.f₅_bound
  exact ((((h₁.add h₂).add h₃).add h₄).add h₅).add (classes_six P Z)

end ThermalCrystals.Ground.JOrigin
