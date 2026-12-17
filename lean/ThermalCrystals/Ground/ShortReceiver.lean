import ThermalCrystals.Ground.ShortReceiverIntegral
import ThermalCrystals.Ground.ShortReceiverTaylor
import ThermalCrystals.Ground.ShortReceiverMask

/-! Expand the same physical increment on the support of either retained test. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport GateKinetic JOrigin

private theorem tested_eq {S : Lattice} {n : ℕ} {x v : ColumnSpace' S n}
    {f g : ColumnIndex' n → ℝ}
    (agree : ∀ᵐ p ∂columnMeasure' S n, x p ≠ 0 → f p = g p) :
    testedSymbol x v f = testedSymbol x v g := by
  unfold testedSymbol
  apply integral_congr_ae
  filter_upwards [agree] with p hp
  by_cases h : x p = 0
  · simp [h]
  rw [hp h]

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

section
variable (green : T.TestGreen) (j : ℕ) (x : T.TestColumn j) (b : Fin (2*T.q+1)) (z : Chart T.q)

def receiverSymbol (y : Phys) (p : ColumnIndex' N(j)) : ℝ :=
  twoHoleOneTagIncrement M (T.seq.size j) (T.seq.size_pos j)
    (green j) (cellPoint S(j) R) y p.2.2.2

def receiverGradient (i : Fin 3) (p : ColumnIndex' N(j)) : ℝ :=
  fderiv ℝ (fun y => T.receiverSymbol green j y p) 0 (EuclideanSpace.single i 1)

def receiverHalf (i k : Fin 3) (p : ColumnIndex' N(j)) : ℝ :=
  (1/2 : ℝ) * hessMult (T.receiverSymbol green j) i k p

def receiverRead (f : ColumnIndex' N(j) → ℝ) : ℂ :=
  testedSymbol x ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2) f

def receiverIntegral : ℂ := T.receiverRead j x b z (T.receiverSymbol green j z.2)
def linearRead (i : Fin 3) : ℂ := T.receiverRead j x b z (T.receiverGradient green j i)
def quadRead (i k : Fin 3) : ℂ := T.receiverRead j x b z (T.receiverHalf green j i k)

def cubicRead : ℂ :=
  T.receiverRead j x b z fun p => T.receiverSymbol green j z.2 p -
    ((∑ i, z.2 i * T.receiverGradient green j i p) +
      ∑ i, ∑ k, z.2 i * z.2 k * T.receiverHalf green j i k p)
end

theorem receiver_expansion (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ →
    ∃ a > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
    ∀ {η : NeutralSmear} {t r : ℝ}, GreenSmear t η.profile → t ≤ t₀ → 0 < r → r ≤ r₀ →
    ∀ K : ℝ, ∃ B ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ {green : T.TestGreen} {C U : ℝ}
      {ξ υ : T.TestColumn j}, T.sourcePair green η r s C K U j ξ υ →
    ∀ x : T.TestColumn j, x = ξ ∨ x = υ →
    ∀ (b : Fin (2*T.q+1)) (z : Chart T.q), ‖z.2‖ < a →
      let E := T.seq.ensemble j
      let v := E.twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2
      let V := E.twoHolePhysicalSmoothMask c R (2*s) v
      T.receiverIntegral green j x b z =
        (∑ i, (z.2 i:ℂ) * T.linearRead green j x b z i) +
        (∑ i, ∑ k, (z.2 i:ℂ) * (z.2 k:ℂ) * T.quadRead green j x b z i k) +
        T.cubicRead green j x b z ∧
      ‖T.receiverIntegral green j x b z‖ ≤ B * ‖z.2‖ * U * ‖V‖ ∧
      ‖T.cubicRead green j x b z‖ ≤ B * ‖z.2‖^3 * U * ‖V‖ := by
  obtain ⟨s₀,hs₀,tag⟩ := mult M c T.p T.r T.r T.pair 0 2
  refine ⟨s₀,hs₀,?_⟩
  intro s hs small
  obtain ⟨a,ha,t₀,ht₀,r₀,hr₀,atScale⟩ := tag s hs small
  refine ⟨a,ha,t₀,ht₀,r₀,hr₀,?_⟩
  intro η t r hη ht hr cut K
  obtain ⟨J,B,hB,spec⟩ := atScale η hη ht r hr cut (3*K)
  refine ⟨B,hB,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop J] with j hj
  intro green C U ξ υ pair x hx b z hy
  let E := T.seq.ensemble j
  let X := cellPoint S(j) c
  let Y := cellPoint S(j) R
  let good : ColumnIndex' N(j) → Prop := fun p =>
    twoHoleSymbol X Y (16*s/(T.seq.size j:ℝ)) N(j) p = 1 ∧
    E.twoHoleCountSymbol c R p ≤ 3*K ∧
    E.twoHoleFieldSymbol η c R (centreCharge M c) (M.charge T.p.1) r p ≤ 3*K
  have test : T.axisTest s U j x := hx.elim (fun e => e.symm ▸ pair.1.1)
    (fun e => e.symm ▸ pair.1.2.1)
  have supp : ∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → good p := by
    filter_upwards [pair.2] with p hp nz
    rcases hx with rfl|rfl
    · exact hp (Or.inl nz)
    · exact hp (Or.inr nz)
  obtain ⟨smooth,_,gate⟩ := spec _ hj (T.seq.size_pos j) E (green j)
  choose γ D bound perm grad deriv using gate
  let u := T.receiverSymbol green j
  let g := fun (i : Fin 3) (p : ColumnIndex' N(j)) => B * γ i p.2.2.2
  let H := T.receiverHalf green j
  let v := E.twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2
  let V := E.twoHolePhysicalSmoothMask c R (2*s) v
  have mem : z.2 ∈ ball (0 : Phys) a := mem_ball_zero_iff.mpr hy
  have hn : M.q * T.seq.size j ^ 3 = N(j)+2 := (Nat.sub_add_cancel (T.two j)).symm
  have mu : ∀ y, Measurable (u y) := fun y =>
    (E.measurable_oneTagIncrement hn (green j) X Y y).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have mg (i) : Measurable (g i) := measurable_const.mul
    ((γ i).continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have mH (i k) : Measurable (H i k) := measurable_const.mul (measurable_hessMult mu i k)
  have zero (p) : u 0 p = 0 := twoHoleOneTagIncrement_zero _ _ _ _ _ _
  have eq (p) (hp : good p) (i) : T.receiverGradient green j i p = g i p := deriv i p hp
  have bu : ∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → |u z.2 p| ≤ B * ‖z.2‖ := by
    filter_upwards [supp] with p hp nz
    have h := smooth p (hp nz)
    exact receiver_le (u := fun y => u y p) (zero p) h.2.1 (fun d _ => h.2.2.2 d) mem
  have bg (i) : ∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → |g i p| ≤ B := by
    filter_upwards with p _
    simp only [g,abs_mul,abs_of_nonneg hB]
    exact mul_le_of_le_one_right hB (bound i _)
  have bH (i k) : ∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → |H i k p| ≤ B := by
    filter_upwards [supp] with p hp nz
    have h := smooth p (hp nz)
    have hess := abs_hessMult_le (u := u) (p := p) ha h.2.1 (h.2.2.2 3 le_rfl)
      (zero p) (h.2.2.2 2 (by decide) 0 (mem_ball_self ha)) i k
    change |(1/2:ℝ) * hessMult u i k p| ≤ B
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [hess,hB]
  let rem := fun p => u z.2 p - ((∑ i, z.2 i * g i p) +
    ∑ i, ∑ k, z.2 i * z.2 k * H i k p)
  have rem_eq : T.cubicRead green j x b z = testedSymbol x v rem := by
    apply tested_eq
    filter_upwards [supp] with p hp nz
    simp only [rem,eq p (hp nz),u,H]
  have grad_eq (i) : T.linearRead green j x b z i = testedSymbol x v (g i) :=
    tested_eq (supp.mono fun p hp nz => eq p (hp nz) i)
  have cap {f : ColumnIndex' N(j) → ℝ} {A : ℝ} (mf : Measurable f) (hA : 0 ≤ A)
      (bf : ∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → |f p| ≤ A) :
      ‖testedSymbol x v f‖ ≤ A * U * ‖V‖ := by
    rw [← T.tested_mask test v f]
    exact (norm_testedSymbol_le V mf hA bf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left test.1 hA) (norm_nonneg _))
  refine ⟨?_,cap (mu z.2) (by positivity) bu,?_⟩
  · simp only [grad_eq,rem_eq]
    exact testedSymbol_quadratic (ξ := x) (v := v) (u := u z.2) (g := g) (H := H) z.2
      (testedSymbol_integrable v (mu _) (by positivity) bu)
      (fun i => testedSymbol_integrable v (mg i) hB (bg i))
      (fun i k => testedSymbol_integrable v (mH i k) hB (bH i k))
  rw [rem_eq]
  have mr : Measurable rem := by
    unfold rem
    fun_prop
  refine cap mr (by positivity) ?_
  filter_upwards [supp] with p hp nz
  have h := smooth p (hp nz)
  have est := taylor_two_rem (u := u) (p := p) ha h.2.1 (h.2.2.2 3 le_rfl) (zero p) mem
  have scale : (1/2:ℝ) * ∑ i, ∑ k, z.2 i * z.2 k * hessMult u i k p =
      ∑ i, ∑ k, z.2 i * z.2 k * H i k p := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    change _ = z.2 i * z.2 k * ((1/2:ℝ) * hessMult u i k p)
    ring
  rw [sub_sub,scale] at est
  change |u z.2 p - ((∑ i, z.2 i * T.receiverGradient green j i p) +
    ∑ i, ∑ k, z.2 i * z.2 k * H i k p)| ≤ _ at est
  simp only [eq p (hp nz)] at est
  exact est

end ThermalCrystals.Ground.CFinalGDRetained
