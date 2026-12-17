import ThermalCrystals.QuotientRegularityScale
import ThermalCrystals.Uniqueness.ZoneDensity
import Mathlib.Topology.MetricSpace.Holder

/-! Iteration and representative recovery from essential oscillation reduction
at the characteristic radius. All physical measures are ordinary volume. -/
open MeasureTheory Filter Set Metric Topology TopologicalSpace
noncomputable section
namespace ThermalCrystals.Interior

/-- A closed interval containing a raw real lift almost everywhere on a ball. -/
def BallInterval (f : Phys → ℝ) (c : Phys) (r l w : ℝ) : Prop :=
  ∀ᵐ x ∂volume, x ∈ ball c r → l ≤ f x ∧ f x ≤ l+w

/-- Single-scale reduction, allowing the quadratic forcing from the
rescaled eigenvalue. It does not require pointwise values of a representative. -/
def BallOscillationReduction (f : Phys → ℝ) (R θ q F : ℝ) : Prop :=
  ∀ c r, 0 < r → r ≤ R → ∀ l w, 0 ≤ w → BallInterval f c r l w →
    ∃ l', BallInterval f c (θ*r) l' (q*w+F*(r/R)^2)

private lemma iterated_interval {f : Phys → ℝ} {R θ q F A α : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ1 : θ < 1)
    (ha2 : α ≤ 2) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hgap : q < θ^α) (hb : ∀ᵐ x ∂volume, |f x| ≤ A)
    (hr : BallOscillationReduction f R θ q F) :
    let D := 2*A+F/(θ^α-q)
    ∀ c (n : ℕ), ∃ l, BallInterval f c (R*θ^n) l (D*(θ^n)^α) := by
  let D := 2*A+F/(θ^α-q)
  have hg : 0 < θ^α-q := sub_pos.mpr hgap
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hinit : 2*A ≤ D := by dsimp [D]; linarith [div_nonneg hF hg.le]
  have hstep : q*D+F ≤ D*θ^α := by
    have hd : F/(θ^α-q) ≤ D := by dsimp [D]; linarith
    have h := (div_le_iff₀ hg).mp hd
    linarith only [h]
  dsimp only
  intro c n
  induction n with
  | zero =>
    refine ⟨-A,?_⟩
    filter_upwards [hb] with x hx
    intro _
    change -A ≤ f x ∧ f x ≤ -A + D * (θ ^ (0:ℕ))^α
    simp only [pow_zero,Real.one_rpow,mul_one]
    exact ⟨(abs_le.mp hx).1,by linarith [(abs_le.mp hx).2]⟩
  | succ n ih =>
    obtain ⟨l,hl⟩ := ih
    have hrn : 0 < θ^n := pow_pos hθ _
    have hr1 : θ^n ≤ 1 := pow_le_one₀ hθ.le hθ1.le
    have hpow : (θ^n)^2 ≤ (θ^n)^α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hrn hr1 ha2
    obtain ⟨l',h'⟩ := hr c _ (mul_pos hR hrn) (by nlinarith [mul_le_mul_of_nonneg_left hr1 hR.le])
      l (D*(θ^n)^α) (by positivity) hl
    have hrad : R*θ^(n+1) = θ*(R*θ^n) := by rw [pow_succ]; ring
    have hw : q*(D*(θ^n)^α)+F*(R*θ^n/R)^2 ≤ D*(θ^(n+1))^α := by
      rw [mul_div_cancel_left₀ _ hR.ne',pow_succ θ n,Real.mul_rpow hrn.le hθ.le]
      nlinarith only [mul_le_mul_of_nonneg_left hpow hF,mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hrn.le α)]
    refine ⟨l',?_⟩
    filter_upwards [h'] with x hx
    intro hmem
    obtain ⟨h₁,h₂⟩ := hx (hrad ▸ hmem)
    exact ⟨h₁,le_trans h₂ (add_le_add (le_refl l') hw)⟩

private theorem uniform_of_holder {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) {C α : ℝ} (ha : 0 < α) (h : ∀ x y, dist (f x) (f y) ≤ C*dist x y^α) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have ht : ContinuousAt (fun t : ℝ => C*t^α) 0 :=
    (continuous_const.mul (Real.continuous_rpow_const ha.le)).continuousAt
  have he : ∀ᶠ t : ℝ in 𝓝 0, C*t^α < ε := ht.eventually_lt_const (by simpa [Real.zero_rpow ha.ne'] using hε)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨δ,hδ,fun x y hxy => (h x y).trans_lt (hb (by simpa [Real.dist_eq,abs_of_nonneg dist_nonneg] using hxy))⟩

/-- Essential interval decay on countably many dense centers yields a single
continuous representative and a global quantitative Hölder bound. -/
theorem holder_rep_of_intervals {f : Phys → ℝ} {R θ A D α : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ1 : θ < 1) (ha : 0 < α)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hb : ∀ᵐ x ∂volume, |f x| ≤ A)
    (hI : ∀ c (n : ℕ), ∃ l, BallInterval f c (R*θ^n) l (D*(θ^n)^α)) :
    let K := (D+2*A)*(2/(θ*R))^α
    ∃ u : Phys → ℝ, f =ᵐ[volume] u ∧ Continuous u ∧ (∀ x, |u x| ≤ A) ∧
      ∀ x y, |u x-u y| ≤ K*dist x y^α := by
  classical
  let c := denseSeq Phys
  choose l hl using fun (j n : ℕ) => hI (c j) n
  let S := {x | |f x| ≤ A ∧ ∀ j n, x ∈ ball (c j) (R*θ^n) →
    l j n ≤ f x ∧ f x ≤ l j n+D*(θ^n)^α}
  have hS : ∀ᵐ x ∂volume, x ∈ S := hb.and (ae_all_iff.mpr fun j => ae_all_iff.mpr (hl j))
  let C := (D+2*A)*(2/(θ*R))^α
  have hC : 0 ≤ D+2*A := by positivity
  have hg (x y : S) : dist (f x) (f y) ≤ C*dist x y^α := by
    let t := dist (x:Phys) (y:Phys)
    have ht : 0 ≤ t := dist_nonneg
    have hrewrite : C*dist x y^α = (D+2*A)*(2*t/(θ*R))^α := by
      change C*t^α = _
      dsimp only [C]; rw [mul_assoc,← Real.mul_rpow (by positivity) ht]; ring_nf
    rw [hrewrite,Real.dist_eq]
    by_cases hz : t = 0
    · have hxy : (x:Phys) = y := dist_eq_zero.mp hz
      rw [hxy,sub_self,abs_zero]
      positivity
    by_cases hn : 2*t/R ≤ 1
    · obtain ⟨n,hnlow,hnup⟩ := exists_nat_pow_near_of_lt_one (div_pos (by positivity : 0 < 2*t) hR) hn hθ hθ1
      have hnrad : 2*t ≤ R*θ^n := by simpa only [mul_comm R] using (div_le_iff₀ hR).mp hnup
      have hrad : 0 < R*θ^n := mul_pos hR (pow_pos hθ _)
      obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Phys) (x:Phys) (R*θ^n/2) (by positivity)
      have hx : (x:Phys) ∈ ball (c j) (R*θ^n) := by
        change dist (x:Phys) (c j) < R*θ^n; dsimp [c]; linarith
      have hy : (y:Phys) ∈ ball (c j) (R*θ^n) := by
        change dist (y:Phys) (c j) < R*θ^n
        have h := dist_triangle (y:Phys) (x:Phys) (c j)
        rw [dist_comm (y:Phys) (x:Phys)] at h
        change _ ≤ t+dist (x:Phys) (denseSeq Phys j) at h
        linarith
      have hxy : |f x-f y| ≤ D*(θ^n)^α := by
        have h₁ := x.property.2 j n hx
        have h₂ := y.property.2 j n hy
        exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
      apply hxy.trans
      apply mul_le_mul (by linarith) _ (Real.rpow_nonneg (pow_pos hθ _).le _) hC
      apply Real.rpow_le_rpow (pow_pos hθ _).le _ ha.le
      rw [le_div_iff₀ (mul_pos hθ hR)]
      have h' := (lt_div_iff₀ hR).mp hnlow
      rw [pow_succ] at h'; linarith only [h']
    · have hdist : 1 ≤ 2*t/(θ*R) := (le_div_iff₀ (mul_pos hθ hR)).mpr (by
        have h := (lt_div_iff₀ hR).mp (lt_of_not_ge hn)
        nlinarith only [h,mul_le_mul_of_nonneg_right hθ1.le hR.le])
      have hxy := abs_sub (f x) (f y)
      have hbound : |f x-f y| ≤ D+2*A := by linarith [x.property.1,y.property.1]
      exact hbound.trans (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hdist ha.le) hC)
  have hd : Dense S := volume.dense_of_ae hS
  let F (x : S) := f x
  have huc := uniform_of_holder F ha hg
  let u := hd.extend F
  have hu : Continuous u := (hd.uniformContinuous_extend huc).continuous
  have hfix (x : S) : u x = f x := hd.extend_of_ind huc x
  refine ⟨u,hS.mono (fun x hx => (hfix ⟨x,hx⟩).symm),hu,?_,?_⟩
  · intro x
    exact hd.denseRange_val.induction_on x (isClosed_le hu.abs continuous_const)
      (fun z => (hfix z).symm ▸ z.property.1)
  · intro x y
    apply hd.denseRange_val.induction_on₂ (p := fun x y => |u x-u y| ≤ C*dist x y^α) _ _ x y
    · exact isClosed_le ((hu.comp continuous_fst).sub (hu.comp continuous_snd)).abs
        (continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (continuous_fst.dist continuous_snd)))
    · intro z w
      rw [hfix,hfix]; exact hg z w

/-- Quantitative representative for one real component, with both the forcing
and the geometric iteration visible in the constant. -/
theorem real_holder_of_reduction {f : Phys → ℝ} {R θ q A F α : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ1 : θ < 1) (hq : 0 ≤ q)
    (ha : 0 < α) (ha2 : α ≤ 2) (hF : 0 ≤ F) (hA : 0 ≤ A) (hgap : q < θ^α)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ A) (hr : BallOscillationReduction f R θ q F) :
    ∃ u : Phys → ℝ, f =ᵐ[volume] u ∧ Continuous u ∧ (∀ x, |u x| ≤ A) ∧
      ∀ x y, |u x-u y| ≤ ((2*A+F/(θ^α-q))+2*A)*(2/(θ*R))^α*dist x y^α := by
  have hg : 0 < θ^α-q := sub_pos.mpr hgap
  exact holder_rep_of_intervals hR hθ hθ1 ha hA (by positivity) hb
    (iterated_interval hR hθ hθ1 ha2 hF hA hgap hb hr)

end ThermalCrystals.Interior
