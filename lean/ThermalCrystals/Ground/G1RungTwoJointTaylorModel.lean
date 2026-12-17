import ThermalCrystals.Ground.G1RungTwoJointTaylorModelStatements
import ThermalCrystals.Ground.G1EmptyReceiverDilation
import ThermalCrystals.Ground.G1PositiveReceiverDilation
import ThermalCrystals.Ground.TwoHoleRegularMultiplier

/-! # Joint compact representation of the actual Taylor-subtracted bands -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground
open private g1_dirWord_contDiffOn from ThermalCrystals.Ground.G1ReceiverRayRow
open private g1_pairRemainder_polar_eq_cartesian from ThermalCrystals.Ground.G1PositiveReceiverDilation
open private g1CompactRemainder g1_compactRemainder_smooth g1_compactRemainder_ray_eval
  from ThermalCrystals.Ground.G1EmptyReceiverDilation
open private oneTag_model from ThermalCrystals.Ground.TwoHoleRegularMultiplier

/-- A variable directional word remains jointly smooth in the direction and
the evaluation point. Only the second variable is differentiated. -/
private theorem g1_repeated_word_joint_smooth {V : Set Phys} (hV : IsOpen V)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F V) (w : List Phys) : ∀ j,
    ContDiffOn ℝ ∞ (fun z : Phys × Phys => g1DirectionalWord
      (List.replicate j z.1 ++ w) F z.2) ((univ : Set Phys) ×ˢ V) := by
  let U := (univ : Set Phys) ×ˢ V
  have hU : IsOpen U := isOpen_univ.prod hV
  intro j
  induction j with
  | zero =>
      have hs : ContDiffOn ℝ ∞ (Prod.snd : Phys × Phys → Phys) U := contDiffOn_snd
      have hm : MapsTo (Prod.snd : Phys × Phys → Phys) U V := by
        intro z hz
        change z.1 ∈ (univ : Set Phys) ∧ z.2 ∈ V at hz
        exact hz.2
      simp only [List.replicate_zero, List.nil_append]
      change ContDiffOn ℝ ∞ (g1DirectionalWord w F ∘ (Prod.snd : Phys × Phys → Phys)) U
      exact (g1_dirWord_contDiffOn hV hF w).comp hs hm
  | succ j ih =>
      let f (z : Phys × Phys) := g1DirectionalWord (List.replicate j z.1 ++ w) F z.2
      have hD : ContDiffOn ℝ ∞ (fun z : Phys × Phys => fderiv ℝ f z (0,z.1)) U :=
        (ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
          (contDiff_const.prodMk contDiff_fst).contDiffOn
      refine hD.congr ?_
      intro z hz
      have ha : DifferentiableAt ℝ f z :=
        (ih.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have hd := ha.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
      simp only [List.replicate_succ, List.cons_append, g1DirectionalWord]
      change fderiv ℝ (fun b : Phys => f (z.1,b)) z.2 z.1 = fderiv ℝ f z (0,z.1)
      have he : (fun b : Phys => f (z.1,b)) = f ∘ (fun b : Phys => (z.1,b)) := rfl
      rw [he, hd.fderiv] <;> rfl

private theorem g1_pair_cartesian_joint_smooth {X Y V : Set Phys} (hV : IsOpen V)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F V) (b : Phys) (m : ℕ) (w : List Phys)
    (hy : ∀ y ∈ Y, b+y ∈ V) (hxy : ∀ x ∈ X, ∀ y ∈ Y, b+y-x ∈ V) :
    ContDiffOn ℝ ∞ (fun z : Phys × Phys =>
      g1PairReceiverRemainderWord F m 1 (-z.1) w (b+z.2)) (X ×ˢ Y) := by
  have h := g1_dirWord_contDiffOn hV hF w
  have hb : ContDiffOn ℝ ∞ (fun z : Phys × Phys => b+z.2) (X ×ˢ Y) :=
    contDiffOn_const.add contDiffOn_snd
  have hbase : ContDiffOn ℝ ∞ (fun z : Phys × Phys =>
      g1DirectionalWord w F (b+z.2-z.1) - g1DirectionalWord w F (b+z.2)) (X ×ˢ Y) :=
    (h.comp (hb.sub contDiffOn_fst) (fun z hz => hxy z.1 hz.1 z.2 hz.2)).sub
      (h.comp hb (fun z hz => hy z.2 hz.2))
  have hterm (j : ℕ) : ContDiffOn ℝ ∞ (fun z : Phys × Phys =>
      g1DirectionalWord (List.replicate j (-z.1) ++ w) F (b+z.2)) (X ×ˢ Y) :=
    (g1_repeated_word_joint_smooth hV hF w j).comp
      (contDiffOn_fst.neg.prodMk hb) (fun z hz => ⟨mem_univ _,hy z.2 hz.2⟩)
  simp only [g1PairReceiverRemainderWord,one_smul,← sub_eq_add_neg]
  refine hbase.sub (ContDiffOn.sum fun j _ => ?_)
  by_cases hj : j = 0
  · simp [hj,contDiffOn_const]
  · simpa only [hj,ite_false] using
      (contDiffOn_const.mul (hterm j) : ContDiffOn ℝ ∞ (fun z : Phys × Phys =>
        ((1:ℝ)^j / j.factorial) * g1DirectionalWord (List.replicate j (-z.1) ++ w) F (b+z.2)) (X ×ˢ Y))

namespace GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

theorem g1_rungTwo_joint_taylor_model_holds : E.g1_rungTwo_joint_taylor_model_statement := by
  classical
  intro g η c R Z ζ o δ m w t ht hinj c₀ c₁ a₀ D X hc hn Y V hV hL hy hxy A a b
  obtain ⟨F,hF,eF⟩ := oneTag_model M l hl E.cell.green_eq g c₀ c₁ c₀ a₀ ht hinj hc hn
  let L := (S).lift g.value
  let P (z : Phys × Phys) := g1PairReceiverRemainderWord L m 1 (-z.1) w (R-c+z.2)
  let G (z : Phys × Phys) : C(D,ℝ) := (if w = [] then g1CompactRemainder m F z.1 else 0) + P z • 1
  have hX : IsOpen X := isOpen_ball
  have h₀ : (0 : Phys) ∈ X := by
    change (0 : Phys) ∈ ball (0 : Phys) (t / 4)
    exact mem_ball_self (div_pos ht (by norm_num))
  have hP : ContDiffOn ℝ ∞ P (X ×ˢ Y) :=
    g1_pair_cartesian_joint_smooth hV hL (R-c) m w hy hxy
  have hFj : ContDiffOn ℝ ∞ (fun z : Phys × Phys =>
      if w = [] then g1CompactRemainder m F z.1 else (0 : C(D,ℝ))) (X ×ˢ Y) := by
    by_cases hw : w = []
    · have hs : ContDiffOn ℝ ∞ (Prod.fst : Phys × Phys → Phys) (X ×ˢ Y) := contDiffOn_fst
      have hm : MapsTo (Prod.fst : Phys × Phys → Phys) (X ×ˢ Y) X := by
        intro z hz
        change z.1 ∈ X ∧ z.2 ∈ Y at hz
        exact hz.1
      simp only [if_pos hw]
      change ContDiffOn ℝ ∞ (g1CompactRemainder m F ∘ (Prod.fst : Phys × Phys → Phys)) (X ×ˢ Y)
      exact (g1_compactRemainder_smooth hF m).comp hs hm
    · simp only [if_neg hw]; exact contDiffOn_const
  refine ⟨G,hFj.add (hP.smul contDiffOn_const),?_,?_⟩
  · intro z hz p hp
    let q : D := ⟨p.2.2.2,hp⟩
    let r := ‖z.1‖
    let u := r⁻¹ • z.1
    let N (x : Phys) := twoHoleOneTagIncrement M l hl g c₀ x q.val
    have hru : r • u = z.1 := by
      by_cases hx : z.1 = 0
      · simp [u,r,hx]
      · simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul, r]
    have hnear : ∀ᶠ s : ℝ in 𝓝 0, s • u ∈ X := by
      have hcont : Continuous (fun s : ℝ => s • u) := continuous_id.smul continuous_const
      exact hcont.continuousAt.eventually_mem (hX.mem_nhds (by simpa only [zero_smul] using h₀))
    have he : (fun s : ℝ => F (s • u) q) =ᶠ[𝓝 0] fun s => N (s • u) :=
      hnear.mono fun s hs => eF _ (mem_ball_zero_iff.mp hs) q
    have hT : g1RayTaylor m (fun s => F (s • u) q) r = g1RayTaylor m (fun s => N (s • u)) r := by
      unfold g1RayTaylor
      exact Finset.sum_congr rfl (fun j _ => by rw [he.iteratedDeriv_eq j])
    have hR : g1CompactRemainder m F z.1 q = N z.1 - g1RayTaylor m (fun s => N (s • u)) r := by
      have hh := g1_compactRemainder_ray_eval hX h₀ hF q m r u
      rw [hru, hT, eF _ (mem_ball_zero_iff.mp hz.1)] at hh
      exact hh
    have hPair : g1PairReceiverRemainderWord L m r (-u) w (R-c+z.2) = P z :=
      g1_pairRemainder_polar_eq_cartesian hV hL m w _ (hy z.2 hz.2) z.1
    change E.g1NormalizedReceiverRayRow g η c R Z ζ o δ 2 m r u w z.2 p = a p * G z q
    calc
      _ = a p * ((if w = [] then N (r • u) - g1RayTaylor m (fun s : ℝ => N (s • u)) r
          else 0) + P z) := by
        change a p * A.indicator (fun _ =>
          (if w = [] then N (r • u) - g1RayTaylor m (fun s : ℝ => N (s • u)) r else 0) +
            g1PairReceiverRemainderWord L m r (-u) w (R-c+z.2)) p = _
        rw [indicator_of_mem hp, hPair]
      _ = _ := by
        by_cases hw : w = []
        · simp only [G, if_pos hw, hru, hR, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            ContinuousMap.one_apply, smul_eq_mul, mul_one]
        · simp only [G, if_neg hw, ContinuousMap.add_apply, ContinuousMap.zero_apply,
            ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  · intro z p hp
    change a p * A.indicator _ p = 0
    rw [indicator_of_notMem hp, mul_zero]

end GroundCell
end ThermalCrystals.Ground
