import ThermalCrystals.ContinuumTargetContinuation

/-! Joining the free-gas scaling leg to the exact-target leg. The
reciprocal cutoff used to define the globally continuous map need agree
with the actual forward reciprocal only on the radius where it is tested. -/

open Set Filter Topology
noncomputable section
namespace ThermalCrystals.ContinuumTarget

private def clamp (x : ℝ) := max 0 (min 1 x)
private theorem clamp_mem (x : ℝ) : clamp x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
private theorem clamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
private theorem clamp_zero {x : ℝ} (h : x ≤ 0) : clamp x = 0 := max_eq_left ((min_le_right _ _).trans h)
private theorem clamp_one {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by simp [clamp,min_eq_left h]

/-- Continuation with estimates confined to the trial ball on which the
physical forward density is known to have a common positive floor. -/
theorem hilbert_endpoint_on_ball {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H : ℝ × Y → Y) (hc : Continuous H) (start : ∀ x, H (0,x) = 0) {R : ℝ} (hR : 0 ≤ R)
    (apriori : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ R+1 → H (t,x) = x → ‖x‖ ≤ R)
    {K : Set Y} (hK : IsCompact K) (hk0 : (0:Y) ∈ K)
    (range : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ R+1 → H (t,x) ∈ K) : ∃ x, ‖x‖ ≤ R ∧ H (1,x) = x := by
  let p (x : Y) := clamp (R+1-‖x‖)
  let G (z : ℝ × Y) := H (z.1 * p z.2,z.2)
  have pc : Continuous p := clamp_cont.comp (continuous_const.sub continuous_norm)
  have gc : Continuous G := hc.comp ((continuous_fst.mul (pc.comp continuous_snd)).prodMk continuous_snd)
  have tIn {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : Y) : t*p x ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1 (clamp_mem _).1,(mul_le_mul ht.2 (clamp_mem _).2 (clamp_mem _).1 zero_le_one).trans_eq (one_mul _)⟩
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : Y) (eqn : G (t,x) = x) : ‖x‖ ≤ R := by
    by_cases hx : ‖x‖ ≤ R+1
    · exact apriori _ (tIn ht x) x hx eqn
    · have hp : p x = 0 := clamp_zero (by linarith only [lt_of_not_ge hx])
      change H (t*p x,x) = x at eqn
      rw [hp,mul_zero,start] at eqn
      simpa only [←eqn,norm_zero] using hR
  obtain ⟨x,hx⟩ := hilbert_homotopy_endpoint G gc (fun x => by simp [G,start]) R bound K hK hk0
    (fun t ht x h => range _ (tIn ht x) x h)
  have b := bound 1 ⟨zero_le_one,le_rfl⟩ x hx
  have px : p x = 1 := clamp_one (by linarith only [b])
  exact ⟨x,b,by simpa only [G,px,mul_one] using hx⟩

/-- The joined direct inverse has a fixed point at the actual prescribed
target once its two scientific estimates and compact forward range hold.
The free leg uses chemical gauge zero and allows a distinct free filling. -/
theorem joined_endpoint {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : ℝ × Y → Y) (hc : Continuous F) {R : ℝ} (hR : 0 ≤ R)
    (free : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, ‖x‖ ≤ R+1 → t • F (0,x) = x → x = 0)
    (exactTarget : ∀ s ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ R+1 → F (s,x) = x → ‖x‖ ≤ R)
    {K : Set Y} (hK : IsCompact K) (range : ∀ s ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ R+1 → F (s,x) ∈ K) :
    ∃ x, ‖x‖ ≤ R ∧ F (1,x) = x := by
  let a t := clamp (2*t)
  let s t := clamp (2*t-1)
  let H (z : ℝ × Y) := a z.1 • F (s z.1,z.2)
  have ac : Continuous a := clamp_cont.comp (continuous_const.mul continuous_id)
  have sc : Continuous s := clamp_cont.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have cont : Continuous H := (ac.comp continuous_fst).smul (hc.comp ((sc.comp continuous_fst).prodMk continuous_snd))
  let K' := insert 0 ((fun z : ℝ × Y => z.1 • z.2) '' (Icc (0:ℝ) 1 ×ˢ K))
  have compact : IsCompact K' := ((isCompact_Icc.prod hK).image (continuous_fst.smul continuous_snd)).insert 0
  have bound (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) (x : Y) (b : ‖x‖ ≤ R+1) (eqn : H (t,x) = x) : ‖x‖ ≤ R := by
    change a t • F (s t,x) = x at eqn
    by_cases ht : 1 ≤ 2*t
    · have ha : a t = 1 := clamp_one ht
      rw [ha,one_smul] at eqn
      exact exactTarget _ (clamp_mem _) x b eqn
    · have hs : s t = 0 := clamp_zero (by linarith only [lt_of_not_ge ht])
      rw [hs] at eqn
      by_cases hp : 0 < a t
      · have ha : a t < 1 := max_lt zero_lt_one ((min_le_right _ _).trans_lt (lt_of_not_ge ht))
        have zero := free _ ⟨hp,ha⟩ x b eqn
        simpa only [zero,norm_zero] using hR
      · have ha : a t = 0 := le_antisymm (le_of_not_gt hp) (clamp_mem _).1
        rw [ha,zero_smul] at eqn
        simpa only [←eqn,norm_zero] using hR
  obtain ⟨x,hb,hx⟩ := hilbert_endpoint_on_ball H cont (fun x => by simp [H,a,clamp]) hR bound compact
    (mem_insert ..) (fun t _ x hx => Or.inr ⟨(a t,F (s t,x)),⟨clamp_mem _,range _ (clamp_mem _) x hx⟩,rfl⟩)
  have a1 : a 1 = 1 := clamp_one (by norm_num)
  have s1 : s 1 = 1 := clamp_one (by norm_num)
  exact ⟨x,hb,by simpa only [H,a1,s1,one_smul] using hx⟩

end ThermalCrystals.ContinuumTarget
