import ThermalCrystals.Ground.G1ReceiverRayBudgetStatements
import ThermalCrystals.Ground.TheoremJBSourceIncrement
import ThermalCrystals.Ground.G1PairReceiverTaylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Receiver differentiation commutes with the selected-pair Taylor subtraction -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology Nat

namespace ThermalCrystals.Ground


private theorem g1_dirWord_contDiffOn {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) (w : List Phys) :
    ContDiffOn ℝ ∞ (g1DirectionalWord w F) U := by
  induction w with
  | nil => exact hF
  | cons a w ih =>
      exact (ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem g1_dirPartial_comm {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) (a b : Phys) :
    EqOn (fun x => fderiv ℝ (fun z => fderiv ℝ F z b) x a)
      (fun x => fderiv ℝ (fun z => fderiv ℝ F z a) x b) U := by
  intro x hx
  have hFx : ContDiffAt ℝ ∞ F x := hF.contDiffAt (hU.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hFx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun z => fderiv ℝ F z b) x a =
    fderiv ℝ (fun z => fderiv ℝ F z a) x b
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd
    (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hFx.isSymmSndFDerivAt (by simp)).eq a b

private theorem g1_dirWord_perm {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) {w w' : List Phys} (hw : w.Perm w') :
    EqOn (g1DirectionalWord w F) (g1DirectionalWord w' F) U := by
  induction hw with
  | nil => exact fun _ _ => rfl
  | cons a _ ih =>
      intro x hx
      have e : _ =ᶠ[𝓝 x] _ := (hU.eventually_mem hx).mono ih
      change fderiv ℝ _ x a = fderiv ℝ _ x a
      rw [e.fderiv_eq]
  | swap a b w =>
      exact g1_dirPartial_comm hU (g1_dirWord_contDiffOn hU hF w) b a
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem g1_dirWord_push_past_radial {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) (a u : Phys) (j : ℕ) (w : List Phys) :
    EqOn (g1DirectionalWord (a :: (List.replicate j u ++ w)) F)
      (g1DirectionalWord (List.replicate j u ++ a :: w) F) U := by
  apply g1_dirWord_perm hU hF
  simpa using (List.perm_append_comm (l₁ := [a]) (l₂ := List.replicate j u)).append_right w

private theorem g1_fderiv_translate {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) (a x v : Phys) (hx : x + a ∈ U) :
    fderiv ℝ (fun y => F (y + a)) x v = fderiv ℝ F (x + a) v := by
  have hd := ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hs := (hasFDerivAt_id (𝕜 := ℝ) x).add_const a
  have e := (hd.comp x hs).fderiv
  exact congrArg (fun L : Phys →L[ℝ] ℝ => L v) e

private theorem g1_dirWord_ray_deriv {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) (w : List Phys) (b u : Phys) :
    ∀ (j : ℕ) (t : ℝ), b + t • u ∈ U →
      iteratedDeriv j (fun s : ℝ => g1DirectionalWord w F (b + s • u)) t =
        g1DirectionalWord (List.replicate j u ++ w) F (b + t • u) := by
  intro j
  induction j with
  | zero => intro t ht; rfl
  | succ j ih =>
      intro t ht
      have hc : Continuous (fun s : ℝ => b + s • u) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have he : ∀ᶠ s in 𝓝 t, b + s • u ∈ U :=
        hc.continuousAt.eventually_mem (hU.mem_nhds ht)
      have e : iteratedDeriv j (fun s : ℝ => g1DirectionalWord w F (b + s • u)) =ᶠ[𝓝 t]
          fun s => g1DirectionalWord (List.replicate j u ++ w) F (b + s • u) :=
        he.mono fun s hs => ih s hs
      rw [iteratedDeriv_succ, e.deriv_eq]
      have hD := ((g1_dirWord_contDiffOn hU hF (List.replicate j u ++ w)).contDiffAt
        (hU.mem_nhds ht)).differentiableAt (by simp)
      have hscalar : HasDerivAt (fun s : ℝ => b + s • u) u t := by
        simpa using ((hasDerivAt_id' t).smul_const u).const_add b
      simpa only [Function.comp_def, List.replicate_succ, List.cons_append, g1DirectionalWord] using
        (hD.hasFDerivAt.comp_hasDerivAt t hscalar).deriv


private theorem g1_iteratedDeriv_sub_const_pos (g : ℝ → ℝ) (c : ℝ) (j : ℕ) :
    iteratedDeriv (j + 1) (fun s => g s - c) = iteratedDeriv (j + 1) g := by
  induction j with
  | zero =>
      funext s
      simpa only [Nat.zero_add, iteratedDeriv_one] using (deriv_sub_const (x := s) c (f := g))
  | succ j ih =>
    calc
      iteratedDeriv (j + 1 + 1) (fun s => g s - c) =
          deriv (iteratedDeriv (j + 1) (fun s => g s - c)) := iteratedDeriv_succ
      _ = deriv (iteratedDeriv (j + 1) g) := congrArg deriv ih
      _ = iteratedDeriv (j + 1 + 1) g := iteratedDeriv_succ.symm

/-- The explicit receiver row is the exact Taylor remainder used in the
ray estimate, at every receiver anchor in the smooth exterior chart. -/
private theorem g1_pairReceiverRemainderWord_eq_ray {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    (m : ℕ) (r : ℝ) (u : Phys) (w : List Phys) (b : Phys) (hb : b ∈ U) :
    let f := fun s : ℝ => g1DirectionalWord w F (b + s • u) - g1DirectionalWord w F b
    g1PairReceiverRemainderWord F m r u w b = f r - g1RayTaylor m f r := by
  intro f
  unfold g1PairReceiverRemainderWord g1RayTaylor
  change f r - _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · subst j
    simp [f]
  · have e : iteratedDeriv j f 0 =
        iteratedDeriv j (fun s : ℝ => g1DirectionalWord w F (b + s • u)) 0 := by
      obtain ⟨k,rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
      exact congrFun (g1_iteratedDeriv_sub_const_pos _ _ k) 0
    rw [ite_eq_right hj, e, g1_dirWord_ray_deriv hU hF w b u j 0 (by simpa using hb),
      zero_smul, add_zero]
    ring

/-- One more receiver direction differentiates the entire Taylor remainder,
including the coefficient terms. This identity is valid for all words and
in particular through both receiver derivatives needed by G1. -/
private theorem g1_pairReceiverRemainderWord_successor {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) (m : ℕ) (r : ℝ) (u : Phys)
    (w : List Phys) (a b : Phys) (hb : b ∈ U) (hb' : b + r • u ∈ U) :
    fderiv ℝ (g1PairReceiverRemainderWord F m r u w) b a =
      g1PairReceiverRemainderWord F m r u (a :: w) b := by
  let L := fun x => g1DirectionalWord w F (x + r • u)
  let R := g1DirectionalWord w F
  let T (j : ℕ) (x : Phys) := if j = 0 then 0 else
    (r ^ j / j.factorial) * g1DirectionalWord (List.replicate j u ++ w) F x
  have dR : DifferentiableAt ℝ R b :=
    ((g1_dirWord_contDiffOn hU hF w).contDiffAt (hU.mem_nhds hb)).differentiableAt (by simp)
  have dL : DifferentiableAt ℝ L b :=
    ((g1_dirWord_contDiffOn hU hF w).contDiffAt (hU.mem_nhds hb')).differentiableAt
      (by simp) |>.comp b ((differentiableAt_id (𝕜 := ℝ) (x := b)).add_const _)
  have dT (j : ℕ) : DifferentiableAt ℝ (T j) b := by
    by_cases hj : j = 0
    · simp [T, hj]
    · simp only [T, hj, ite_false]
      exact (((g1_dirWord_contDiffOn hU hF (List.replicate j u ++ w)).contDiffAt
        (hU.mem_nhds hb)).differentiableAt (by simp)).const_mul _
  have hdSum : DifferentiableAt ℝ (fun x => ∑ j ∈ Finset.range m, T j x) b :=
    (HasFDerivAt.fun_sum (fun j _ => (dT j).hasFDerivAt)).differentiableAt
  have hT (j : ℕ) : fderiv ℝ (T j) b a = if j = 0 then 0 else
      (r ^ j / j.factorial) * g1DirectionalWord (List.replicate j u ++ a :: w) F b := by
    by_cases hj : j = 0
    · simp [T, hj]
    · simp only [T, hj, ite_false]
      rw [fderiv_const_mul (((g1_dirWord_contDiffOn hU hF (List.replicate j u ++ w)).contDiffAt
        (hU.mem_nhds hb)).differentiableAt (by simp)), smul_apply, smul_eq_mul]
      exact congrArg ((r ^ j / j.factorial) * ·) (g1_dirWord_push_past_radial hU hF a u j w hb)
  change fderiv ℝ ((L - R) - fun x => ∑ j ∈ Finset.range m, T j x) b a = _
  rw [fderiv_sub (dL.sub dR) hdSum, fderiv_sub dL dR, fderiv_fun_sum (fun j _ => dT j)]
  simp only [sub_apply, sum_apply]
  have eL : fderiv ℝ L b a = g1DirectionalWord (a :: w) F (b + r • u) :=
    g1_fderiv_translate hU (g1_dirWord_contDiffOn hU hF w) _ _ _ hb'
  rw [eL]
  simp only [g1PairReceiverRemainderWord, hT]
  rfl


end ThermalCrystals.Ground
namespace ThermalCrystals.Ground.GroundCell

open MeasureTheory
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2


private theorem g1_pairReceiver_remainder_contDiffAt
    {V : Set Phys} (hV : IsOpen V) {L : Phys → ℝ} (hL : ContDiffOn ℝ ∞ L V)
    (m : ℕ) (r : ℝ) (u : Phys) (w : List Phys) (b : Phys)
    (hb : b ∈ V) (hb' : b + r • u ∈ V) :
    ContDiffAt ℝ ∞ (g1PairReceiverRemainderWord L m r u w) b := by
  have hc (w' : List Phys) := (g1_dirWord_contDiffOn hV hL w').contDiffAt (hV.mem_nhds hb)
  have hd : ContDiffAt ℝ ∞ (fun b' => g1DirectionalWord w L (b' + r • u)) b :=
    ((g1_dirWord_contDiffOn hV hL w).contDiffAt (hV.mem_nhds hb')).comp b
      (contDiffAt_id.add contDiffAt_const)
  refine (hd.sub (hc w)).sub ?_
  apply ContDiffAt.sum
  intro j _
  by_cases hj : j = 0
  · simp [hj, contDiffAt_const]
  · simp only [hj, ite_false]
    exact contDiffAt_const.mul (hc _)

/-- The array at order zero agrees with normalization of the literal sharp
first-tag symbol after radial Taylor subtraction. -/
private theorem g1_normalizedReceiverRayRow_zero
    (hN : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ) (i m : ℕ)
    (r : ℝ) (u y : Phys) (p : ColumnIndex' n)
    {V : Set Phys} (hV : IsOpen V) (hL : ContDiffOn ℝ ∞ ((Λ.supercell l hl).lift g.value) V)
    (hy : R - c + y ∈ V)
    (hReg : ContDiffAt ℝ ∞ (fun (s : ℝ) =>
      twoHoleOneTagIncrement M l hl g (cellPoint S c) (s • u) p.2.2.2) 0) :
    let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) (((8 * δ) / (2 : ℝ)^i) / (l : ℝ)) n
    let F := E.twoHoleFieldSymbol η c R Z ζ o
    let b (s : ℝ) := E.firstTagSymbol hN g c R (δ/2) (s • u) y p
    E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m r u [] y p =
      (j p / F p) * (b r - g1RayTaylor m b r) := by
  intro j F b
  let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) n
  let G := (Λ.supercell l hl).lift g.value
  let b₀ := R - c + y
  let h (s : ℝ) := twoHoleOneTagIncrement M l hl g (cellPoint S c) (s • u) p.2.2.2
  let P (s : ℝ) := G (b₀ + s • (-u)) - G b₀
  have hPair : ContDiffAt ℝ ∞ P 0 := by
    have hh : b₀ + (0 : ℝ) • (-u) ∈ V := by simpa [b₀] using hy
    have hray : ContDiffAt ℝ ∞ (fun s : ℝ => b₀ + s • (-u)) (0 : ℝ) :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact ((hL.contDiffAt (hV.mem_nhds hh)).comp (0 : ℝ) hray).sub contDiffAt_const
  by_cases hp : p ∈ A
  · have e : b = fun s => h s + P s := by
      funext s
      change A.indicator (fun p => E.twoHoleFirstTagIncrement hN g c R (s • u) y p.2.2.2) p = _
      rw [indicator_of_mem hp, E.twoHoleFirstTagIncrement_eq_bSource, firstTag_pair_eq]
      simp [h, P, b₀, G, pairTaylorFn, sub_eq_add_neg]
    have hsum : g1RayTaylor m b r = g1RayTaylor m h r + g1RayTaylor m P r := by
      rw [e]
      unfold g1RayTaylor
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iteratedDeriv_fun_add (hReg.of_le (by simp)) (hPair.of_le (by simp))]
      ring
    change _ * A.indicator _ p = _
    rw [indicator_of_mem hp, g1_pairReceiverRemainderWord_eq_ray hV hL m r (-u) [] b₀ hy]
    rw [hsum, congrFun e r]
    simp only [g1DirectionalWord, ite_true]
    change (j p / F p) * (h r - g1RayTaylor m h r + (P r - g1RayTaylor m P r)) = _
    ring
  · have e : b = fun _ => 0 := by
      funext s
      exact indicator_of_notMem hp _
    change _ * A.indicator _ p = _
    rw [indicator_of_notMem hp, e]
    unfold g1RayTaylor
    simp


end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground.GroundCell

open MeasureTheory
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2


end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground

private theorem g1_dirWord_eq_iteratedFDeriv {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ∀ (k : ℕ) (v : Fin k → Phys), ∀ x ∈ U,
      g1DirectionalWord (List.ofFn v) F x = iteratedFDeriv ℝ k F x v := by
  intro k
  induction k with
  | zero =>
      intro v x hx
      simp [g1DirectionalWord, iteratedFDeriv_zero_apply]
  | succ k ih =>
      intro v x hx
      have he : g1DirectionalWord (List.ofFn (Fin.tail v)) F =ᶠ[𝓝 x]
          fun z => iteratedFDeriv ℝ k F z (Fin.tail v) :=
        (hU.eventually_mem hx).mono fun z hz => ih _ z hz
      rw [List.ofFn_succ]
      change fderiv ℝ (g1DirectionalWord (List.ofFn (Fin.tail v)) F) x (v 0) = _
      rw [he.fderiv_eq]
      have hD := (hF.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (m := k) (by exact_mod_cast WithTop.coe_lt_top _)
      rw [hD.iteratedFDeriv_succ_apply_left']

/-- The differentiated receiver remainder has the actual mixed log-radius
rate. The ray bounds come from positive spatial tensors, and no absolute
bound on the value of the Green representative is used. -/
private theorem g1_pairReceiverRemainderWord_log_bound {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    (b u : Phys) (k : ℕ) (v : Fin k → Phys) (hv : ∀ i, ‖v i‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (m N : ℕ) {R T C : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) (hRT : R < T) (hC : 0 ≤ C)
    (hchart : ∀ s ∈ ball (0 : ℝ) T, b + s • u ∈ U)
    (hbound : ∀ i, 1 ≤ i → i ≤ k + max 1 (max m N) →
      ∀ s ∈ Icc (0 : ℝ) R, ‖iteratedFDeriv ℝ i F (b + s • u)‖ ≤ C) :
    ∀ j ≤ N, ∀ r ∈ Ioc (0 : ℝ) R,
      |iteratedDeriv j (fun s : ℝ => g1PairReceiverRemainderWord F m
        (Real.exp s) u (List.ofFn v) b) (Real.log r)| ≤
        ((N : ℝ) + 1) ^ j * (((m : ℝ) + 1) * C) * r ^ m := by
  let f (s : ℝ) := g1DirectionalWord (List.ofFn v) F (b + s • u) -
    g1DirectionalWord (List.ofFn v) F b
  let G (s : ℝ) := iteratedFDeriv ℝ k F (b + s • u) v - iteratedFDeriv ℝ k F b v
  have h0 : (0 : ℝ) ∈ ball 0 T := mem_ball_self (hR.trans hRT)
  have hb : b ∈ U := by simpa only [zero_smul, add_zero] using hchart 0 h0
  have eqOn : EqOn f G (ball 0 T) := by
    intro s hs
    dsimp only [f, G]
    rw [g1_dirWord_eq_iteratedFDeriv hU hF k v _ (hchart s hs),
      g1_dirWord_eq_iteratedFDeriv hU hF k v _ hb]
  have germ (s : ℝ) (hs : s ∈ ball (0 : ℝ) T) : f =ᶠ[𝓝 s] G :=
    (isOpen_ball.eventually_mem hs).mono eqOn
  have hTaylor : g1RayTaylor m f = g1RayTaylor m G := by
    funext r
    unfold g1RayTaylor
    exact Finset.sum_congr rfl (fun j _ => by rw [(germ 0 h0).iteratedDeriv_eq j])
  intro j hj r hr
  have hrT : r ∈ ball (0 : ℝ) T := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hr.1.le]
    exact hr.2.trans_lt hRT
  have hexp : Tendsto Real.exp (𝓝 (Real.log r)) (𝓝 r) := by
    simpa only [Real.exp_log hr.1] using (Real.continuous_exp.continuousAt (x := Real.log r)).tendsto
  have e : (fun s : ℝ => g1PairReceiverRemainderWord F m (Real.exp s) u (List.ofFn v) b) =ᶠ[𝓝 (Real.log r)]
      (fun s : ℝ => G (Real.exp s) - g1RayTaylor m G (Real.exp s)) := by
    filter_upwards [hexp.eventually (germ r hrT)] with s hs
    rw [g1_pairReceiverRemainderWord_eq_ray hU hF m _ u _ b hb]
    change f (Real.exp s) - g1RayTaylor m f (Real.exp s) = _
    rw [hs, hTaylor]
  rw [e.iteratedDeriv_eq]
  exact g1_pair_receiver_taylor_budget_holds hU hF b u v hv hu m N hR hR₁ hRT hC hchart hbound j hj r hr


end ThermalCrystals.Ground

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

/-- The normalized source symbols inherit the required Taylor rate through
any log order and up to two receiver derivatives. The paid one-tag summand
is asked for only at the empty word. -/
private theorem g1_normalizedReceiverRayRow_log_bound
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    (c R : Phys) (Z ζ o δ : ℝ) (i m N : ℕ) (u y : Phys)
    (hu : ‖u‖ ≤ 1) (k : ℕ) (v : Fin k → Phys) (hv : ∀ i, ‖v i‖ ≤ 1)
    {V : Set Phys} (hV : IsOpen V) (hL : ContDiffOn ℝ ∞ ((Λ.supercell l hl).lift g.value) V)
    {R₀ T C A₀ : ℝ} (hR : 0 < R₀) (hR₁ : R₀ ≤ 1) (hRT : R₀ < T)
    (hC : 0 ≤ C) (hA : 0 ≤ A₀)
    (hchart : ∀ t ∈ ball (0 : ℝ) T, R - c + y - t • u ∈ V)
    (hbound : ∀ d, 1 ≤ d → d ≤ k + max 1 (max m N) →
      ∀ t ∈ Icc (0 : ℝ) R₀,
        ‖iteratedFDeriv ℝ d ((Λ.supercell l hl).lift g.value) (R - c + y - t • u)‖ ≤ C)
    (p : ColumnIndex' n) (j : ℕ) (hj : j ≤ N) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) R₀) :
    let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) n
    let F := E.twoHoleFieldSymbol η c R Z ζ o
    let f (s : ℝ) := twoHoleOneTagIncrement M l hl g (cellPoint S c) (s • u) p.2.2.2
    let Q (s : ℝ) := f (Real.exp s) - g1RayTaylor m f (Real.exp s)
    (k = 0 → p ∈ A → ContDiffAt ℝ ∞ Q (Real.log r)) →
    (k = 0 → p ∈ A → |iteratedDeriv j Q (Real.log r)| ≤ (A₀ * r^m) * F p) →
    |iteratedDeriv j (fun s => E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m
        (Real.exp s) u (List.ofFn v) y p) (Real.log r)| ≤
      ((if k = 0 then A₀ else 0) + ((N : ℝ) + 1)^j * (((m : ℝ) + 1) * C)) * r ^ m := by
  intro A F f Q hQsm hQ
  let L := (Λ.supercell l hl).lift g.value
  let b := R - c + y
  let w := List.ofFn v
  let P (s : ℝ) := g1PairReceiverRemainderWord L m (Real.exp s) (-u) w b
  let J := twoHoleSmooth (cellPoint S c) (cellPoint S R) (((8 * δ) / (2 : ℝ)^i) / (l : ℝ)) n
  let M₀ := ((N : ℝ) + 1)^j * (((m : ℝ) + 1) * C)
  have hM : 0 ≤ M₀ := by positivity
  have hF : 1 ≤ F p := E.one_le_twoHoleFieldFn η c R Z ζ o (fun i => (p.2.2.2 i).1)
  have hFpos : 0 < F p := zero_lt_one.trans_le hF
  have hJ : 0 ≤ J p := twoHoleSmooth_nonneg _ _ _ _ _
  have hPu : ‖-u‖ ≤ 1 := by simpa only [norm_neg] using hu
  have hchart' (s : ℝ) (hs : s ∈ ball 0 T) : b + s • (-u) ∈ V := by
    simpa only [b, smul_neg, ← sub_eq_add_neg] using hchart s hs
  have hbound' (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ k + max 1 (max m N))
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) R₀) :
      ‖iteratedFDeriv ℝ d L (b + s • (-u))‖ ≤ C := by
    simpa only [L, b, smul_neg, ← sub_eq_add_neg] using hbound d hd hd' s hs
  have hP : |iteratedDeriv j P (Real.log r)| ≤ M₀ * r^m :=
    g1_pairReceiverRemainderWord_log_bound hV hL b (-u) k v hv hPu m N
      hR hR₁ hRT hC hchart' hbound' j hj r hr
  by_cases hp : p ∈ A
  · have e :
      (fun s => E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m (Real.exp s) u w y p) =
        fun s => (J p / F p) * ((if k = 0 then Q s else 0) + P s) := by
      funext s
      change _ * A.indicator _ p = _
      rw [indicator_of_mem hp]
      have he : w = [] ↔ k = 0 := by
        constructor
        · intro h
          have := congrArg List.length h
          simpa [w] using this
        · intro h
          subst k
          simp [w]
      simp only [he]
      rfl
    have hS : |iteratedDeriv j (fun s => (if k = 0 then Q s else 0) + P s) (Real.log r)| ≤
        (((if k = 0 then A₀ else 0) + M₀) * r ^ m) * F p := by
      have hMp := mul_nonneg hM (pow_nonneg hr.1.le m)
      have hP' := hP.trans (le_mul_of_one_le_right hMp hF)
      by_cases hk : k = 0
      · have hrT : r ∈ ball (0 : ℝ) T := by
          rw [mem_ball_zero_iff, Real.norm_of_nonneg hr.1.le]
          exact hr.2.trans_lt hRT
        have hrV : b + (Real.exp (Real.log r)) • (-u) ∈ V := by
          rw [Real.exp_log hr.1]
          exact hchart' r hrT
        have hsm (b' : Phys) (hb' : b' ∈ V) (w' : List Phys) :=
          (g1_dirWord_contDiffOn hV hL w').contDiffAt (hV.mem_nhds hb')
        have hPsm : ContDiffAt ℝ ∞ P (Real.log r) := by
          have hd := (hsm _ hrV w).comp (Real.log r)
            (contDiffAt_const.add (Real.contDiff_exp.contDiffAt.smul contDiffAt_const))
          refine (hd.sub contDiffAt_const).sub ?_
          apply ContDiffAt.sum
          intro d _
          by_cases hd : d = 0
          · simp [hd, contDiffAt_const]
          · simp only [hd, ite_false]
            exact ((Real.contDiff_exp.contDiffAt.pow d).div_const _).mul contDiffAt_const
        simp only [hk, ite_true]
        rw [iteratedDeriv_fun_add ((hQsm hk hp).of_le (by simp)) (hPsm.of_le (by simp))]
        exact (abs_add_le _ _).trans ((add_le_add (hQ hk hp) hP').trans_eq (by ring))
      · simpa only [hk, ite_false, zero_add] using hP'
    rw [e, iteratedDeriv_const_mul_field, abs_mul, abs_div, abs_of_pos hFpos, abs_of_nonneg hJ]
    calc
      _ ≤ (1 / F p) * ((((if k = 0 then A₀ else 0) + M₀) * r ^ m) * F p) :=
        mul_le_mul (div_le_div_of_nonneg_right (twoHoleSmooth_le_one _ _ _ _ _) hFpos.le)
          hS (abs_nonneg _) (by positivity)
      _ = _ := by
        dsimp only [M₀]
        field_simp [hFpos.ne']
  · have e : (fun s => E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m
        (Real.exp s) u w y p) = fun _ => 0 := by
      funext s
      change _ * A.indicator _ p = 0
      rw [indicator_of_notMem hp, mul_zero]
    rw [e]
    simp only [iteratedDeriv_fun_const_zero, abs_zero]
    have hAA : 0 ≤ (if k = 0 then A₀ else 0) := by
      split_ifs <;> first | exact hA | exact le_rfl
    exact mul_nonneg (add_nonneg hAA hM) (pow_nonneg hr.1.le m)


end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground.GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

/-- Identification of the empty word with the physical weighted sharp ray remainder. -/
theorem g1_normalizedReceiverRayRow_zero_holds : E.g1_normalizedReceiverRayRow_zero_statement :=
  E.g1_normalizedReceiverRayRow_zero

/-- The physical normalized receiver symbols retain the paid log-radius rate. -/
theorem g1_normalizedReceiverRayRow_log_bound_holds : E.g1_normalizedReceiverRayRow_log_bound_statement :=
  E.g1_normalizedReceiverRayRow_log_bound

end ThermalCrystals.Ground.GroundCell
