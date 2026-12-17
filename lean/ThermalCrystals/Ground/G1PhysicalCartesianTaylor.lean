import ThermalCrystals.Ground.G1PhysicalCartesianTaylorStatements
import ThermalCrystals.Ground.TheoremJBSourcePair
import ThermalCrystals.Ground.G1PhysicalCollar
import ThermalCrystals.Ground.NormingPhysicalTaylorSymbol
import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.G1PhysicalSubcritical
import ThermalCrystals.Ground.G1PhysicalT2Band
import ThermalCrystals.Ground.TheoremJBSourceIncrement
import ThermalCrystals.Ground.G1EulerRemainderStatements
import ThermalCrystals.Ground.TheoremJBSourceTaylor
import ThermalCrystals.Ground.GenericAngularPolynomial

/-! # Matching the paid radial remainder with Cartesian monomials -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology Nat

namespace ThermalCrystals.Ground

/-- The physical ray derivative of a smooth scalar chart function is the
spatial tensor contracted with successive copies of the ray direction. -/
private theorem g1_ray_iteratedDeriv_eq {U : Set Phys} (hU : IsOpen U)
    {f : Phys → ℝ} (hf : ContDiffOn ℝ ∞ f U) (u : Phys) :
    ∀ (j : ℕ) (r : ℝ), r • u ∈ U →
      iteratedDeriv j (fun s : ℝ => f (s • u)) r =
        iteratedFDeriv ℝ j f (r • u) (fun _ => u) := by
  intro j
  induction j with
  | zero =>
      intro r hr
      simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
      intro r hr
      have hray : Continuous (fun s : ℝ => s • u) := continuous_id.smul continuous_const
      have hu : ∀ᶠ s in 𝓝 r, s • u ∈ U :=
        hray.continuousAt.eventually_mem (hU.mem_nhds hr)
      have he : iteratedDeriv j (fun s : ℝ => f (s • u)) =ᶠ[𝓝 r]
          fun s : ℝ => iteratedFDeriv ℝ j f (s • u) (fun _ => u) :=
        hu.mono (fun s hs => ih s hs)
      rw [iteratedDeriv_succ, he.deriv_eq]
      have hT := (hf.contDiffAt (hU.mem_nhds hr)).differentiableAt_iteratedFDeriv
        (m := j) (by exact_mod_cast WithTop.coe_lt_top _)
      let v : Fin j → Phys := fun _ => u
      have hD : DifferentiableAt ℝ (fun x => iteratedFDeriv ℝ j f x v) (r • u) :=
        ((ContinuousMultilinearMap.apply ℝ _ ℝ v).differentiableAt.comp _ hT)
      have hRay : HasDerivAt (fun s : ℝ => s • u) u r := by
        simpa using (hasDerivAt_id' r).smul_const u
      have e : Fin.cons u v = fun _ : Fin (j+1) => u :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      rw [← e, hT.iteratedFDeriv_succ_apply_left']
      simpa only [v, Fin.cons_zero, Fin.tail_cons, Function.comp_def] using
        (HasFDerivAt.comp_hasDerivAt r hD.hasFDerivAt hRay).deriv

/-- The actual radial Taylor polynomial written as the homogeneous
Cartesian monomials of the same spatial tensor, with the same factorial. -/
private theorem g1_rayTaylor_eq_cartesian {U : Set Phys} (hU : IsOpen U) (h0 : (0 : Phys) ∈ U)
    {f : Phys → ℝ} (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) (r : ℝ) (u : Phys) :
    g1RayTaylor m (fun s : ℝ => f (s • u)) r =
      ∑ j ∈ Finset.range m, ∑ ι : Fin j → Fin 3,
        (peval (monoPoly ι) (r • u) / j.factorial) * iteratedFDeriv ℝ j f 0 (unitVecs ι) := by
  unfold g1RayTaylor
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g1_ray_iteratedDeriv_eq hU hf u j 0 (by simpa using h0), zero_smul,
    multilinear_apply_diag_eq_sum]
  simp only [smul_eq_mul]
  have hp (ι : Fin j → Fin 3) : peval (monoPoly ι) (r • u) =
      r ^ j * ∏ t, u (ι t) := by
    rw [peval_monoPoly]
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [hp]
  unfold unitVecs
  ring


end ThermalCrystals.Ground

namespace ThermalCrystals.Ground

private theorem g1_cartesianRemainder_ray {n : ℕ} (b : Phys → ColumnIndex' n → ℝ)
    {U : Set Phys} (hU : IsOpen U) (h0 : (0 : Phys) ∈ U)
    (p : ColumnIndex' n) (hb : ContDiffOn ℝ ∞ (fun x => b x p) U)
    (m : ℕ) (r : ℝ) (u : Phys) :
    g1CartesianRemainder b m (r • u) p =
      b (r • u) p - g1RayTaylor m (fun s : ℝ => b (s • u) p) r := by
  rw [g1_rayTaylor_eq_cartesian hU h0 hb]
  unfold g1CartesianRemainder
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ι _ => ?_
  unfold g1CartesianCoeff
  ring

/-- The Cartesian subtraction is an equality of bounded spectator
multipliers, before any Hilbert-space pairing or angular projection. -/
private theorem g1_cartesian_multiplier_split {S : Lattice} {n : ℕ}
    (b : Phys → ColumnIndex' n → ℝ) (m : ℕ) (x : Phys) (hb : BddSymbol (b x))
    (ha : ∀ j < m, ∀ ι, BddSymbol (g1CartesianCoeff b j ι)) :
    BddSymbol (g1CartesianRemainder b m x) ∧
      ∀ v : ColumnSpace' S n,
        spectatorMul' S n (b x) v = spectatorMul' S n (g1CartesianRemainder b m x) v +
          ∑ j ∈ Finset.range m, ∑ ι : Fin j → Fin 3,
            peval (monoPoly ι) x • spectatorMul' S n (g1CartesianCoeff b j ι) v := by
  let a (j : ℕ) (ι : Fin j → Fin 3) := peval (monoPoly ι) x
  let C (j : ℕ) (p : ColumnIndex' n) :=
    ∑ ι : Fin j → Fin 3, a j ι * g1CartesianCoeff b j ι p
  let P (p : ColumnIndex' n) := ∑ j ∈ Finset.range m, C j p
  have hC (j : ℕ) (hj : j ∈ Finset.range m) : BddSymbol (C j) :=
    BddSymbol.sum Finset.univ fun ι _ => (ha j (Finset.mem_range.mp hj) ι).const_mul _
  have hP : BddSymbol P := BddSymbol.sum (Finset.range m) hC
  have hR : BddSymbol (g1CartesianRemainder b m x) := by
    convert hb.add (hP.const_mul (-1)) using 1
    funext p
    change b x p - P p = b x p + (-1) * P p
    ring
  have e : b x = g1CartesianRemainder b m x + P := by
    funext p
    change b x p = (b x p - P p) + P p
    abel
  refine ⟨hR, fun v => ?_⟩
  conv_lhs => rw [e, spectatorMul'_add hR hP, add_apply]
  congr 1
  change spectatorMul' S n (fun p => ∑ j ∈ Finset.range m, C j p) v = _
  rw [spectatorMul'_sum _ hC, sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  change spectatorMul' S n (fun p => ∑ ι : Fin j → Fin 3, a j ι * g1CartesianCoeff b j ι p) v = _
  rw [spectatorMul'_sum _ (fun ι _ => (ha j (Finset.mem_range.mp hj) ι).const_mul _), sum_apply]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [spectatorMul'_smul (ha j (Finset.mem_range.mp hj) ι)]
  rw [smul_apply]
  change (algebraMap ℝ ℂ (a j ι)) • _ = _
  rw [algebraMap_smul ℂ]


end ThermalCrystals.Ground

namespace ThermalCrystals.Ground.GroundCell
open ColumnEngine GateKinetic PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

/-- The exact weighted coefficient is unchanged when each low band is
multiplied by its order k-d Cartesian remainder. The unsubtracted tail
still sees the original sharp symbol. Only boundedness of the actual
coefficient symbols and integrability of the surviving remainder on this
sphere are required here. -/
private theorem g1_physical_cartesian_cancellation (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ) (w : TwoHoleWeightW1) (i : ℕ)
    (e : SphIdx) (y : Phys) {r : ℝ} (hr : 0 < r) :
    let b := fun x : Phys => E.firstTagSymbol hN g c R (δ / 2) x y
    let W := E.twoHoleWeightW1Mul η c R Z ζ o w
    let J := E.twoHoleDepthSmoothMask c R δ i
    let T (x : Phys) := E.twoHoleGaugedAngularTail hN c R ζ e.1 (x,y)
    let B (d : ℕ) (x : Phys) := E.g1GaugedBand hN c R ζ d (x,y)
    let F (x : Phys) : K := J (W (spectatorMul' S n (b x) (T x))) +
      ∑ d ∈ Finset.range e.1, J (W (spectatorMul' S n (g1CartesianRemainder b (e.1-d) x) (B d x)))
    (∀ᵐ θ : sphere (0 : Phys) 1 ∂sphMeasure, BddSymbol (b (r • (θ : Phys)))) →
    (∀ j < e.1, ∀ ι, BddSymbol (g1CartesianCoeff b j ι)) →
    Integrable (fun θ : sphere (0 : Phys) 1 => Yk e θ • F (r • (θ : Phys))) sphMeasure →
    angCoeff e (fun x => J (W
      (E.twoHoleBMultiplier hN g c R (δ / 2) x y (E.twoHoleGaugedColumn hN c R ζ (x,y))))) r =
      angCoeff e F r := by
  intro b W J T B F hb ha hF
  let I : Type := Σ _d : ℕ, Σ j : ℕ, Fin j → Fin 3
  classical
  let D : Finset I := (Finset.range e.1).sigma fun d =>
    (Finset.range (e.1 - d)).sigma fun j => (Finset.univ : Finset (Fin j → Fin 3))
  let deg (t : I) := t.2.1
  let band (t : I) := t.1
  let P (t : I) := monoPoly t.2.2
  let A (t : I) : K →L[ℂ] K := J.comp (W.comp
    (spectatorMul' S n (g1CartesianCoeff b t.2.1 t.2.2)))
  refine E.g1_weightedSource_angCoeff_eq_remainder_holds D hN g η c R Z ζ o δ w i e y hr
    deg band P A (fun t _ => monoPoly_isHomogeneous t.2.2) ?_ F hF ?_
  · intro t ht
    have h := Finset.mem_sigma.mp ht
    have hd := Finset.mem_range.mp h.1
    have hj := Finset.mem_range.mp (Finset.mem_sigma.mp h.2).1
    change t.2.1 + t.1 < e.1
    omega
  · filter_upwards [hb] with θ hθ
    let x : Phys := r • (θ : Phys)
    have hsplit (d : ℕ) (hd : d ∈ Finset.range e.1) :
        spectatorMul' S n (b x) (B d x) =
          spectatorMul' S n (g1CartesianRemainder b (e.1-d) x) (B d x) +
          ∑ j ∈ Finset.range (e.1-d), ∑ ι : Fin j → Fin 3,
            peval (monoPoly ι) x • spectatorMul' S n (g1CartesianCoeff b j ι) (B d x) :=
      (g1_cartesian_multiplier_split b (e.1-d) x hθ
        (fun j hj ι => ha j (by have := Finset.mem_range.mp hd; omega) ι)).2 _
    change J (W (E.twoHoleBMultiplier hN g c R (δ / 2) x y (E.twoHoleGaugedColumn hN c R ζ (x,y)))) = _
    rw [E.g1_BMultiplier_angular_split hN g c R ζ (δ / 2) e.1 (x,y)]
    simp only [E.twoHoleBMultiplier_eq, map_add, map_sum]
    have hsum :
        (∑ d ∈ Finset.range e.1, J (W (spectatorMul' S n (b x) (B d x)))) =
          (∑ d ∈ Finset.range e.1, J (W (spectatorMul' S n (g1CartesianRemainder b (e.1-d) x) (B d x)))) +
          ∑ t ∈ D, peval (P t) x • A t (B (band t) x) := by
      have hflat : (∑ t ∈ D, peval (P t) x • A t (B (band t) x)) =
          ∑ d ∈ Finset.range e.1, ∑ j ∈ Finset.range (e.1 - d), ∑ ι : Fin j → Fin 3,
            peval (P ⟨d, j, ι⟩) x • A ⟨d, j, ι⟩ (B d x) := by
        calc
          _ = ∑ d ∈ Finset.range e.1,
              ∑ p ∈ (Finset.range (e.1 - d)).sigma (fun j => (Finset.univ : Finset (Fin j → Fin 3))),
                peval (P ⟨d, p⟩) x • A ⟨d, p⟩ (B d x) :=
            Finset.sum_sigma _ _ (fun t : I => peval (P t) x • A t (B (band t) x))
          _ = _ := Finset.sum_congr rfl fun d _ => Finset.sum_sigma _ _ _
      rw [hflat, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hsplit d hd, map_add, map_add, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [W.map_smul_of_tower, J.map_smul_of_tower]
      rfl
    -- Fold the angular tail and the two low-mode sums.
    change J (W (spectatorMul' S n (b x) (T x))) +
        (∑ d ∈ Finset.range e.1, J (W (spectatorMul' S n (b x) (B d x)))) =
      F x + ∑ t ∈ D, peval (P t) x • A t (B (band t) x)
    rw [hsum]
    exact (add_assoc _ _ _).symm

end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q * l ^ 3 - 2

/-- The actual sharp coefficient symbols are bounded measurable functions
of the spectators. On the sharp support they equal the regularized one-tag
Taylor coefficient plus a constant selected-pair coefficient. -/
private theorem g1_physical_cartesian_coeff_bdd (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R y : Phys) {δ t D : ℝ}
    (ht : 0 < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * (δ / 2))
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖)
    (clear : t + ρ ≤ D) (inj : max t ρ < greenInjectivityRadius S)
    (hPair : ContDiffAt ℝ ∞ ((Λ.supercell l hl).lift g.value) (R - c + y))
    (j : ℕ) (ι : Fin j → Fin 3) :
    BddSymbol (g1CartesianCoeff (fun x => E.firstTagSymbol hN g c R (δ / 2) x y) j ι) := by
  let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ / 2) / (l : ℝ)) ncol
  have hA : MeasurableSet A := measurableSet_twoHoleSupport _ _ _ _
  let X := greenProjection S c
  let b := fun x => E.firstTagSymbol hN g c R (δ / 2) x y
  let P := pairTaylorFn ((Λ.supercell l hl).lift g.value) (R - c + y)
  let W (p : ColumnIndex' ncol) := normingRegularTag M l hl E.cell.green η X (fun i => (p.2.2.2 i).1)
  have hN' : M.q * l ^ 3 = ncol + 2 := (Nat.sub_add_cancel hN).symm
  have hW (p : ColumnIndex' ncol) : ContDiff ℝ ∞ (W p) :=
    normingRegularTag_smooth M l hl E.cell.green_eq η hη X p.2.2.2
  have hP : ContDiffAt ℝ ∞ P 0 := by
    have hA' : ContDiffAt ℝ ∞ (fun x : Phys => R - c + y - x) 0 :=
      contDiffAt_const.sub contDiffAt_id
    have ho : ContDiffAt ℝ ∞ ((Λ.supercell l hl).lift g.value) (R - c + y - (0 : Phys)) := by
      simpa only [sub_zero] using hPair
    exact (ho.comp 0 hA').sub contDiffAt_const
  have hb_on (p : ColumnIndex' ncol) (hp : p ∈ A) :
      (fun x => b x p) =ᶠ[𝓝 0] fun x => W p x - W p 0 + P x := by
    have coll := g1_oneTag_eq_regular_on_support_holds M l hl E.cell.green_eq g η hη hN' c R ht
      fit sep clear inj p hp
    have hOn : ∀ᶠ x : Phys in 𝓝 0, x ∈ ball (0 : Phys) t :=
      isOpen_ball.mem_nhds (mem_ball_self ht)
    filter_upwards [hOn] with x hx
    change A.indicator (fun p => E.twoHoleFirstTagIncrement hN g c R x y p.2.2.2) p = _
    have he : twoHoleOneTagIncrement M l hl g (cellPoint S c) x p.2.2.2 = W p x - W p 0 :=
      coll hx
    rw [indicator_of_mem hp, E.twoHoleFirstTagIncrement_eq_bSource, firstTag_pair_eq, he]
  have hb_off (p : ColumnIndex' ncol) (hp : p ∉ A) : (fun x => b x p) = fun _ => 0 := by
    funext x
    exact indicator_of_notMem hp _
  by_cases hj : j = 0
  · subst j
    have hz : g1CartesianCoeff b 0 ι = 0 := by
      funext p
      by_cases hp : p ∈ A
      · have e := (hb_on p hp).eq_of_nhds
        simp [g1CartesianCoeff, e, P, pairTaylorFn_zero]
      · simp [g1CartesianCoeff, hb_off p hp]
    change BddSymbol (g1CartesianCoeff b 0 ι)
    rw [hz]
    exact BddSymbol.const 0
  · let N₀ := normingTaylorSymbol M l hl E.cell.green η X j (unitVecs ι) (n := ncol)
    let T := rep S N₀ (normingTaylorSymbol_smooth M l hl E.cell.green_eq η hη c j (unitVecs ι) ncol)
    let P₀ := iteratedFDeriv ℝ j P 0 (unitVecs ι) / j.factorial
    have hT : BddSymbol (fun p : ColumnIndex' ncol => T p.2.2.2) :=
      ⟨T.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)),
        ‖T‖, fun p => T.norm_coe_le_norm p.2.2.2⟩
    have e : g1CartesianCoeff b j ι = A.indicator (fun p => T p.2.2.2 + P₀) := by
      funext p
      by_cases hp : p ∈ A
      · rw [indicator_of_mem hp]
        unfold g1CartesianCoeff
        rw [((hb_on p hp).iteratedFDeriv ℝ j).eq_of_nhds, fun_iteratedFDeriv_add_apply
          ((hW p).contDiffAt.sub contDiffAt_const |>.of_le (by simp)) (hP.of_le (by simp)),
          fun_iteratedFDeriv_sub_apply ((hW p).contDiffAt.of_le (by simp)) contDiffAt_const,
          iteratedFDeriv_const_of_ne hj, Pi.zero_apply, sub_zero]
        change (_ + _) / ↑j.factorial =
          iteratedFDeriv ℝ j (W p) 0 (unitVecs ι) / ↑j.factorial + P₀
        exact add_div _ _ _
      · rw [indicator_of_notMem hp]
        simp [g1CartesianCoeff, hb_off p hp, iteratedFDeriv_const_of_ne hj]
    change BddSymbol (g1CartesianCoeff b j ι)
    rw [e]
    exact (hT.add (BddSymbol.const P₀)).indicator hA

end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground.GroundCell
open ColumnEngine PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n


end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground

/-- The physical ray restriction of the Cartesian remainder. -/
theorem g1_cartesianRemainder_ray_holds : g1_cartesianRemainder_ray_statement :=
  g1_cartesianRemainder_ray

namespace GroundCell

end GroundCell
end ThermalCrystals.Ground
