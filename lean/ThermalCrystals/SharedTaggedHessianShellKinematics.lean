import ThermalCrystals.SharedTaggedHessianShellTransfer
import ThermalCrystals.SharedTaggedHessianCountAbsorption
import ThermalCrystals.SharedTaggedHessianIntensive
import ThermalCrystals.SharedWardGradientPair
import ThermalCrystals.SharedWardPlateauPair

/-! # Kinematics of the tagged shell transfer (H1)

The core window Hessian of a physical fermion column is bounded by the cut
Hessians of its count-shell gated columns plus cutoff derivative costs. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.PhysicalBoundary
namespace TaggedHessian
open GateKinetic PhysicalSpectator RadialCountGate

variable {N : ℕ}

/-! ## Tag exchange for fermion columns -/

theorem coeff_ext_sector (S : Lattice) {u v : SpaceSpinL2 S N}
    (h : ∀ s n, sectorCoeff S u s n = sectorCoeff S v s n) : u = v := by
  apply tendsto_nhds_unique _ (sectorTruncate_tendsto_L2 S v)
  exact (sectorTruncate_tendsto_L2 S u).congr fun k => by simp only [sectorTruncate, h]

/-- The sign of a permutation as a complex number. -/
abbrev permSign (σ : Equiv.Perm (Fin N)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem fermion_coeff_relabel (S : Lattice) {u : SpaceSpinL2 S N} (hu : u ∈ FermionSpace S N)
    (σ : Equiv.Perm (Fin N)) (s : SectorSpin N) (n : SectorFreq N) :
    permSign σ * sectorCoeff S u (sectorRelabel σ s) (sectorRelabel σ n) = sectorCoeff S u s n := by
  have h := coeff_relabel S σ u s n
  rw [(mem_fermionSpace _).mp hu σ] at h
  rw [← h]
  simp only [sectorCoeff, inner_smul_right]

/-- A tagged Fourier multiplier of a fermion column is exchanged with the tag. -/
theorem tag_jet_perm (S : Lattice) {u : SpaceSpinL2 S N} (hu : u ∈ FermionSpace S N)
    (D : Fin N → SpaceSpinL2 S N) (m : (Fin 3 → ℤ) → ℂ)
    (hD : ∀ i s n, sectorCoeff S (D i) s n = m (n i) * sectorCoeff S u s n)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    fermionPerm S σ (D i) = permSign σ • D (σ i) := by
  apply coeff_ext_sector S
  intro s' n'
  obtain ⟨s, rfl⟩ := (sectorRelabel (α := Fin 2) σ).surjective s'
  obtain ⟨n, rfl⟩ := (sectorRelabel (α := Fin 3 → ℤ) σ).surjective n'
  rw [coeff_relabel, hD]
  have sm : sectorCoeff S (permSign σ • D (σ i)) (sectorRelabel σ s) (sectorRelabel σ n) =
      permSign σ * sectorCoeff S (D (σ i)) (sectorRelabel σ s) (sectorRelabel σ n) :=
    inner_smul_right _ _ _
  rw [sm, hD]
  have e : sectorRelabel σ n (σ i) = n i := by simp [sectorRelabel]
  rw [e, ← fermion_coeff_relabel S hu σ s n]
  ring

/-- The window integral of a tagged Fourier multiplier of a fermion column
does not depend on the tag. -/
theorem tag_window_perm (S : Lattice) {u : SpaceSpinL2 S N} (hu : u ∈ FermionSpace S N)
    (D : Fin N → SpaceSpinL2 S N) (m : (Fin 3 → ℤ) → ℂ)
    (hD : ∀ i s n, sectorCoeff S (D i) s n = m (n i) * sectorCoeff S u s n)
    (F : Cell → ℝ) (i k : Fin N) :
    (∫ q, F (q i).1 * ‖D i q‖^2 ∂fermionConfigMeasure S N) =
      ∫ q, F (q k).1 * ‖D k q‖^2 ∂fermionConfigMeasure S N := by
  let σ := Equiv.swap i k
  have pres := measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    σ.symm (MeasurableEquiv.refl (Cell × Fin 2)) (fun _ => MeasurePreserving.id _)
  have hσ : ∀ q : SectorConfig N, MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl (Cell × Fin 2)) q = q ∘ σ := by
    intro q; rfl
  have ae : ∀ᵐ q ∂fermionConfigMeasure S N, D k (q ∘ σ) = permSign σ * D i q := by
    have h := fermionPerm_apply_ae σ (D k)
    rw [tag_jet_perm S hu D m hD σ k] at h
    filter_upwards [h, Lp.coeFn_smul (permSign σ) (D (σ k))] with q h₁ h₂
    rw [← h₁, h₂]
    simp [σ]
  have norm_sign : ‖permSign σ‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSign, h]
  calc (∫ q, F (q i).1 * ‖D i q‖^2 ∂fermionConfigMeasure S N)
      = ∫ q, F ((q ∘ σ) k).1 * ‖D k (q ∘ σ)‖^2 ∂fermionConfigMeasure S N := by
        apply integral_congr_ae
        filter_upwards [ae] with q hq
        rw [hq, norm_mul, norm_sign, one_mul]
        simp [σ]
    _ = _ := by
        have := pres.integral_comp' (g := fun q : SectorConfig N => F (q k).1 * ‖D k q‖^2)
        simpa only [hσ] using this

/-! ## The cut shell gate and its tag derivatives -/

section Gate
variable {S : Lattice}

/-- The count shell gate `G_j(Σχ)` times the cutoff `θ` of one tag. -/
def shellCut (χ θ : WardPilot.Profile S) (j : ℕ) (i0 : Fin N) : Rep N :=
  mapRep (shellGate j) (shellGate_smooth j).continuous (profileCount χ.val) * SharedWard.tagCut i0 θ.val

def shellCutJet (χ θ : WardPilot.Profile S) (j : ℕ) (i0 : Fin N) :
    Derivatives S (shellCut (N := N) χ θ j i0) :=
  productJet (scalarJet (profileCountJet χ) (shellGate_smooth j)) (SharedWard.tagCutJet i0 θ)

/-- On the plateau of the count profile only the cutoff differentiates. -/
theorem shellCut_plateau (χ θ : WardPilot.Profile S) (j : ℕ) (i0 : Fin N) (a : Fin 3)
    (plateau : ∀ y, (χ.d a y = 0 ∧ χ.dd a y = 0) ∨ (θ.val y = 0 ∧ θ.d a y = 0))
    (q : SectorConfig N) :
    let J := shellCutJet χ θ j i0
    let g := shellGate j (∑ k, χ.val (q k).1)
    J.d i0 a q = g * θ.d a (q i0).1 ∧ J.dd i0 a q = g * θ.dd a (q i0).1 := by
  intro J g
  have first : (profileCountJet (N := N) χ).d i0 a q = χ.d a (q i0).1 := rfl
  have second : (profileCountJet (N := N) χ).dd i0 a q = χ.dd a (q i0).1 := rfl
  obtain hh | hh := plateau (q i0).1 <;>
    simp [J, g, shellCutJet, productJet, scalarJet, first, second, SharedWard.tagCutJet,
      SharedWard.tagCut, mapRep, profileCount_value, hh.1, hh.2]

theorem shellCut_value (χ θ : WardPilot.Profile S) (j : ℕ) (i0 : Fin N) (q : SectorConfig N) :
    shellCut χ θ j i0 q = shellGate j (∑ k, χ.val (q k).1) * θ.val (q i0).1 := by
  simp [shellCut, SharedWard.tagCut, mapRep, profileCount_value]

/-- The cut of the shell-gated physical column is the column multiplied by
the cut shell gate. -/
theorem shellCut_mult (χ θ : WardPilot.Profile S) (j : ℕ) (i0 : Fin N) (u : FermionSpace S N) :
    mult S (SharedWard.tagCut i0 θ.val) (physicalShell S N χ.val j u).val =
      mult S (shellCut χ θ j i0) u.val := by
  apply Lp.ext
  have hs := countMultiplier_ae S χ.val
    ⟨shellGate j, shellProfile_smooth.continuous.comp (continuous_const.add continuous_id |>.div_const _)⟩ u
  filter_upwards [mult_ae S (SharedWard.tagCut i0 θ.val) (physicalShell S N χ.val j u).val,
    mult_ae S (shellCut χ θ j i0) u.val, hs] with q h₁ h₂ h₃
  change (physicalShell S N χ.val j u).val q = ((shellGate j (∑ i, χ.val (q i).1) : ℝ) : ℂ) * u.val q at h₃
  rw [h₁, h₂, h₃, shellCut_value]
  simp only [SharedWard.tagCut, ContinuousMap.coe_mk]
  push_cast; ring

/-- The pure second tag derivative of the cut shell-gated column. -/
theorem shellCut_second (χ θ : WardPilot.Profile S) (j : ℕ) (i0 : Fin N) (a : Fin 3)
    (plateau : ∀ y, (χ.d a y = 0 ∧ χ.dd a y = 0) ∨ (θ.val y = 0 ∧ θ.d a y = 0))
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    ∀ᵐ q ∂fermionConfigMeasure S N,
      WardPilot.second S (mult S (shellCut χ θ j i0) u) i0 a q =
        (shellGate j (∑ k, χ.val (q k).1) : ℂ) *
        ((θ.dd a (q i0).1 : ℂ) * u q + 2 * (θ.d a (q i0).1 : ℂ) * WardPilot.first S u i0 a q +
          (θ.val (q i0).1 : ℂ) * WardPilot.second S u i0 a q) := by
  let G := shellCutJet χ θ j i0
  let f := WardPilot.first S u i0 a
  let g := WardPilot.second S u i0 a
  let x := mult S (G.dd i0 a) u
  let y := mult S (G.d i0 a) f
  let z := mult S (shellCut χ θ j i0) g
  rw [(directional_product S G u hu i0 a).2]
  filter_upwards [Lp.coeFn_add (x + (2:ℂ) • y) z, Lp.coeFn_add x ((2:ℂ) • y), Lp.coeFn_smul (2:ℂ) y,
    mult_ae S (G.dd i0 a) u, mult_ae S (G.d i0 a) f, mult_ae S (shellCut χ θ j i0) g] with
    q hz hy hs hx hd hv
  change (x + (2:ℂ) • y + z) q = _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz hy hs
  rw [hz, hy, hs, show x q = _ from hx, show y q = _ from hd, show z q = _ from hv]
  obtain ⟨h₁, h₂⟩ := shellCut_plateau χ θ j i0 a plateau q
  rw [show G.d i0 a q = _ from h₁, show G.dd i0 a q = _ from h₂, shellCut_value]
  simp only [Complex.ofReal_mul, f, g]
  ring

/-! ## Partition into count shells -/

/-- Pointwise: a covering family of `[0,1]` shell amplitudes with overlap at
most five recovers the cut second derivative from the gated ones. -/
theorem shell_point (G : ℕ → ℝ) (F : Finset ℕ) (cover : ∃ j ∈ F, G j = 1)
    (overlap : ∑ j ∈ F, G j ^ 2 ≤ 5) (t t₁ t₂ : ℝ) (U D H : ℂ) (V : ℕ → ℂ)
    (hV : ∀ j, V j = (G j : ℂ) * ((t₂ : ℂ) * U + 2 * (t₁ : ℂ) * D + (t : ℂ) * H)) :
    t^2 * ‖H‖^2 ≤ 3 * ∑ j ∈ F, ‖V j‖^2 + 15 * (t₂^2 * ‖U‖^2) + 60 * (t₁^2 * ‖D‖^2) := by
  have each (j : ℕ) : G j ^ 2 * (t^2 * ‖H‖^2) ≤
      3 * ‖V j‖^2 + G j ^ 2 * (3 * (t₂^2 * ‖U‖^2) + 12 * (t₁^2 * ‖D‖^2)) := by
    have eq : (G j : ℂ) * (t : ℂ) * H = V j - (G j : ℂ) * (t₂ : ℂ) * U - 2 * ((G j : ℂ) * (t₁ : ℂ)) * D := by
      rw [hV]; ring
    have nb : ‖(G j : ℂ) * (t : ℂ) * H‖ ≤ ‖V j‖ + |G j * t₂| * ‖U‖ + 2 * (|G j * t₁| * ‖D‖) := by
      rw [eq]
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
      · simp [abs_mul]
      · simp [abs_mul]; ring
    have lhs : ‖(G j : ℂ) * (t : ℂ) * H‖ = |G j * t| * ‖H‖ := by simp [abs_mul]
    rw [lhs] at nb
    have sq := pow_le_pow_left₀ (by positivity) nb 2
    have e1 : (|G j * t| * ‖H‖)^2 = G j ^ 2 * (t^2 * ‖H‖^2) := by rw [mul_pow, sq_abs]; ring
    have e2 : (|G j * t₂| * ‖U‖)^2 = G j ^ 2 * (t₂^2 * ‖U‖^2) := by rw [mul_pow, sq_abs]; ring
    have e3 : (|G j * t₁| * ‖D‖)^2 = G j ^ 2 * (t₁^2 * ‖D‖^2) := by rw [mul_pow, sq_abs]; ring
    have three (x y z : ℝ) : (x + y + 2*z)^2 ≤ 3*x^2 + 3*y^2 + 12*z^2 := by
      nlinarith [sq_nonneg (x-y), sq_nonneg (x-2*z), sq_nonneg (y-2*z)]
    have := sq.trans (three _ _ _)
    rw [e1, e2, e3] at this
    linarith
  obtain ⟨j₀, hj₀, one⟩ := cover
  have low : 1 ≤ ∑ j ∈ F, G j ^ 2 := by
    have := Finset.single_le_sum (f := fun j => G j ^ 2) (fun j _ => sq_nonneg (G j)) hj₀
    simpa [one] using this
  have sum := Finset.sum_le_sum fun j (_ : j ∈ F) => each j
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at sum
  have hX : 0 ≤ t^2 * ‖H‖^2 := by positivity
  have hY : 0 ≤ 3 * (t₂^2 * ‖U‖^2) + 12 * (t₁^2 * ‖D‖^2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right low hX, mul_le_mul_of_nonneg_right overlap hY]

theorem shellGate_nonneg (j : ℕ) (m : ℝ) : 0 ≤ shellGate j m := (shellProfile_range _).1

theorem shell_overlap {m : ℝ} (hm : 0 ≤ m) (F : Finset ℕ) : ∑ j ∈ F, shellGate j m ^ 2 ≤ 5 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (padded_sum_le hm F)
  by_cases h : padded j m
  · simp only [h, ite_true]
    exact pow_le_one₀ (shellGate_nonneg j m) (shellProfile_range _).2
  · simp only [h, ite_false, shellGate_off h]; norm_num

theorem shell_cover {m : ℝ} (hm : 0 ≤ m) {K : ℕ} (hK : m ≤ K) :
    ∃ j ∈ Finset.range (2*K+2), shellGate j m = 1 := by
  obtain ⟨j, hj⟩ := shellGate_covers hm
  refine ⟨j, Finset.mem_range.mpr ?_, hj⟩
  have pad : padded j m := by
    by_contra h
    rw [shellGate_off h] at hj
    norm_num at hj
  have h2 : (2:ℝ)^j ≤ 2*K+2 := by linarith [pad.1]
  have h3 : 2^j ≤ 2*K+2 := by exact_mod_cast h2
  exact lt_of_lt_of_le j.lt_two_pow_self h3

end Gate

section Tag
variable {S : Lattice}

private theorem bounded_sq_integrable (f : C(Cell,ℝ)) (i0 : Fin N) (w : SpaceSpinL2 S N) :
    Integrable (fun q : SectorConfig N => f (q i0).1 ^ 2 * ‖w q‖^2) (fermionConfigMeasure S N) := by
  have hx : Integrable (fun q => ‖w q‖^2) (fermionConfigMeasure S N) := (Lp.memLp _).norm.integrable_sq
  have meas : Measurable (fun q : SectorConfig N => f (q i0).1 ^ 2) :=
    (f.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i0))).pow_const 2
  exact hx.bdd_mul meas.aestronglyMeasurable (c := ‖f‖^2) (.of_forall fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (q i0).1) 2)

/-- **Shell partition of one cut tag Hessian.** For a physical `H²` column,
a count profile with values in `[0,1]` and a cutoff inside its plateau, the
cut second derivative of one tag is paid by the cut second derivatives of
the shell-gated columns and the two cutoff derivative costs. -/
theorem tag_cut_shells (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (χ θ : WardPilot.Profile S) (χr : ∀ x, χ.val x ∈ Icc (0:ℝ) 1) (i0 : Fin N) (a : Fin 3)
    (plateau : ∀ y, (χ.d a y = 0 ∧ χ.dd a y = 0) ∨ (θ.val y = 0 ∧ θ.d a y = 0)) :
    (∫ q, θ.val (q i0).1 ^ 2 * ‖WardPilot.second S u i0 a q‖^2 ∂fermionConfigMeasure S N) ≤
      3 * ∑ j ∈ Finset.range (2*N+2), ‖WardPilot.second S (mult S (shellCut χ θ j i0) u) i0 a‖^2 +
      15 * (∫ q, θ.dd a (q i0).1 ^ 2 * ‖u q‖^2 ∂fermionConfigMeasure S N) +
      60 * (∫ q, θ.d a (q i0).1 ^ 2 * ‖WardPilot.first S u i0 a q‖^2 ∂fermionConfigMeasure S N) := by
  let μ := fermionConfigMeasure S N
  let F := Finset.range (2*N+2)
  let V (j : ℕ) := WardPilot.second S (mult S (shellCut χ θ j i0) u) i0 a
  have hV := (ae_all_iff (ι := ℕ)).mpr fun j => shellCut_second χ θ j i0 a plateau u hu
  have point : ∀ᵐ q ∂μ, θ.val (q i0).1 ^ 2 * ‖WardPilot.second S u i0 a q‖^2 ≤
      3 * ∑ j ∈ F, ‖V j q‖^2 + 15 * (θ.dd a (q i0).1 ^ 2 * ‖u q‖^2) +
        60 * (θ.d a (q i0).1 ^ 2 * ‖WardPilot.first S u i0 a q‖^2) := by
    filter_upwards [hV] with q hq
    let m := ∑ k, χ.val (q k).1
    have hm : 0 ≤ m := Finset.sum_nonneg fun k _ => (χr _).1
    have hK : m ≤ N := by
      have := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => (χr (q k).1).2
      simpa using this
    exact shell_point (fun j => shellGate j m) F (shell_cover hm hK) (shell_overlap hm F)
      _ _ _ _ _ _ (fun j => V j q) (fun j => hq j)
  have i1 : Integrable (fun q => ∑ j ∈ F, ‖V j q‖^2) μ :=
    integrable_finsetSum F fun j _ => (Lp.memLp (V j)).norm.integrable_sq
  have i2 := bounded_sq_integrable (θ.dd a) i0 u
  have i3 := bounded_sq_integrable (θ.d a) i0 (WardPilot.first S u i0 a)
  refine (integral_mono_of_nonneg (.of_forall fun q => by positivity)
    (((i1.const_mul 3).add (i2.const_mul 15)).add (i3.const_mul 60)) point).trans (le_of_eq ?_)
  rw [integral_add' ((i1.const_mul 3).add (i2.const_mul 15)) (i3.const_mul 60),
    integral_add' (i1.const_mul 3) (i2.const_mul 15)]
  rw [integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum F fun j _ => (Lp.memLp (V j)).norm.integrable_sq]
  simp only [TaggedHessian.squared_norm_integral, V]
  rfl

theorem second_window_perm (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) (alt : u ∈ FermionSpace S N)
    (a : Fin 3) (F : Cell → ℝ) (i k : Fin N) :
    (∫ q, F (q i).1 * ‖WardPilot.second S u i a q‖^2 ∂fermionConfigMeasure S N) =
      ∫ q, F (q k).1 * ‖WardPilot.second S u k a q‖^2 ∂fermionConfigMeasure S N :=
  tag_window_perm S alt (fun i => WardPilot.second S u i a)
    (fun p => (Complex.I * (S.momentum 0 p a : ℂ)) * (Complex.I * (S.momentum 0 p a : ℂ)))
    (fun i s n => GateKinetic.second_coefficient S u hu i a s n) F i k

theorem first_window_perm (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) (alt : u ∈ FermionSpace S N)
    (a : Fin 3) (F : Cell → ℝ) (i k : Fin N) :
    (∫ q, F (q i).1 * ‖WardPilot.first S u i a q‖^2 ∂fermionConfigMeasure S N) =
      ∫ q, F (q k).1 * ‖WardPilot.first S u k a q‖^2 ∂fermionConfigMeasure S N :=
  tag_window_perm S alt (fun i => WardPilot.first S u i a)
    (fun p => Complex.I * (S.momentum 0 p a : ℂ))
    (fun i s n => SharedWard.first_coefficient S u hu i a s n) F i k

theorem mass_window_perm (u : SpaceSpinL2 S N) (alt : u ∈ FermionSpace S N)
    (F : Cell → ℝ) (i k : Fin N) :
    (∫ q, F (q i).1 * ‖u q‖^2 ∂fermionConfigMeasure S N) =
      ∫ q, F (q k).1 * ‖u q‖^2 ∂fermionConfigMeasure S N :=
  tag_window_perm S alt (fun _ => u) (fun _ => 1) (fun _ _ _ => (one_mul _).symm) F i k

theorem sum_window_perm {f : Fin N → ℝ} (h : ∀ i k, f i = f k) (k : Fin N) :
    ∑ i, f i = N * f k := by
  rw [Finset.sum_congr rfl fun i _ => h i k]; simp

/-- **Kinematic bound for one physical column (H1).** The core window
Hessian of all tags of a physical fermion `H²` column is at most three times
the particle number times the cut Hessians of the shell-gated columns at the
first tag, plus the two cutoff derivative costs at all tags. -/
theorem window_column_shells (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) (alt : u ∈ FermionSpace S N)
    (hN : 1 ≤ N) (χ θ : WardPilot.Profile S) (χr : ∀ x, χ.val x ∈ Icc (0:ℝ) 1)
    (plateau : ∀ a y, (χ.d a y = 0 ∧ χ.dd a y = 0) ∨ (θ.val y = 0 ∧ θ.d a y = 0))
    (W : Cell → ℝ) (Wr : ∀ x, W x ∈ Icc (0:ℝ) 1) (z : Cell)
    (dom : ∀ x, W (z - x) ≤ θ.val x ^ 2) :
    (∑ i, ∑ a, ∫ q, W (z - (q i).1) * ‖WardPilot.second S u i a q‖^2 ∂fermionConfigMeasure S N) ≤
      3 * ∑ j ∈ Finset.range (2*N+2), ((N:ℝ) * ∑ a,
        ‖WardPilot.second S (mult S (shellCut χ θ j ⟨0, hN⟩) u) ⟨0, hN⟩ a‖^2) +
      ∑ a, (15 * ∑ i, (∫ q, θ.dd a (q i).1 ^ 2 * ‖u q‖^2 ∂fermionConfigMeasure S N) +
        60 * ∑ i, (∫ q, θ.d a (q i).1 ^ 2 * ‖WardPilot.first S u i a q‖^2 ∂fermionConfigMeasure S N)) := by
  let i0 : Fin N := ⟨0, hN⟩
  let μ := fermionConfigMeasure S N
  have mono (i : Fin N) (a : Fin 3) :
      (∫ q, W (z - (q i).1) * ‖WardPilot.second S u i a q‖^2 ∂μ) ≤
        ∫ q, θ.val (q i).1 ^ 2 * ‖WardPilot.second S u i a q‖^2 ∂μ :=
    integral_mono_of_nonneg (.of_forall fun q => mul_nonneg (Wr _).1 (sq_nonneg _))
      (bounded_sq_integrable θ.val i _)
      (.of_forall fun q => mul_le_mul_of_nonneg_right (dom _) (sq_nonneg _))
  have step1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => mono i a
  refine step1.trans ?_
  rw [Finset.sum_comm]
  have perm2 (a : Fin 3) := sum_window_perm (f := fun i =>
    ∫ q, θ.val (q i).1 ^ 2 * ‖WardPilot.second S u i a q‖^2 ∂μ)
    (fun i k => second_window_perm u hu alt a (fun x => θ.val x ^ 2) i k) i0
  have perm1 (a : Fin 3) := sum_window_perm (f := fun i =>
    ∫ q, θ.d a (q i).1 ^ 2 * ‖WardPilot.first S u i a q‖^2 ∂μ)
    (fun i k => first_window_perm u hu.memH1 alt a (fun x => θ.d a x ^ 2) i k) i0
  have perm0 (a : Fin 3) := sum_window_perm (f := fun i =>
    ∫ q, θ.dd a (q i).1 ^ 2 * ‖u q‖^2 ∂μ)
    (fun i k => mass_window_perm u alt (fun x => θ.dd a x ^ 2) i k) i0
  let F := Finset.range (2*N+2)
  let V (j : ℕ) (a : Fin 3) := ‖WardPilot.second S (mult S (shellCut χ θ j i0) u) i0 a‖^2
  let Y (i : Fin N) (a : Fin 3) := ∫ q, θ.dd a (q i).1 ^ 2 * ‖u q‖^2 ∂μ
  let Z (i : Fin N) (a : Fin 3) := ∫ q, θ.d a (q i).1 ^ 2 * ‖WardPilot.first S u i a q‖^2 ∂μ
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  calc (∑ a, ∑ i, ∫ q, θ.val (q i).1 ^ 2 * ‖WardPilot.second S u i a q‖^2 ∂μ)
      = ∑ a, (N:ℝ) * ∫ q, θ.val (q i0).1 ^ 2 * ‖WardPilot.second S u i0 a q‖^2 ∂μ :=
        Finset.sum_congr rfl fun a _ => perm2 a
    _ ≤ ∑ a, (N:ℝ) * (3 * ∑ j ∈ F, V j a + 15 * Y i0 a + 60 * Z i0 a) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (tag_cut_shells u hu χ θ χr i0 a (plateau a)) hN0
    _ = ∑ a, (3 * ((N:ℝ) * ∑ j ∈ F, V j a) + (15 * ∑ i, Y i a + 60 * ∑ i, Z i a)) :=
        Finset.sum_congr rfl fun a _ => by
          rw [show (∑ i, Y i a) = _ from perm0 a, show (∑ i, Z i a) = _ from perm1 a]; ring
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]

end Tag

/-! ## Cost terms against the count-weighted kinetic energy and the moment -/

section Costs
variable {S : Lattice}

theorem pair_self (w : C(SectorConfig N, ℝ)) (v : SpaceSpinL2 S N) :
    WardPilot.pair S w v v = ∫ q, w q * ‖v q‖^2 ∂fermionConfigMeasure S N := by
  let μ := fermionConfigMeasure S N
  let wc : C(SectorConfig N, ℂ) := ⟨fun q => (w q : ℂ), Complex.continuous_ofReal.comp w.continuous⟩
  let W := ContinuousMap.toLp (E := ℂ) ∞ μ ℂ wc
  let M := (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 W
  change (inner ℂ v (M v)).re = _
  rw [L2.inner_def]
  calc
    _ = ∫ q, (inner ℂ (v q) (M v q)).re ∂μ := (integral_re (L2.integrable_inner (𝕜 := ℂ) v (M v))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) W v,
        ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ wc] with q hm hw
      change (M v) q = W q * v q at hm
      rw [RCLike.inner_apply', hm, hw]
      change ((starRingEnd ℂ) (v q) * ((w q : ℂ) * v q)).re = _
      rw [mul_left_comm, Complex.conj_mul']
      norm_cast

theorem weight_lower (η χ : C(Cell, ℝ)) (hη : ∀ x, 0 ≤ η x) (hχ : ∀ x, 0 ≤ χ x) (k : ℕ) (i : Fin N)
    (q : SectorConfig N) : η (q i).1 ≤ WardPilot.weight η χ k i q := by
  have e : WardPilot.weight η χ k i q = η (q i).1 * (1 + ∑ m, χ (q m).1)^(k+2) := by
    simp only [WardPilot.weight, WardPilot.countBase, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.sum_apply]
    rfl
  rw [e]
  have : 1 ≤ (1 + ∑ m, χ (q m).1)^(k+2) :=
    one_le_pow₀ (by linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => hχ (q m).1])
  nlinarith [hη (q i).1]

theorem patchN_eq (U : Set Cell) (q : SectorConfig N) :
    WardPilot.patchN U q = ∑ i, U.indicator 1 (q i).1 := by
  classical
  simp [WardPilot.patchN, regionTagCount, Set.indicator_apply, Finset.sum_boole]

/-- The kinetic cutoff cost is paid by the count-weighted kinetic energy when
the squared cutoff derivative is dominated by the profile. -/
theorem kinetic_cost_le (u : SpaceSpinL2 S N) (θ : WardPilot.Profile S) (η χ : C(Cell, ℝ))
    (hη : ∀ x, 0 ≤ η x) (hχ : ∀ x, 0 ≤ χ x) (k : ℕ) {Bd : ℝ} (hB : 0 ≤ Bd)
    (dom : ∀ a x, θ.d a x ^ 2 ≤ Bd * η x) :
    (∑ a, ∑ i, ∫ q, θ.d a (q i).1 ^ 2 * ‖WardPilot.first S u i a q‖^2 ∂fermionConfigMeasure S N) ≤
      Bd * WardPilot.weightedKinetic S η χ k u := by
  unfold WardPilot.weightedKinetic
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [pair_self, ← integral_const_mul]
  have hw : Integrable (fun q => WardPilot.weight η χ k i q * ‖WardPilot.first S u i a q‖^2)
      (fermionConfigMeasure S N) :=
    ((Lp.memLp _).norm.integrable_sq).bdd_mul (WardPilot.weight η χ k i).continuous.aestronglyMeasurable
      (c := ‖WardPilot.weight η χ k i‖) (.of_forall fun q => (WardPilot.weight η χ k i).norm_coe_le_norm q)
  refine integral_mono_of_nonneg (.of_forall fun q => by positivity) (hw.const_mul Bd)
    (.of_forall fun q => ?_)
  have h1 := dom a (q i).1
  have h2 := weight_lower η χ hη hχ k i q
  calc θ.d a (q i).1 ^ 2 * ‖WardPilot.first S u i a q‖^2
      ≤ (Bd * η (q i).1) * ‖WardPilot.first S u i a q‖^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ ≤ (Bd * WardPilot.weight η χ k i q) * ‖WardPilot.first S u i a q‖^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hB) (sq_nonneg _)
    _ = _ := by ring

/-- The mass cutoff cost is paid by the count moment of the window. -/
theorem mass_cost_le (u : SpaceSpinL2 S N) (θ : WardPilot.Profile S) (U : Set Cell) (hU : MeasurableSet U)
    (m : ℕ) (hm : 1 ≤ m) {Bd : ℝ} (hB : 0 ≤ Bd)
    (dom : ∀ a x, θ.dd a x ^ 2 ≤ Bd * U.indicator 1 x) :
    (∑ a, ∑ i, ∫ q, θ.dd a (q i).1 ^ 2 * ‖u q‖^2 ∂fermionConfigMeasure S N) ≤
      3 * Bd * WardPilot.moment S U m u := by
  classical
  have each (a : Fin 3) : (∑ i, ∫ q, θ.dd a (q i).1 ^ 2 * ‖u q‖^2 ∂fermionConfigMeasure S N) ≤
      Bd * WardPilot.moment S U m u := by
    rw [← integral_finsetSum _ fun i _ => bounded_sq_integrable (θ.dd a) i u]
    unfold WardPilot.moment
    rw [← integral_const_mul]
    have hp (q : SectorConfig N) : 0 ≤ WardPilot.patchN U q := by
      rw [patchN_eq]; exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hpm : Measurable (WardPilot.patchN (N := N) U) := by
      have : WardPilot.patchN (N := N) U = fun q => ∑ i, U.indicator 1 (q i).1 :=
        funext (patchN_eq U)
      rw [this]
      exact Finset.measurable_sum _ fun i _ =>
        (measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))
    have bnd (q : SectorConfig N) : (1 + WardPilot.patchN U q)^m ≤ (1 + N)^m := by
      apply pow_le_pow_left₀ (by linarith [hp q])
      have : WardPilot.patchN U q ≤ N := by
        rw [patchN_eq]
        calc _ ≤ ∑ _i : Fin N, (1:ℝ) := Finset.sum_le_sum fun i _ =>
              Set.indicator_le_self' (fun _ _ => zero_le_one) _
          _ = N := by simp
      linarith
    have hint : Integrable (fun q => (1 + WardPilot.patchN U q)^m * ‖u q‖^2) (fermionConfigMeasure S N) :=
      ((Lp.memLp u).norm.integrable_sq).bdd_mul ((hpm.const_add 1).pow_const m).aestronglyMeasurable
        (c := (1+N)^m) (.of_forall fun q => by
          rw [Real.norm_of_nonneg (by have := hp q; positivity)]; exact bnd q)
    refine integral_mono_of_nonneg (.of_forall fun q => Finset.sum_nonneg fun i _ => by positivity)
      (hint.const_mul Bd) (.of_forall fun q => ?_)
    dsimp only
    rw [← Finset.sum_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc (∑ i, θ.dd a (q i).1 ^ 2) ≤ ∑ i, Bd * U.indicator 1 (q i).1 :=
          Finset.sum_le_sum fun i _ => dom a _
      _ = Bd * WardPilot.patchN U q := by
          rw [← Finset.mul_sum, patchN_eq]
      _ ≤ Bd * (1 + WardPilot.patchN U q)^m := by
          apply mul_le_mul_of_nonneg_left _ hB
          have h1 : WardPilot.patchN U q ≤ 1 + WardPilot.patchN U q := by linarith
          exact h1.trans (le_self_pow₀ (by linarith [hp q]) (by omega))
  calc _ ≤ ∑ _a : Fin 3, Bd * WardPilot.moment S U m u := Finset.sum_le_sum fun a _ => each a
    _ = _ := by simp; ring

end Costs

/-! ## The physical count profiles about a centre -/

section Geometry

theorem axisDeriv_of_eventuallyConst {g : Phys → ℝ} {p : Phys} {c : ℝ}
    (h : g =ᶠ[nhds p] fun _ => c) (j : Fin 3) : axisDeriv g j p = 0 := by
  unfold axisDeriv; rw [h.fderiv_eq]; simp

theorem ballCount_flat (y : Phys) {a : ℝ} (ha : 0 < a) {p : Phys} (hp : p ∈ ball y a) (j : Fin 3) :
    axisDeriv (ballCount y a) j p = 0 ∧ axisDeriv (axisDeriv (ballCount y a) j) j p = 0 := by
  have ev (x : Phys) (hx : x ∈ ball y a) : ballCount y a =ᶠ[nhds x] fun _ => 1 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun w hw =>
      ballCount_plateau y ha (ball_subset_closedBall hw)
  refine ⟨axisDeriv_of_eventuallyConst (ev p hp) j, axisDeriv_of_eventuallyConst (c := 0) ?_ j⟩
  exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) fun x hx => axisDeriv_of_eventuallyConst (ev x hx) j

theorem ballCount_pos_mass {b : ℝ} (hb : 0 < b) : 0 < ∫ x, ballCount (0:Phys) b x := by
  have cs : HasCompactSupport (ballCount (0:Phys) b) :=
    (isCompact_closedBall (0:Phys) (2*b)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support 0 hb)
  refine (ballCount_smooth 0 b).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero cs
    (fun x => (ballCount_range _ _ x).1) (x := 0) ?_
  rw [ballCount_plateau 0 hb (mem_closedBall_self hb.le)]; norm_num

/-- The geometry of the shell kinematics on one physical window: the count
profile `χ` of radius `a`, the cutoff `θ` of radius `a/4` inside its
plateau, and the core window of radius `a/16` reflected through the centre. -/
theorem window_geometry (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) {Bθ : ℝ} (hBθ : 0 ≤ Bθ)
    (bound : ∀ (x : Phys) (j : Fin 3), |axisDeriv (ballCount y (a/4)) j x| ≤ Bθ ∧
      |axisDeriv (axisDeriv (ballCount y (a/4)) j) j x| ≤ Bθ) :
    let χ := physicalCountProfile S y ha
    let θ := physicalCountProfile S y (show 0 < a/4 by positivity)
    (∀ x, χ.val x ∈ Icc (0:ℝ) 1) ∧
    (∀ j x, (χ.d j x = 0 ∧ χ.dd j x = 0) ∨ (θ.val x = 0 ∧ θ.d j x = 0)) ∧
    (∀ j x, θ.d j x ^ 2 ≤ Bθ^2 * χ.val x) ∧
    (∀ j x, θ.dd j x ^ 2 ≤ Bθ^2 * (countWindow S y a).indicator 1 x) ∧
    (∀ x, collarWindow S (a/16) (greenProjection S y - x) ≤ θ.val x ^ 2) := by
  intro χ θ
  have ha4 : 0 < a/4 := by positivity
  obtain ⟨_, L, _, left, _⟩ := BlobBudget.windowGate_lift S y (by linarith : 0 ≤ 2*a) fit
  have left' : ∀ x ∈ closedBall y (2*(a/4)), L (greenProjection S x) = x :=
    fun x hx => left x (closedBall_subset_closedBall (by linarith) hx)
  have cχ (t : Cell) (j : Fin 3) := countProfile_chart S y ha L left t j
  have cθ (t : Cell) (j : Fin 3) := countProfile_chart S y ha4 L left' t j
  let V := greenProjection S '' closedBall y (2*(a/4))
  have inner (p : Phys) (hp : p ∈ closedBall y (2*(a/4))) :
      greenProjection S p ∈ greenProjection S '' closedBall y (2*a) ∧ p ∈ ball y a ∧
        p ∈ closedBall y a ∧ p ∈ closedBall y (2*a) := by
    rw [mem_closedBall] at hp
    refine ⟨mem_image_of_mem _ (mem_closedBall.mpr (by linarith)), mem_ball.mpr (by linarith),
      mem_closedBall.mpr (by linarith), mem_closedBall.mpr (by linarith)⟩
  have outside (x : Cell) (hx : x ∉ V) (j : Fin 3) : θ.val x = 0 ∧ θ.d j x = 0 ∧ θ.dd j x = 0 := by
    obtain ⟨h0, h1, h2⟩ := cθ x j
    exact ⟨by rw [h0, indicator_of_notMem hx], by rw [h1, indicator_of_notMem hx],
      by rw [h2, indicator_of_notMem hx]⟩
  have dbd (x : Cell) (j : Fin 3) : |θ.d j x| ≤ Bθ ∧ |θ.dd j x| ≤ Bθ := by
    obtain ⟨_, h1, h2⟩ := cθ x j
    rw [h1, h2]
    by_cases m : x ∈ V
    · rw [indicator_of_mem m, indicator_of_mem m]; exact bound _ j
    · rw [indicator_of_notMem m, indicator_of_notMem m, abs_zero]; exact ⟨hBθ, hBθ⟩
  have χrange (x : Cell) : χ.val x ∈ Icc (0:ℝ) 1 := by
    rw [(cχ x 0).1]
    by_cases m : x ∈ greenProjection S '' closedBall y (2*a)
    · rw [indicator_of_mem m]; exact ballCount_range _ _ _
    · rw [indicator_of_notMem m]; exact ⟨le_rfl, zero_le_one⟩
  refine ⟨χrange, fun j x => ?_, fun j x => ?_, fun j x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ V
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨m, b, _, _⟩ := inner p hp
      left
      obtain ⟨_, h1, h2⟩ := cχ (greenProjection S p) j
      rw [h1, h2, indicator_of_mem m, indicator_of_mem m, left p (inner p hp).2.2.2]
      exact ballCount_flat y ha b j
    · right; exact ⟨(outside x hx j).1, (outside x hx j).2.1⟩
  · by_cases hx : x ∈ V
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨m, _, c, d⟩ := inner p hp
      have one : χ.val (greenProjection S p) = 1 := by
        rw [(cχ _ 0).1, indicator_of_mem m, left p d, ballCount_plateau y ha c]
      rw [one, mul_one, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (dbd _ j).1 2
    · rw [(outside x hx j).2.1]
      simpa using mul_nonneg (sq_nonneg Bθ) (χrange x).1
  · by_cases hx : x ∈ V
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨m, _, _, _⟩ := inner p hp
      rw [show countWindow S y a = greenProjection S '' closedBall y (2*a) from rfl,
        indicator_of_mem m, Pi.one_apply, mul_one, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (dbd _ j).2 2
    · rw [(outside x hx j).2.2]
      have : (0:ℝ) ≤ (countWindow S y a).indicator 1 x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
      simpa using mul_nonneg (sq_nonneg Bθ) this
  · -- the reflected core lies in the plateau of the cutoff
    have fit0 : 2*(2*(a/16)) < greenInjectivityRadius S := by linarith
    have hb : 0 < 2*(a/16) := by positivity
    obtain ⟨_, L0, _, left0, _⟩ := BlobBudget.windowGate_lift S 0 (by linarith : 0 ≤ 2*(2*(a/16))) fit0
    have val := chart_periodized S L0 left0 (ballCount_support (0:Phys) hb) (greenProjection S y - x)
    change periodizedSmear S (ballCount 0 (2*(a/16))) (greenProjection S y - x) ≤ _
    rw [val]
    by_cases hw : greenProjection S y - x ∈ greenProjection S '' closedBall 0 (2*(2*(a/16)))
    · obtain ⟨p, hp, hpx⟩ := hw
      have hx : x = greenProjection S (y - p) := by
        rw [greenProjection_sub, hpx]; abel
      have near : y - p ∈ closedBall y (a/4) := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        have := mem_closedBall.mp hp
        rw [dist_zero_right] at this
        linarith
      have far : y - p ∈ closedBall y (2*(a/4)) := closedBall_subset_closedBall (by linarith) near
      have one : θ.val x = 1 := by
        rw [hx, (cθ _ 0).1, indicator_of_mem (mem_image_of_mem _ far), left' _ far,
          ballCount_plateau y ha4 near]
      rw [one, one_pow, indicator_of_mem (show greenProjection S y - x ∈
        greenProjection S '' closedBall 0 (2*(2*(a/16))) from ⟨p, hp, hpx⟩)]
      exact (ballCount_range _ _ _).2
    · rw [indicator_of_notMem hw]; exact sq_nonneg _

end Geometry

theorem weightedKinetic_nonneg {S : Lattice} (u : SpaceSpinL2 S N) (η χ : C(Cell, ℝ))
    (hη : ∀ x, 0 ≤ η x) (hχ : ∀ x, 0 ≤ χ x) (k : ℕ) : 0 ≤ WardPilot.weightedKinetic S η χ k u :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => by
    rw [pair_self]
    exact integral_nonneg fun q =>
      mul_nonneg ((hη _).trans (weight_lower η χ hη hχ k i q)) (sq_nonneg _)

theorem moment_nonneg {S : Lattice} (U : Set Cell) (m : ℕ) (u : SpaceSpinL2 S N) :
    0 ≤ WardPilot.moment S U m u := by
  unfold WardPilot.moment
  refine integral_nonneg fun q => mul_nonneg (pow_nonneg ?_ _) (sq_nonneg _)
  rw [patchN_eq]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) (s := U) (f := (1 : Cell → ℝ)) (q i).1]

end TaggedHessian

open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- **Kinematic step (H1) on the Gibbs columns.** On the physical window of
radius `a` about `y`, the core window Hessian of every finite truncation of
the actual Gibbs columns is at most three times the Gibbs average, summed
over count shells, of the particle number times the cut Hessian of the
first tag of the shell-gated column, plus `105 Bθ²` times the count-weighted
kinetic energy and count moment of the window. -/
theorem GibbsCell.window_shell_kinematics (B : GibbsCell M β l hl) (hN : 1 ≤ N) (y : Phys)
    {a : ℝ} (ha : 0 < a) (fit : 2*a < greenInjectivityRadius S) {Bθ : ℝ} (hBθ : 0 ≤ Bθ)
    (bound : ∀ (x : Phys) (j : Fin 3), |axisDeriv (ballCount y (a/4)) j x| ≤ Bθ ∧
      |axisDeriv (axisDeriv (ballCount y (a/4)) j) j x| ≤ Bθ) (k J : ℕ) :
    let χ := physicalCountProfile S y ha
    let θ := physicalCountProfile S y (show 0 < a/4 by positivity)
    let p := canonicalGibbs B.levels
    windowHessian S (Finset.range J) p B.ψ (collarWindow S (a/16)) (greenProjection S y) ≤
      3 * ∑ j ∈ Finset.range (2*N+2), ∑ t ∈ Finset.range J, p t * (((N:ℕ):ℝ) * ∑ e,
        ‖WardPilot.second S (mult S (SharedWard.tagCut ⟨0, hN⟩ θ.val)
          (physicalShell S N χ.val j (B.fermionKet t)).val) ⟨0, hN⟩ e‖^2) +
      105 * Bθ^2 * ∑ t ∈ Finset.range J, p t *
        (WardPilot.weightedKinetic S χ.val χ.val k (B.ψ t) +
          WardPilot.moment S (countWindow S y a) (2*(k+2)+1) (B.ψ t)) := by
  intro χ θ p
  obtain ⟨χr, plateau, dθ, ddθ, dom⟩ := window_geometry S y ha fit hBθ bound
  have fit0 : 2*(2*(a/16)) < greenInjectivityRadius S := by linarith
  obtain ⟨_, Wr, _, _⟩ := collarWindow_props S (show 0 < a/16 by positivity) fit0
  let i0 : Fin N := ⟨0, hN⟩
  let F := Finset.range (2*N+2)
  let V (t j : ℕ) := ((N:ℕ):ℝ) * ∑ e, ‖WardPilot.second S (mult S (SharedWard.tagCut i0 θ.val)
          (physicalShell S N χ.val j (B.fermionKet t)).val) i0 e‖^2
  let WK (t : ℕ) := WardPilot.weightedKinetic S χ.val χ.val k (B.ψ t)
  let Mo (t : ℕ) := WardPilot.moment S (countWindow S y a) (2*(k+2)+1) (B.ψ t)
  have χ0 (x : Cell) : 0 ≤ χ.val x := (χr x).1
  have col (t : ℕ) : (∑ i, ∑ e, ∫ q, collarWindow S (a/16) (greenProjection S y - (q i).1) *
      ‖WardPilot.second S (B.ψ t) i e q‖^2 ∂fermionConfigMeasure S N) ≤
      3 * ∑ j ∈ F, V t j + 105 * Bθ^2 * (WK t + Mo t) := by
    have h := window_column_shells (B.ψ t) (B.graph t) (B.donorKets_fermionic t) hN χ θ χr plateau
      (collarWindow S (a/16)) Wr (greenProjection S y) dom
    have hk := kinetic_cost_le (B.ψ t) θ χ.val χ.val χ0 χ0 k (sq_nonneg Bθ) dθ
    have hm := mass_cost_le (B.ψ t) θ (countWindow S y a) (measurableSet_radialCoreBall S y (2*a))
      (2*(k+2)+1) (by omega) (sq_nonneg Bθ) ddθ
    have eV (j : ℕ) : V t j = ((N:ℕ):ℝ) * ∑ e,
        ‖WardPilot.second S (mult S (shellCut χ θ j i0) (B.ψ t)) i0 e‖^2 := by
      simp only [V, shellCut_mult χ θ j i0 (B.fermionKet t)]
      rfl
    have hWK : 0 ≤ WK t := weightedKinetic_nonneg _ _ _ χ0 χ0 k
    have hMo : 0 ≤ Mo t := moment_nonneg _ _ _
    have split : (∑ e : Fin 3, (15 * ∑ i, (∫ q, θ.dd e (q i).1 ^ 2 * ‖(B.ψ t) q‖^2 ∂fermionConfigMeasure S N) +
        60 * ∑ i, (∫ q, θ.d e (q i).1 ^ 2 * ‖WardPilot.first S (B.ψ t) i e q‖^2 ∂fermionConfigMeasure S N))) =
        15 * (∑ e : Fin 3, ∑ i, ∫ q, θ.dd e (q i).1 ^ 2 * ‖(B.ψ t) q‖^2 ∂fermionConfigMeasure S N) +
        60 * (∑ e : Fin 3, ∑ i, ∫ q, θ.d e (q i).1 ^ 2 * ‖WardPilot.first S (B.ψ t) i e q‖^2
          ∂fermionConfigMeasure S N) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [split] at h
    have e3 : (∑ j ∈ F, V t j) = ∑ j ∈ F, ((N:ℕ):ℝ) * ∑ e,
        ‖WardPilot.second S (mult S (shellCut χ θ j i0) (B.ψ t)) i0 e‖^2 :=
      Finset.sum_congr rfl fun j _ => eV j
    rw [e3]
    have p1 : 0 ≤ Bθ^2 * WK t := mul_nonneg (sq_nonneg _) hWK
    have p2 : 0 ≤ Bθ^2 * Mo t := mul_nonneg (sq_nonneg _) hMo
    change _ ≤ Bθ^2 * WK t at hk
    change _ ≤ 3 * Bθ^2 * Mo t at hm
    linarith
  unfold windowHessian
  calc (∑ t ∈ Finset.range J, p t * ∑ i, ∑ e, ∫ q, collarWindow S (a/16) (greenProjection S y - (q i).1) *
        ‖WardPilot.second S (B.ψ t) i e q‖^2 ∂fermionConfigMeasure S N)
      ≤ ∑ t ∈ Finset.range J, p t * (3 * ∑ j ∈ F, V t j + 105 * Bθ^2 * (WK t + Mo t)) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (col t) (canonicalGibbs_pos _ _).le
    _ = 3 * ∑ j ∈ F, ∑ t ∈ Finset.range J, p t * V t j +
          105 * Bθ^2 * ∑ t ∈ Finset.range J, p t * (WK t + Mo t) := by
        rw [Finset.sum_comm (s := F), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring

end ThermalCrystals.PhysicalBoundary
