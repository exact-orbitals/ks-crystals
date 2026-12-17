import ThermalCrystals.OrientedWardIncrement
import ThermalCrystals.Uniqueness.Fourier
import ThermalCrystals.GibbsTrialPartition

/-! # Finite-volume Coulomb graph domain for bounded trial functions -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary

/-- The weak Green law supplies square integrability for the actual
representative. The oriented-Ward continuous-test comparison and
accepted L¹ uniqueness transfer it from the Riesz–Fischer witness. -/
theorem periodicGreen_memLp_two {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) :
    MemLp G 2 μcell := by
  obtain ⟨H,hH,h₂,_⟩ := periodicGreen_exists S
  have eqn := Uniqueness.ae_zero_of_continuous_pairings (hG.1.sub hH.1).ofReal (fun g hg => by
    have he := continuous_green_test hG hH hg
    simp only [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos S).le, smul_eq_mul] at he
    have hi (K : Cell → ℝ) (hk : Integrable K μcell) : Integrable (fun x => g x*K x) μcell :=
      hk.bdd_mul hg.aestronglyMeasurable (ae_of_all _ fun x => (ContinuousMap.mk g hg).norm_coe_le_norm x)
    have hz : (∫ x, g x*(G x-H x) ∂μcell) = 0 := by
      simp_rw [mul_sub]
      rw [integral_sub (hi G hG.1) (hi H hH.1), sub_eq_zero]
      simpa only [mul_comm (g _)] using mul_left_cancel₀ (vol_pos S).ne' he
    change (∫ x, g x • ((G x-H x : ℝ) : ℂ) ∂μcell) = 0
    simpa only [Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal,
      Complex.ofReal_zero] using congrArg Complex.ofReal hz)
  apply h₂.ae_eq
  filter_upwards [eqn] with x hx
  change ((G x-H x : ℝ) : ℂ) = 0 at hx
  exact (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hx)).symm

private theorem map_param_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (ξ : Measure Z) (f : X × Y → Z) (hf : Measurable f)
    (hy : ∀ y, μ.map (fun x => f (x,y)) = ξ) : (μ.prod ν).map f = ν univ • ξ := by
  ext A hA
  rw [Measure.map_apply hf hA, Measure.prod_apply_symm (hf hA)]
  have ev (y : Y) : μ ((fun x => (x,y)) ⁻¹' (f ⁻¹' A)) = ξ A := by
    have meas : Measurable (fun x => f (x,y)) := hf.comp (measurable_id.prodMk measurable_const)
    rw [← hy y, Measure.map_apply meas hA]
    rfl
  simp only [ev, lintegral_const, smul_apply, smul_eq_mul, mul_comm]

private theorem spatial_shift_map (S : Lattice) (a : Cell) :
    (spaceSpinMeasure S).map (fun x : Cell × Fin 2 => x.1 - a) =
      Measure.count (univ : Set (Fin 2)) • cellMeasure S := by
  have tr : MeasurePreserving (fun θ : Cell => θ-a) (cellMeasure S) (cellMeasure S) := by
    have h : MeasurePreserving (fun θ : Cell => θ + -a) μcell μcell := by
      unfold μcell; exact measurePreserving_add_right _ _
    simpa only [cellMeasure, sub_eq_add_neg] using h.smul_measure (ENNReal.ofReal S.vol)
  exact map_param_left (cellMeasure S) Measure.count (cellMeasure S) _ (by fun_prop) (fun _ => tr.map_eq)

theorem green_nuclear_pullback_memLp_two (S : Lattice) {N : ℕ} (i : Fin N) (a : Cell)
    {G : Cell → ℝ} (hg : MemLp G 2 μcell) :
    MemLp (fun x : SectorConfig N => G ((x i).1-a)) 2 (fermionConfigMeasure S N) := by
  classical
  have h := (hg.smul_measure (c := ENNReal.ofReal S.vol) ENNReal.ofReal_ne_top).smul_measure
    (c := Measure.count (univ : Set (Fin 2))) (by simp)
  change MemLp G 2 (Measure.count (univ : Set (Fin 2)) • cellMeasure S) at h
  rw [← spatial_shift_map S a] at h
  have h' := (memLp_map_measure_iff h.aestronglyMeasurable (by fun_prop)).mp h
  let b := ∏ j ∈ Finset.univ.erase i, spaceSpinMeasure S univ
  have hb : b ≠ ⊤ := ENNReal.prod_ne_top (fun j _ => measure_ne_top _ _)
  have hi := h'.smul_measure hb
  rw [← Measure.pi_map_eval (fun _ : Fin N => spaceSpinMeasure S) i] at hi
  exact (memLp_map_measure_iff hi.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp hi

theorem green_pair_pullback_memLp_two (S : Lattice) {N : ℕ} (i j : Fin N) (hne : j ≠ i)
    {G : Cell → ℝ} (hg : MemLp G 2 μcell) :
    MemLp (fun x : SectorConfig N => G ((x i).1-(x j).1)) 2 (fermionConfigMeasure S N) := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    let ν := fermionConfigMeasure S n
    let f := fun p : (Cell × Fin 2) × SectorConfig n => p.1.1 - (p.2 k).1
    have eqn := map_param_left (spaceSpinMeasure S) ν (Measure.count (univ : Set (Fin 2)) • cellMeasure S)
      f (by fun_prop) (fun y => spatial_shift_map S (y k).1)
    have h := (((hg.smul_measure (c := ENNReal.ofReal S.vol) ENNReal.ofReal_ne_top).smul_measure
      (c := Measure.count (univ : Set (Fin 2))) (by simp)).smul_measure (measure_ne_top ν univ))
    change MemLp G 2 (ν univ • Measure.count (univ : Set (Fin 2)) • cellMeasure S) at h
    rw [← eqn] at h
    have h' := (memLp_map_measure_iff h.aestronglyMeasurable (by fun_prop)).mp h
    exact h'.comp_measurePreserving (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) i)

/-- Every distinct bare electron pair and every electron–nucleus term
belongs to physical configuration L² at fixed volume. No size-uniform
bound on this norm is used. -/
theorem coulomb_memLp_two {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) :
    MemLp (coulomb M l hl G) 2 (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let pair (i j : Fin N) (x : SectorConfig N) := G ((x i).1-(x j).1)
  let attraction (i : Fin N) (j : Fin 3 → Fin l) (a : M.Site) (x : SectorConfig N) :=
    M.charge a * G ((x i).1-toCell (toCoord S (M.nuclearPosition l j a)))
  have hg := periodicGreen_memLp_two hG
  have hpair (i : Fin N) : MemLp (fun x => ∑ j ∈ Finset.Iio i, pair i j x) 2 μ :=
    memLp_finsetSum (Finset.Iio i) (fun j hj => green_pair_pullback_memLp_two S i j (Finset.mem_Iio.mp hj).ne hg)
  have ha (i j a) : MemLp (attraction i j a) 2 μ :=
    (green_nuclear_pullback_memLp_two S i (toCell (toCoord S (M.nuclearPosition l j a))) hg).const_mul (M.charge a)
  have hsite (i j) : MemLp (fun x => ∑ a, attraction i j a x) 2 μ :=
    memLp_finsetSum Finset.univ (fun a _ => ha i j a)
  have hcell (i) : MemLp (fun x => ∑ j, ∑ a, attraction i j a x) 2 μ :=
    memLp_finsetSum Finset.univ (fun j _ => hsite i j)
  have he : MemLp (fun x => ∑ i, ∑ j ∈ Finset.Iio i, pair i j x) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ => hpair i)
  have hn : MemLp (fun x => ∑ i, ∑ j, ∑ a, attraction i j a x) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ => hcell i)
  exact he.sub hn

/-- Every normalized bounded H² trial in the selected physical sector
gives a lower partition bound in terms of its kinetic form and the
bare Coulomb expectation. Its graph action is constructed in ambient L². -/
theorem GibbsCell.partition_lower_of_bounded_trial {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {β : ℝ} (B : GibbsCell M β l hl)
    (u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) (hu : sectorMemH2 _ u)
    (hsector : u ∈ B.trace.space _) (hnorm : ‖u‖ = 1)
    (hb : MemLp (⇑u) ∞ (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3))) (c : ℝ) :
    let S := Λ.supercell l hl
    let μ := fermionConfigMeasure S (M.q*l^3)
    let V := coulomb M l hl B.green
    Real.exp (-β*(c + ((sectorKin S u u).re + ∫ x, V x * ‖u x‖^2 ∂μ))) ≤
      canonicalPartition (B.levels.shift c) := by
  intro S μ V
  let F (x : SectorConfig (M.q*l^3)) := (V x : ℂ)*u x
  have hF : MemLp F 2 μ := (coulomb_memLp_two M l hl B.green_eq).ofReal.mul hb
  let v := hF.toLp F
  let T := sectorKinOp S u hu
  let H := T+v
  have graph : ∀ᵐ x ∂μ, H x = T x + F x := by
    filter_upwards [Lp.coeFn_add T v, hF.coeFn_toLp] with x h₁ h₂
    exact h₁.trans (congrArg (T x + ·) h₂)
  have energy : (inner ℂ u v).re = ∫ x, V x * ‖u x‖^2 ∂μ := by
    calc
      _ = ∫ x, (inner ℂ (u x) (v x)).re ∂μ := (integral_re (L2.integrable_inner (𝕜 := ℂ) u v)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hF.coeFn_toLp] with x hx
        change v x = (V x : ℂ) • u x at hx
        rw [hx, inner_smul_right, Complex.re_ofReal_mul]
        exact congrArg (V x * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (u x))
  have hh := B.partition_lower_of_graph_trial u H hu hsector hnorm graph c
  rw [show inner ℂ u H = inner ℂ u T + inner ℂ u v from inner_add_right ..,
    Complex.add_re, energy, ← sectorKin_eq_inner_kinOp S u u hu.memH1 hu] at hh
  exact hh

end ThermalCrystals.PhysicalBoundary
