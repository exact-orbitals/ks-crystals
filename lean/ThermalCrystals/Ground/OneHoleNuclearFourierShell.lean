import ThermalCrystals.Ground.AuxiliaryHoleRemoval
import ThermalCrystals.Ground.OneHoleNuclearChartMass
import ThermalCrystals.SharedTaggedHessianCutoffResidual
import ThermalCrystals.SharedTaggedHessianShellKinematics
import ThermalCrystals.WeightedShellAnchorKinetic

/-! # Exact reconstruction of the selected nuclear Fourier coefficients

The smooth count gates overlap. On the support of the physical cutoff the
selected spectator contributes exactly one to the count. Consequently a
gate acts on the remaining fibre alone and commutes with Fourier projection.
At each fibre point a single gate recovers all modes simultaneously.
-/

noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground

open PhysicalBoundary TaggedHessian RadialCountGate GateKinetic

variable {S : Lattice} {n m : ℕ}

/-- The actual cutoff of the selected column, with the selection factor intact. -/
def oneHoleNuclear_selectedModes (S : Lattice) (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (y : Phys) (v : ColumnSpace S n) :
    (Fin 3 → ℤ) → ColumnSpace' S m :=
  UnitAddTorus.mFourierCoeff
    (fun θ => (s3aNuclearCutoff S hr₀ y θ : ℂ) • singleSelection S hn v θ)

/-- The smooth physical shell on the spectator column. A fixed extra
particle at x contributes s = χ x. Use s = 0 for the column alone. -/
def oneHoleNuclear_shellColumn (χ : C(Cell, ℝ)) (s : ℝ) (j : ℕ) (v : ColumnSpace S n) :
    ColumnSpace S n :=
  columnMult S (mapRep (fun t => shellGate j (s + t))
    ((shellGate_smooth j).continuous.comp (continuous_const.add continuous_id))
    (profileCount χ)) v

theorem oneHoleNuclear_shellColumn_ae (χ : C(Cell, ℝ)) (s : ℝ) (j : ℕ)
    (v : ColumnSpace S n) :
    ⇑(oneHoleNuclear_shellColumn χ s j v) =ᵐ[columnMeasure S n] fun q =>
      (shellGate j (s + ∑ i, χ (q.2.2 i).1) : ℂ) * v q := by
  unfold oneHoleNuclear_shellColumn
  refine (columnMult_ae _ v).trans ?_
  refine ae_of_all _ fun q => ?_
  change (shellGate j (s + profileCount χ q.2.2) : ℂ) * v q = _
  rw [profileCount_value]

/-- On every fermionic slice the zero-shift shell is the bank's physical shell. -/
theorem oneHoleNuclear_shellColumn_slice (χ : C(Cell, ℝ)) (j : ℕ)
    (v : ColumnSpace S n) (k : ℕ) (σ : Fin 2)
    (hf : columnSlice v k σ ∈ FermionSpace S n) :
    columnSlice (oneHoleNuclear_shellColumn χ 0 j v) k σ =
      (physicalShell S n χ j ⟨columnSlice v k σ, hf⟩).val := by
  rw [physicalShell_val, oneHoleNuclear_shellColumn, columnSlice_columnMult]
  apply congrArg (fun G : Rep n => mult S G (columnSlice v k σ))
  ext q
  change shellGate j (0 + profileCount χ q) = shellGate j (profileCount χ q)
  rw [zero_add]

private def selectedGate (χ : C(Cell, ℝ)) (s : ℝ) (j : ℕ) (p : ColumnIndex' m) : ℝ :=
  shellGate j (s + (1 + ∑ i, χ (p.2.2.2 i).1))

private theorem selectedGate_meas (χ : C(Cell, ℝ)) (s : ℝ) (j : ℕ) :
    Measurable (selectedGate (m := m) χ s j) := by
  have hm : Measurable fun p : ColumnIndex' m => ∑ i, χ (p.2.2.2 i).1 :=
    Finset.measurable_sum _ fun i _ => χ.continuous.measurable.comp
      (measurable_fst.comp ((measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact (shellGate_smooth j).continuous.measurable.comp ((hm.const_add 1).const_add s)

private theorem selectedGate_bound (χ : C(Cell, ℝ)) (s : ℝ) (j : ℕ) (p : ColumnIndex' m) :
    |selectedGate χ s j p| ≤ 1 := by
  unfold selectedGate
  rw [abs_of_nonneg (shellGate_nonneg _ _)]
  exact (shellProfile_range _).2

private theorem selectedGate_join (hn : n = m + 1) (χ : C(Cell, ℝ)) (s : ℝ) (j : ℕ)
    {θ : Cell} (hθ : χ θ = 1) (p : ColumnIndex' m) :
    shellGate j (s + ∑ i, χ ((singleSelectionMap hn (θ, p)).2.2 i).1) =
      selectedGate χ s j p := by
  subst n
  rw [Fin.sum_univ_succ]
  simp only [singleSelectionMap, tagJoin_apply, Fin.cast_refl, id_eq, Fin.cons_zero,
    Fin.cons_succ, hθ, selectedGate]

/-- Gate first or take the selected coefficient first. This identity holds
for every mode and has no physical volume or spectator-count correction. -/
theorem oneHoleNuclear_selected_shell_mode (hn : n = m + 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (y : Phys) (v : ColumnSpace S n) (χ : C(Cell, ℝ))
    (hχ : ∀ θ ∈ radialCoreBall S y (2 * r₀), χ θ = 1) (s : ℝ) (j : ℕ)
    (i : Fin 3 → ℤ) :
    ⇑(oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ s j v) i)
      =ᵐ[columnMeasure' S m] fun p =>
        (shellGate j (s + (1 + ∑ t, χ (p.2.2.2 t).1)) : ℂ) *
          oneHoleNuclear_selectedModes S hn hr₀ y v i p := by
  let u := oneHoleNuclear_shellColumn χ s j v
  let P := spectatorMul' S m (selectedGate χ s j)
  let f (w : ColumnSpace S n) (θ : Cell) :=
    (s3aNuclearCutoff S hr₀ y θ : ℂ) • singleSelection S hn w θ
  have hp (w : ColumnSpace' S m) : ⇑(P w) =ᵐ[columnMeasure' S m] fun p =>
      (selectedGate χ s j p : ℂ) * w p :=
    spectatorMul'_coe (selectedGate_meas χ s j) (selectedGate_bound χ s j) w
  have he : f u =ᵐ[μcell] fun θ => P (f v θ) := by
    apply (ae_cellMeasure_iff S).mp
    filter_upwards [ae_memLp_singleSelectionFun S hn u, ae_memLp_singleSelectionFun S hn v,
      ae_singleSelectionMap (S := S) hn (oneHoleNuclear_shellColumn_ae χ s j v)] with θ hu hv hh
    by_cases hθ : θ ∈ radialCoreBall S y (2 * r₀)
    · have hsel : singleSelection S hn u θ = P (singleSelection S hn v θ) := by
        apply Lp.ext
        filter_upwards [coeFn_curryL2 hu, coeFn_curryL2 hv, hp (singleSelection S hn v θ), hh]
          with p hpu hpv hP hg
        change singleSelection S hn u θ p = singleSelectionFun S hn u θ p at hpu
        change singleSelection S hn v θ p = singleSelectionFun S hn v θ p at hpv
        rw [hpu, hP, hpv, singleSelectionFun, singleSelectionFun]
        change u (singleSelectionMap hn (θ, p)) = _ at hg
        rw [hg, selectedGate_join hn χ s j (hχ θ hθ) p, mul_left_comm]
      simp only [f, hsel, P.map_smul]
    · have hz (w : ColumnSpace S n) : f w θ = 0 := by
        change (s3aNuclearCutoff S hr₀ y θ : ℂ) • singleSelection S hn w θ = 0
        rw [s3aNuclearCutoff_eq_zero_of_notMem S hr₀ y hθ, Complex.ofReal_zero, zero_smul]
      change f u θ = P (f v θ)
      rw [hz u, hz v, P.map_zero]
  have hi : Integrable (f v) μcell :=
    (memLp_s3aCutoff_singleSelection_μcell S hn hr₀ y v).integrable one_le_two
  have eq : oneHoleNuclear_selectedModes S hn hr₀ y u i =
      P (oneHoleNuclear_selectedModes S hn hr₀ y v i) := by
    refine Eq.trans ?_ (mFourierCoeff_comp_clm P hi i)
    change (∫ θ, UnitAddTorus.mFourier (-i) θ • f u θ ∂μcell) =
      ∫ θ, UnitAddTorus.mFourier (-i) θ • P (f v θ) ∂μcell
    exact integral_congr_ae (he.mono fun θ h => congrArg (UnitAddTorus.mFourier (-i) θ • ·) h)
  rw [show oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ s j v) i =
    P (oneHoleNuclear_selectedModes S hn hr₀ y v i) from eq]
  exact hp _

/-- A single shell recovers all frequencies at almost every remaining
configuration. Overlapping smooth shells need no sum-to-one assumption. -/
theorem oneHoleNuclear_selected_reconstruct (hn : n = m + 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (y : Phys) (v : ColumnSpace S n) (χ : C(Cell, ℝ))
    (hrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχ : ∀ θ ∈ radialCoreBall S y (2 * r₀), χ θ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂columnMeasure' S m, ∃ j ∈ Finset.range (2 * (m + 2) + 2), ∀ i : Fin 3 → ℤ,
      oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ s j v) i p =
        oneHoleNuclear_selectedModes S hn hr₀ y v i p := by
  have hcoeff : ∀ᵐ p ∂columnMeasure' S m, ∀ (j : ℕ) (i : Fin 3 → ℤ),
      oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ s j v) i p =
        (shellGate j (s + (1 + ∑ t, χ (p.2.2.2 t).1)) : ℂ) *
          oneHoleNuclear_selectedModes S hn hr₀ y v i p :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
      oneHoleNuclear_selected_shell_mode hn hr₀ y v χ hχ s j i
  filter_upwards [hcoeff] with p hp
  let t := ∑ a, χ (p.2.2.2 a).1
  have ht : 0 ≤ t := Finset.sum_nonneg fun a _ => (hrange _).1
  have hle : t ≤ (m : ℝ) := by
    simpa [t] using Finset.sum_le_sum
      (s := Finset.univ) (fun a (_ : a ∈ (Finset.univ : Finset (Fin m))) =>
        (hrange (p.2.2.2 a).1).2)
  have hK : s + (1 + t) ≤ ((m + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [hs.2]
  obtain ⟨j, hj, he⟩ := shell_cover (show 0 ≤ s + (1 + t) by linarith [hs.1]) hK
  refine ⟨j, hj, fun i => ?_⟩
  rw [hp j i, he, Complex.ofReal_one, one_mul]

theorem oneHoleNuclear_selected_sq_le_shells (hn : n = m + 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (y : Phys) (v : ColumnSpace S n) (χ : C(Cell, ℝ))
    (hrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχ : ∀ θ ∈ radialCoreBall S y (2 * r₀), χ θ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (i : Fin 3 → ℤ) :
    ‖oneHoleNuclear_selectedModes S hn hr₀ y v i‖ ^ 2 ≤
      ∑ j ∈ Finset.range (2 * (m + 2) + 2),
        ‖oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ s j v) i‖ ^ 2 := by
  let F := Finset.range (2 * (m + 2) + 2)
  let g := oneHoleNuclear_selectedModes S hn hr₀ y v i
  let G j := oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ s j v) i
  have h : ∀ᵐ p ∂columnMeasure' S m, ‖g p‖ ^ 2 ≤ ∑ j ∈ F, ‖G j p‖ ^ 2 := by
    filter_upwards [oneHoleNuclear_selected_reconstruct hn hr₀ y v χ hrange hχ hs]
      with p hp
    obtain ⟨j, hj, he⟩ := hp
    have hjp : G j p = g p := he i
    rw [← hjp]
    exact Finset.single_le_sum (f := fun t => ‖G t p‖ ^ 2) (fun _ _ => sq_nonneg _) hj
  have hi (j) : Integrable (fun p => ‖G j p‖ ^ 2) (columnMeasure' S m) :=
    (Lp.memLp _).norm.integrable_sq
  have hi' : Integrable (fun p => ‖g p‖ ^ 2) (columnMeasure' S m) :=
    (Lp.memLp _).norm.integrable_sq
  have b := integral_mono_ae hi' (integrable_finsetSum F fun j _ => hi j) h
  rw [integral_finsetSum F fun j _ => hi j] at b
  simp only [TaggedHessian.squared_norm_integral] at b
  exact b

end ThermalCrystals.Ground
