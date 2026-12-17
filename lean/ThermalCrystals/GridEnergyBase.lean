import ThermalCrystals.GridWitnessOperator
import ThermalCrystals.OperatorLayerDefs
import ThermalCrystals.H1Basics
import ThermalCrystals.FermiDirac
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Finite-grid constrained minimization and supporting functionals

-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal

noncomputable section

namespace ThermalCrystals.GridMinimizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear support of a possibly partially finite value function at zero.
The domain is explicit, so no value assigned outside it is used. -/
def SupportsAtZero (D : Set E) (F : E → ℝ) (ℓ : E →L[ℝ] ℝ) : Prop :=
  ∀ u ∈ D, F 0 + ℓ u ≤ F u

/-- Geometric Hahn–Banach gives a support from two-sided bounds on a ball. The bound is
explicit and independent of the dimension or any later finite-grid size. All extension
from the local epigraph to the full convex finite domain is proved here. -/
theorem support_of_convex_ball {D : Set E} {F : E → ℝ} {r B : ℝ}
    (h0 : (0 : E) ∈ D) (hF : ConvexOn ℝ D F)
    (hr : 0 < r) (hball : ball (0 : E) r ⊆ D)
    (hB : ∀ x ∈ ball (0 : E) r, |F x| ≤ B) :
    ∃ ℓ : E →L[ℝ] ℝ, SupportsAtZero D F ℓ ∧ ‖ℓ‖ ≤ 8 * B / r := by
  have hFr := hF.subset hball (convex_ball 0 r)
  have hL : LipschitzOnWith (2 * B / (r / 2)).toNNReal F (ball (0 : E) (r / 2)) := by
    have h := hFr.lipschitzOnWith_of_abs_le (half_pos hr) (fun x hx => hB x hx)
    convert h using 1; congr 1; linarith
  let S : Set (E × ℝ) := {p | p.1 ∈ ball (0 : E) (r / 2) ∧ F p.1 < p.2}
  have hhalf : ball (0 : E) (r / 2) ⊆ ball (0 : E) r := ball_subset_ball (by linarith)
  have hSc : Convex ℝ S := (hF.subset (hhalf.trans hball) (convex_ball _ _)).convex_strict_epigraph
  have hSo : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hFc : ContinuousAt F p.1 :=
      (hL.continuousOn p.1 hp.1).continuousAt (isOpen_ball.mem_nhds hp.1)
    exact (continuous_fst.continuousAt.eventually (isOpen_ball.mem_nhds hp.1)).and
      ((hFc.comp continuous_fst.continuousAt).eventually_lt continuous_snd.continuousAt hp.2)
  obtain ⟨Λ, hΛ⟩ := geometric_hahn_banach_point_open hSc hSo
    (show (0, F 0) ∉ S by simp [S])
  have hsplit (x : E) (t : ℝ) : Λ (x, t) = Λ (x, 0) + t * Λ (0, 1) := by
    have he : (x, t) = (x, 0) + t • (0, (1 : ℝ)) := by ext <;> simp
    rw [he, map_add, map_smul]
    simp [smul_eq_mul]
  have h00 : Λ (0, 0) = 0 := map_zero Λ
  let d : ℝ := Λ (0, 1)
  have hd : 0 < d := by
    have h := hΛ (0, F 0 + 1) ⟨by simpa using half_pos hr, by linarith⟩
    rw [hsplit 0 (F 0), hsplit 0 (F 0 + 1), h00] at h
    dsimp [d]
    linarith
  have hΛle (x : E) (hx : x ∈ ball (0 : E) (r / 2)) : Λ (0, F 0) ≤ Λ (x, F x) := by
    have hlim : Tendsto (fun n : ℕ => Λ (x, F x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (Λ (x, F x))) :=
      Λ.continuous.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (by simpa using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (F x)))
    apply ge_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    exact (hΛ _ ⟨hx, by
      change F x < F x + 1 / ((n : ℝ) + 1)
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩).le
  let ℓ : E →L[ℝ] ℝ := -(d⁻¹) • Λ.comp (.inl ℝ E ℝ)
  have hlocal (x : E) (hx : x ∈ ball (0 : E) (r / 2)) : F 0 + ℓ x ≤ F x := by
    have h := hΛle x hx
    rw [hsplit 0 (F 0), hsplit x (F x), h00] at h
    simp only [zero_add] at h
    have hi : -Λ (x, 0) / d ≤ F x - F 0 :=
      (div_le_iff₀ hd).mpr (by dsimp [d]; nlinarith)
    have he : ℓ x = -Λ (x, 0) / d := by
      simp only [ℓ, smul_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [he]
    linarith
  have hsupp : SupportsAtZero D F ℓ := by
    intro x hx
    let t : ℝ := min (1 / 2) (r / (4 * (‖x‖ + 1)))
    have ht : 0 < t := by dsimp [t]; positivity
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have htN : t * (4 * (‖x‖ + 1)) ≤ r :=
      (le_div_iff₀ (by positivity : 0 < 4 * (‖x‖ + 1))).mp (min_le_right _ _)
    have htx : t • x ∈ ball (0 : E) (r / 2) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      nlinarith [norm_nonneg x]
    have h1 := hlocal (t • x) htx
    have h2 := hF.2 h0 hx (sub_nonneg.mpr ht1) ht.le (sub_add_cancel 1 t)
    simp only [smul_zero, zero_add, smul_eq_mul, map_smul] at h1 h2
    nlinarith
  have hB0 : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0 (by simpa using hr))
  have hupper (x : E) (hx : ‖x‖ < r / 2) : ℓ x ≤ 2 * B := by
    have hl := hlocal x (by simpa using hx)
    have hbx := hB x (hhalf (by simpa using hx))
    have hb0 := hB 0 (by simpa using hr)
    linarith [le_abs_self (F x), neg_le_abs (F 0)]
  refine ⟨ℓ, hsupp, ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_shell (ε := r / 2) (c := (2 : ℝ))
    (half_pos hr) (by positivity) (by norm_num)
  intro x hxlo hxhi
  have hu := hupper x hxhi
  have hl := hupper (-x) (by simpa using hxhi)
  have hab : ‖ℓ x‖ ≤ 2 * B := by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hn : -ℓ x ≤ 2 * B := by simpa using hl
      linarith
    · exact hu
  apply hab.trans
  norm_num at hxlo
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_left hxlo (by positivity : 0 ≤ 8 * B)]

section FiniteGrid

variable {J : Type*} [Fintype J] {X : J → Type*}

/-- Weighted kinetic energy for finitely many fibres with finite kinetic values. -/
def finiteKinetic (w : J → ℝ) (T : ∀ j, X j → ℝ) (γ : ∀ j, X j) : ℝ :=
  ∑ j, w j * T j (γ j)

/-- Positive grid weights turn one weighted kinetic bound into bounds on every fibre. -/
theorem fibre_kinetic_bound {w : J → ℝ} {T : ∀ j, X j → ℝ} {γ : ∀ j, X j} {R : ℝ}
    (hw : ∀ j, 0 < w j) (hT : ∀ j, 0 ≤ T j (γ j))
    (hR : finiteKinetic w T γ ≤ R) (j : J) : T j (γ j) ≤ R / w j := by
  apply (le_div_iff₀ (hw j)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (fun i _ => mul_nonneg (hw i).le (hT i))
    (Finset.mem_univ j)).trans hR

/-- The finite-product compactness step for constrained grid minimization. Compact kinetic
sublevels are a separate conclusion of the operator layer. This generic
lemma proves the transfer to arbitrary closed aggregate constraints and a coercive objective;
it introduces no operator-theoretic assumption. -/
theorem attainment_from_fibre_compactness [∀ j, TopologicalSpace (X j)]
    {w : J → ℝ} {T : ∀ j, X j → ℝ} {F : (∀ j, X j) → ℝ}
    {D : Set (∀ j, X j)} {α C : ℝ}
    (hw : ∀ j, 0 < w j) (hT : ∀ j x, 0 ≤ T j x)
    (hcompact : ∀ j R, IsCompact {x : X j | T j x ≤ R})
    (hD : IsClosed D) (hne : D.Nonempty) (hα : 0 < α)
    (hcoer : ∀ γ, α * finiteKinetic w T γ - C ≤ F γ)
    (hF : ∀ R : ℝ, LowerSemicontinuousOn F
      (Set.pi univ (fun j => {x : X j | T j x ≤ R / w j}))) :
    ∃ γ ∈ D, ∀ γ' ∈ D, F γ ≤ F γ' := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  let R : ℝ := (F γ₀ + C) / α
  let K : Set (∀ j, X j) := Set.pi univ (fun j => {x : X j | T j x ≤ R / w j})
  have hsub (γ : ∀ j, X j) (hγ : F γ ≤ F γ₀) : γ ∈ K := by
    have hR : finiteKinetic w T γ ≤ R := by
      apply (le_div_iff₀ hα).mpr
      nlinarith [hcoer γ]
    exact fun j _ => fibre_kinetic_bound hw (fun i => hT i (γ i)) hR j
  have hK : IsCompact K := isCompact_univ_pi fun j => hcompact j (R / w j)
  have hKD : IsCompact (K ∩ D) := hK.inter_right hD
  have hlsc : LowerSemicontinuousOn F (K ∩ D) := (hF R).mono inter_subset_left
  have hneKD : (K ∩ D).Nonempty := ⟨γ₀, hsub γ₀ le_rfl, hγ₀⟩
  obtain ⟨γ, hγ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (s := K ∩ D) (f := F) hneKD hKD hlsc
  refine ⟨γ, hγ.2, fun γ' hγ' => ?_⟩
  by_cases hle : F γ' ≤ F γ₀
  · exact hmin ⟨hsub γ' hle, hγ'⟩
  · exact (hmin ⟨hsub γ₀ le_rfl, hγ₀⟩).trans (le_of_not_ge hle)

end FiniteGrid

/-! ## The actual operator states on a Γ-centred grid -/

/-- A finite family of the separately defined one-fibre states. -/
abbrev GridStates (L : Lattice) (G : ℕ) :=
  ∀ j : Fin 3 → Fin G, FibreState L (gridPoint G j)

/-- Equal positive quadrature weight. The nonempty-grid premise excludes division by zero. -/
def gridWeight (G : ℕ) (_hG : 0 < G) : ℝ := ((G : ℝ) ^ 3)⁻¹

theorem gridWeight_pos {G : ℕ} (hG : 0 < G) : 0 < gridWeight G hG := by
  unfold gridWeight
  positivity

theorem sum_gridWeight {G : ℕ} (hG : 0 < G) :
    (∑ _j : Fin 3 → Fin G, gridWeight G hG) = 1 := by
  have h : (G : ℝ) ≠ 0 := by positivity
  simp [gridWeight, Nat.cast_pow, h]

/-- The aggregate density constraint uses physical density, as in the fixed `GridFDRep`:
`L.vol * ρ` is the density with respect to the normalized cell measure. -/
def HasGridDensity {L : Lattice} {G : ℕ} (hG : 0 < G) (γ : GridStates L G)
    (ρ : Cell → ℝ) : Prop :=
  ∀ᵐ θ ∂μcell, L.vol * ρ θ = gridWeight G hG *
    ∑ j : Fin 3 → Fin G, (γ j).matrix.density θ

/-- Grid kinetic energy, with finiteness supplied by each `FibreState`. -/
def gridKinetic {L : Lattice} {G : ℕ} (hG : 0 < G) (γ : GridStates L G) : ℝ :=
  gridWeight G hG * ∑ j : Fin 3 → Fin G,
    (γ j).matrix.kineticEnergy L (gridPoint G j) (γ j).finite_kinetic

/-- Grid free energy with the negative trace entropy convention. Entropy
summability is explicit; the operator layer proves it for every finite-kinetic fibre state. -/
def gridFreeEnergy {L : Lattice} {G : ℕ} (hG : 0 < G) (β : ℝ) (_hβ : 0 < β)
    (γ : GridStates L G)
    (hS : ∀ j, Summable (fun i => DensityMatrix.occupationEntropy ((γ j).matrix.n i))) : ℝ :=
  gridWeight G hG * ∑ j : Fin 3 → Fin G,
    (γ j).matrix.freeEnergy L (gridPoint G j) β (γ j).finite_kinetic (hS j)

theorem gridKinetic_nonneg {L : Lattice} {G : ℕ} (hG : 0 < G) (γ : GridStates L G) :
    0 ≤ gridKinetic hG γ :=
  mul_nonneg (gridWeight_pos hG).le (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

end ThermalCrystals.GridMinimizer
