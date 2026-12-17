import ThermalCrystals.Ground.ShortDefectEstimate
import ThermalCrystals.Ground.AuxExpand
import ThermalCrystals.Ground.ShortSymbol
import ThermalCrystals.Ground.ShortChartFit
import ThermalCrystals.Ground.ShortDefect
import ThermalCrystals.Ground.ShortDiagonal

/-! The signed lower source cancels the whole power-zero part on both physical tests. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Nat Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

private theorem measured_coeff {green : T.TestGreen} {j : ℕ} {ξ : T.TestColumn j}
    {Cm : ℝ} {γ : (t : ℕ) → (Fin t → Fin 3) → SectorConfig N(j) → ℝ}
    (hγ : ∀ t ι, BddSymbol (fun p : ColumnIndex' N(j) => γ t ι p.2.2.2))
    (agree : ∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 → ∀ t, 1 ≤ t → t ≤ T.q+8 →
      ∀ ι : Fin t → Fin 3, T.lowerCoeff green j t ι p.2.2.2 = Cm * γ t ι p.2.2.2)
    (z : Chart T.q) (t : ℕ) (ht : t ≤ T.q+8) (ι : Fin t → Fin 3) (e : ℕ) (i : Fin (2*e+1)) :
    coeffTerm ξ Cm γ (pairCoeff (S(j).lift (green j).value) (R-c) z.2) t ι
      ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R e i ‖z.1‖ z.2) =
      T.measuredModes green j ξ z t ι e i := by
  by_cases h : t = 0
  · simp [coeffTerm,measuredModes,h]
  let v := (T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R e i ‖z.1‖ z.2
  have eq := testedSymbol_eq (ξ := ξ) v ((hγ t ι).const_mul Cm)
    (g := fun p => T.lowerCoeff green j t ι p.2.2.2) (by
      filter_upwards [agree] with p hp hn
      exact (hp hn _ (Nat.pos_of_ne_zero h) ht ι).symm)
  rw [spectatorMul'_smul (hγ t ι) Cm,ContinuousLinearMap.smul_apply,
    inner_smul_left,Complex.conj_ofReal] at eq
  simp only [coeffTerm,measuredModes,if_neg h]
  exact congrArg₂ (· + ·) eq rfl

/-- Angular mass uses the mask fixing both tests, without taking pointwise
values of an L² slice along a distinguished direction. -/
def sphereMass (s : ℝ) (j : ℕ) (z : Chart T.q) : ℝ≥0∞ :=
  let E := T.seq.ensemble j
  ∫⁻ ω : sphere (0 : Phys) 1, ‖E.twoHolePhysicalSmoothMask c R (2*s)
    (E.twoHoleChartColumn (T.two j) c R (‖z.1‖ • (ω : Phys),z.2))‖ₑ ∂sphMeasure

theorem physical_B (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0:ℝ), ∀ s > (0:ℝ), s ≤ s₀ →
    ∃ a > (0:ℝ), ∃ t₀ > (0:ℝ), ∃ r₀ > (0:ℝ),
    ∀ {η : NeutralSmear} {t r : ℝ}, GreenSmear t η.profile → t ≤ t₀ → 0 < r → r ≤ r₀ →
    ∀ (K : ℝ) (b : Fin (2*T.q+1)), ∃ H ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L → L ≤ a → ∀ᶠ j in atTop,
    ∀ {green : T.TestGreen} {C U : ℝ} {ξ υ : T.TestColumn j},
      T.sourcePair green η r s C K U j ξ υ →
      ∀ x : T.TestColumn j, x = ξ ∨ x = υ →
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
        (T.seq.ensemble j).twoHoleTestedBSource (T.two j) (green j) c R s T.q b x z +
          T.lowerSource green j x b z = T.highB green s j x b z ∧
        ∀ D ≥ (0 : ℝ), T.sphereMass s j z ≤ ENNReal.ofReal D →
          ‖T.measuredDefect green s j x b z‖ ≤ H * U * D * ‖z.1‖^9 := by
  obtain ⟨s₀,hs₀,tag⟩ := T.expansion_symbol mult
  refine ⟨s₀,hs₀,?_⟩
  intro s hs small
  obtain ⟨m,hm,t₀,ht₀,r₀,hr₀,atScale⟩ := tag s hs small
  obtain ⟨a,ha,CL,hCL,chart⟩ := T.expansion_chart hs (T.q+8)
  refine ⟨min m a,lt_min hm ha,t₀,ht₀,r₀,hr₀,?_⟩
  intro η t r hη ht hr cut K b
  obtain ⟨Cm,hCm,tail⟩ := atScale hη ht hr cut K
  obtain ⟨Y,hY,estimate⟩ := T.measuredDefect_le b
  refine ⟨Y * (Cm+CL),mul_nonneg hY (add_nonneg hCm hCL),?_⟩
  intro L hL le
  filter_upwards [tail,chart] with j hj hc
  intro green C U ξ υ pair x hx
  have test : T.axisTest s U j x := by
    rcases hx with h | h
    · exact h.symm ▸ pair.1.1
    · exact h.symm ▸ pair.1.2.1
  by_cases nz : x = 0
  · subst x
    refine Eventually.of_forall fun z => ⟨T.measured_zero green s j b z,?_⟩
    intro D hD _
    have hU := (norm_nonneg _).trans test.1
    simp only [measuredDefect,testedSymbol_zero,mul_zero,integral_zero,norm_zero]
    positivity
  obtain ⟨γ,hγ,smooth⟩ := hj green
  have hu := smooth L (le_min_iff.mp le).1
  obtain ⟨fit,proj,hp⟩ := hc green L hL (le_min_iff.mp le).2
  obtain ⟨G,_,good,carry,remBound,expand⟩ :=
    T.supported_B (green := green) (Cm := Cm) (CL := CL)
      (pair.2.mono fun p h ne => h (by rcases hx with rfl | rfl; exacts [Or.inl ne, Or.inr ne]))
      nz hs T.q b (T.q+8) fit proj γ hγ hu hp
  have agree (p) (h : p ∈ G) : ∀ t, 1 ≤ t → t ≤ T.q+8 → ∀ ι : Fin t → Fin 3,
      T.lowerCoeff green j t ι p.2.2.2 = Cm * γ t ι p.2.2.2 := (hu p (good p h)).2.2
  filter_upwards [ae_restrict_mem measurableSet_ball,expand] with z hz hex
  refine ⟨?_,fun D hD cap => estimate (green := green) (L := L) (Cm := Cm) (CL := CL)
    (γ := γ) (G := G) (ξ := x) test (add_nonneg hCm hCL) hD carry agree remBound z hz cap⟩
  have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have hx' := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have defect := T.defect_eq (s := s) (green := green) (γ := γ) (Cm := Cm) b z carry agree
    (fun y he => (remBound z.2 y hy (he.trans_lt hx')).1)
  have cancel := cancel_modes T.q b ‖z.1‖ (T.q+8) (T.measuredModes green j x z)
    (Nat.le_add_right ..) (fun ι e i => by simp [measuredModes])
  unfold highB
  rw [hex,defect,T.measured_diagonal,add_right_comm,← cancel]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun ι _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) rfl ?_
  exact T.measured_coeff (ξ := x) (green := green) (γ := γ) (Cm := Cm) hγ
    (carry.mono fun p hp hn => agree p (hp hn)) z t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) ι e i

end ThermalCrystals.Ground.CFinalGDRetained
