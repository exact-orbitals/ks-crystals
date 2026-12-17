import ThermalCrystals.Ground.OriginPairLocal
import ThermalCrystals.Ground.PhysicalBound
import ThermalCrystals.Ground.TheoremJBSourceTaylor

/-! Taylor tests for the first tag on the retained detector. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- As for `pairCoeff`, the factorial belongs to the angular coupling. -/
def lowerCoeff (green : T.TestGreen) (j t : ℕ) (ι : Fin t → Fin 3)
    (q : SectorConfig N(j)) : ℝ :=
  iteratedFDeriv ℝ t (fun x => twoHoleOneTagIncrement M (T.seq.size j)
    (T.seq.size_pos j) (green j) (cellPoint S(j) c) x q) 0 (unitVecs ι)

private def lowerValue (green : T.TestGreen) (s : ℝ) (j : ℕ) (ξ : T.TestColumn j)
    (t : ℕ) (ι : Fin t → Fin 3) (p : ColumnIndex' N(j)) : ℂ :=
  (twoHoleSymbol (cellPoint S(j) c) (cellPoint S(j) R) (16*s/(T.seq.size j : ℝ))
    N(j) p : ℂ) * ((T.lowerCoeff green j t ι p.2.2.2 : ℂ) * ξ p)

open Classical in
/-- The physical derivative times the detector on its sharp plateau.
`lowerTest_ae` proves square integrability on the retained tail. -/
def lowerTest (green : T.TestGreen) (s : ℝ) (j : ℕ) (ξ : T.TestColumn j)
    (t : ℕ) (ι : Fin t → Fin 3) : T.TestColumn j :=
  if h : MemLp (T.lowerValue green s j ξ t ι) 2 (columnMeasure' S(j) N(j)) then
    h.toLp _
  else 0

/-- The uniform bound comes from the tag multiplier with the same count and
field thresholds as `sourcePair`. The coefficient in the test is unscaled. -/
theorem lowerTest_ae (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ →
    ∃ ρ₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
    ∀ {η : NeutralSmear} {ρ r : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ → 0 < r → r ≤ r₀ →
    ∀ K : ℝ, ∃ B ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ {green : T.TestGreen} {C U : ℝ}
      {x υ : T.TestColumn j}, T.sourcePair green η r s C K U j x υ →
    ∀ ξ : T.TestColumn j, ξ = x ∨ ξ = υ →
    ∀ t, 1 ≤ t → t ≤ T.q + 8 → ∀ ι : Fin t → Fin 3,
      (⇑(T.lowerTest green s j ξ t ι) =ᵐ[columnMeasure' S(j) N(j)]
        fun p => (T.lowerCoeff green j t ι p.2.2.2 : ℂ) * ξ p) ∧
      T.axisTest s (B*U) j (T.lowerTest green s j ξ t ι) := by
  obtain ⟨s₀,hs₀,tag⟩ := mult M c T.p T.r T.r T.pair (T.q + 8) 0
  refine ⟨s₀,hs₀,?_⟩
  intro s hs small
  obtain ⟨_,_,ρ₀,hρ₀,r₀,hr₀,tag⟩ := tag s hs small
  refine ⟨ρ₀,hρ₀,r₀,hr₀,?_⟩
  intro η ρ r hη hρ hr cut K
  obtain ⟨J,B,hB,tag⟩ := tag η hη hρ r hr cut (3*K)
  refine ⟨B,hB,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop J] with j hj
  intro green C U x υ pair ξ useξ t ht le ι
  have test : T.axisTest s U j ξ := useξ.elim (fun h => h.symm ▸ pair.1.1)
    (fun h => h.symm ▸ pair.1.2.1)
  have supp (p : ColumnIndex' N(j)) (h : ξ p ≠ 0) : x p ≠ 0 ∨ υ p ≠ 0 := by
    rcases useξ with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨γ,_,bound,_,_,agree⟩ :=
    (tag _ hj (T.seq.size_pos j) (T.seq.ensemble j) (green j)).2.1 t ht le ι
  let g := fun p : ColumnIndex' N(j) => B * γ p.2.2.2
  have mg : Measurable g := measurable_const.mul
    (γ.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have bg (p : ColumnIndex' N(j)) : |g p| ≤ B := by
    rw [show g p = B * γ p.2.2.2 from rfl,abs_mul,abs_of_nonneg hB]
    exact mul_le_of_le_one_right hB (bound _)
  let v := spectatorMul' S(j) N(j) g ξ
  have act : ⇑v =ᵐ[columnMeasure' S(j) N(j)]
      fun p => (T.lowerCoeff green j t ι p.2.2.2 : ℂ) * ξ p := by
    filter_upwards [spectatorMul'_coe mg bg ξ,pair.2] with p hp h
    change v p = (T.lowerCoeff green j t ι p.2.2.2 : ℂ) * ξ p
    by_cases nz : ξ p = 0
    · exact hp.trans (by simp [nz])
    have eq : T.lowerCoeff green j t ι p.2.2.2 = g p := agree p (h (supp p nz))
    rw [eq]
    exact hp
  have sharp : ⇑v =ᵐ[columnMeasure' S(j) N(j)] T.lowerValue green s j ξ t ι := by
    filter_upwards [act,pair.2] with p hp h
    by_cases nz : ξ p = 0
    · exact hp.trans (by simp [lowerValue,nz])
    exact hp.trans (by rw [lowerValue,(h (supp p nz)).1,Complex.ofReal_one,one_mul])
  have mem := (memLp_congr_ae sharp).mp (Lp.memLp v)
  have eq : T.lowerTest green s j ξ t ι = v := by
    rw [lowerTest,dite_eq_left mem]
    exact Lp.ext (mem.coeFn_toLp.trans sharp.symm)
  rw [eq]
  refine ⟨act,?_,?_⟩
  · exact ((spectatorMul' S(j) N(j) g).le_of_opNorm_le (norm_spectatorMul'_le mg hB bg) ξ).trans
      (mul_le_mul_of_nonneg_left test.1 hB)
  · let m := twoHoleSmoothMask S(j) N(j) (cellPoint S(j) c) (cellPoint S(j) R)
      (2*s/(T.seq.size j : ℝ))
    have fix : m ξ = ξ := test.2
    have coe (w : T.TestColumn j) := twoHoleSmoothMask_coe S(j) N(j)
      (cellPoint S(j) c) (cellPoint S(j) R) (2*s/(T.seq.size j : ℝ)) w
    change m v = v
    apply Lp.ext
    have hξ := coe ξ
    change ⇑(m ξ) =ᵐ[columnMeasure' S(j) N(j)] _ at hξ
    rw [fix] at hξ
    filter_upwards [coe v,hξ,act] with p hv hξ' hp
    exact hv.trans (by rw [hp,mul_left_comm,← hξ'])

/-- The lower test reads the unscaled first-tag derivative against any column. -/
theorem inner_lowerTest {green : T.TestGreen} {s : ℝ} {j : ℕ} {ξ : T.TestColumn j}
    {t : ℕ} {ι : Fin t → Fin 3}
    (act : ⇑(T.lowerTest green s j ξ t ι) =ᵐ[columnMeasure' S(j) N(j)]
      fun p => (T.lowerCoeff green j t ι p.2.2.2 : ℂ) * ξ p)
    (v : T.TestColumn j) :
    inner ℂ (T.lowerTest green s j ξ t ι) v =
      ∫ p, (T.lowerCoeff green j t ι p.2.2.2 : ℂ) * (star (ξ p) * v p)
        ∂columnMeasure' S(j) N(j) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [act] with p hp
  change inner ℂ ((T.lowerTest green s j ξ t ι) p) (v p) =
    (T.lowerCoeff green j t ι p.2.2.2 : ℂ) * (starRingEnd ℂ (ξ p) * v p)
  rw [hp,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

end ThermalCrystals.Ground.CFinalGDRetained
