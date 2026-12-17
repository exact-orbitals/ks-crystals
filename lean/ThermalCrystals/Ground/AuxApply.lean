import ThermalCrystals.Ground.AuxMass
import ThermalCrystals.Ground.AuxScalar
import ThermalCrystals.Ground.AuxCombine

/-! Use the same column in the exterior equation, the split at zero and the mass bound. -/
open scoped ENNReal
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Sharp support fixes the 8s mask, hence also the 2s mask. Transfer only
domain membership to the exterior form provided by the source pair. -/
theorem aux_law :
    ∃ sMax > (0:ℝ), ∀ s > (0:ℝ), s ≤ sMax →
    ∃ ρ > (0:ℝ), ∀ᶠ j in atTop, ∀ {green : T.TestGreen} {η : NeutralSmear}
      {r β C K U B : ℝ} {ξ υ x : T.TestColumn j}
      {Q : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
        (green j) (cellPoint S(j) c) (cellPoint S(j) R) (β/(T.seq.size j : ℝ)) C},
      0 < β → β ≤ s/2 → T.sourcePair green η r s C K U j ξ υ →
      T.auxLift green η r s β C K U B j Q x →
      ∀ {d : ℕ} {L : ℝ}, L ≤ ρ → ∀ (a : Fin (2*d+1)) (v : Row d L) (n : ℕ),
        v.u n =ᵐ[volume.restrict (ball 0 L)]
          (T.seq.ensemble j).twoHoleTestedScalar (T.two j) c R d a x →
        T.axisTest s (B*U) j x ∧
        (∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → T.auxPlateau η r s K j p) ∧
        (T.auxRaw green s j x d a =ᵐ[volume.restrict (ball (0 : Chart d) L)]
          fun z => T.auxFrozen green s j x d a z - T.auxDisp green s j x d a z) ∧
        WeakPoissonOn (ball 0 L) (v.u n)
          (physicalSource Z (M.charge T.p.1) (v.u n) (T.auxRaw green s j x d a) 0) := by
  obtain ⟨sMax,hMax,run⟩ := T.axisCarrier_weak
  refine ⟨sMax,hMax,?_⟩
  intro s hs cut
  obtain ⟨ρ,hρ,law⟩ := run s hs cut
  refine ⟨ρ,hρ,?_⟩
  obtain ⟨N₀,hN⟩ := exists_nat_gt (2 * (‖toCoordCLM Λ‖ * ρ))
  filter_upwards [law,T.seq.size_tendsto.eventually_ge_atTop N₀] with j hj big
  intro green η r β C K U B ξ υ x Q hβ _ pair lift d L fit a v n rep
  obtain ⟨⟨θ,ev,cap⟩,supp⟩ := lift
  obtain ⟨Q₂,_⟩ := pair.1.2.2
  have hl : (0 : ℝ) < T.seq.size j := Nat.cast_pos.2 (T.seq.size_pos j)
  have h₈ := T.mask_eight hs x (supp.mono fun p hp nz => (hp nz).1)
  have h₂ := (T.seq.ensemble j).twoHolePhysicalSmoothMask_comp_of_two_le' c R
    (by positivity : 0 < 2*s) (by linarith : 2*(2*s) ≤ 8*s) x
  rw [h₈] at h₂
  have fix : twoHoleSmoothMask S(j) N(j) (cellPoint S(j) c) (cellPoint S(j) R)
      (2*s/(T.seq.size j : ℝ)) x = x := h₂
  have dom := TwoHoleFormDomain.of_smoothMask_fixed (div_pos (by positivity : 0 < 2*s) hl) le_rfl fix
    ⟨_,div_pos hβ hl,(Q.mem_domain_iff x).mpr ⟨θ,ev⟩⟩
  obtain ⟨t,ht⟩ := (Q₂.mem_domain_iff x).mp dom
  obtain ⟨A,inc,eq⟩ := hj green C x Q₂ t ht h₂
  have small : ‖toCoordCLM S(j)‖ * L < 1/2 := by
    rw [toCoordCLM_supercell_norm, div_mul_eq_mul_div,
      div_lt_iff₀ (Nat.cast_pos.mpr (T.seq.size_pos j) : (0 : ℝ) < _)]
    have h : (N₀ : ℝ) ≤ T.seq.size j := Nat.cast_le.mpr big
    linarith [mul_le_mul_of_nonneg_left fit (norm_nonneg (toCoordCLM Λ))]
  have test : T.axisTest s (B*U) j x :=
    ⟨by rw [← ev]; exact (Q.evaluation.le_of_opNorm_le Q.contractive θ).trans (by simpa using cap),h₂⟩
  exact ⟨test,supp,T.aux_split (green := green) hs small test dom d a (A := A)
    (fun y hy => inc y (ball_subset_ball fit hy)),(eq fit a v n rep).1⟩

/-- We may select a further sequence after fixing the row limit. The
equation and the full-ball integral are retained under this restriction. -/
theorem aux_apply {green : T.TestGreen} {η : NeutralSmear} {s L U r K : ℝ}
    {φ θ : ℕ → ℕ} {x : ∀ n, T.TestColumn (φ n)} {d : ℕ} {b : Fin (2*d+1)}
    {v : Row d L} {a : Chart d → ℂ} (hL : 0 < L)
    (mono : StrictMono φ) (step : StrictMono θ) (lim : v.Limit θ a)
    (control : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ᶠ j in atTop,
      ∀ {g : T.TestGreen} {u : T.TestColumn j}, T.axisTest s U j u →
        (∀ᵐ p ∂columnMeasure' S(j) N(j), u p ≠ 0 → T.auxPlateau η r s K j p) →
        ∀ i : Fin (2*d+1),
        AEStronglyMeasurable (T.auxDisp g s j u d i) (volume.restrict (ball 0 L)) ∧
        (∫⁻ z in ball 0 L, ‖T.auxDisp g s j u d i z‖ₑ^2) ≤ D)
    (frozen : TestedForm L (fun n => T.auxFrozen green s (φ n) (x n) d b))
    (gain : (∀ᶠ n in atTop, T.axisTest s U (φ n) (x n) ∧
      (∀ᵐ p ∂columnMeasure' S(φ n) N(φ n), x n p ≠ 0 → T.auxPlateau η r s K (φ n) p)) →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧
        AuxGain L (fun n => T.auxDisp green s (φ (χ n)) (x (χ n)) d b))
    (law : ∀ᶠ n in atTop, T.axisTest s U (φ n) (x n) ∧
      (∀ᵐ p ∂columnMeasure' S(φ n) N(φ n), x n p ≠ 0 → T.auxPlateau η r s K (φ n) p) ∧
      (T.auxRaw green s (φ n) (x n) d b =ᵐ[volume.restrict (ball (0 : Chart d) L)]
        fun z => T.auxFrozen green s (φ n) (x n) d b z - T.auxDisp green s (φ n) (x n) d b z) ∧
      WeakPoissonOn (ball 0 L) (v.u (θ n)) (physicalSource Z (M.charge T.p.1)
        (v.u (θ n)) (T.auxRaw green s (φ n) (x n) d b) 0)) :
    ∃ g, TheoremJLemmaAInput d Z (M.charge T.p.1) L a g := by
  obtain ⟨D,hD,mass⟩ := control
  obtain ⟨χ,hχ,gain⟩ := gain (law.mono fun _ h => ⟨h.1,h.2.1⟩)
  have along : TestedForm L (fun n => T.auxFrozen green s (φ (χ n)) (x (χ n)) d b) := by
    obtain ⟨κ,ζ,C,w,hw,read,low⟩ := frozen
    exact ⟨κ,ζ,C,w ∘ χ,fun n => hw (χ n),fun n => read (χ n),low.comp hχ.tendsto_atTop⟩
  obtain ⟨ψ,hψ,raw⟩ := raw_of_tested hL (by
    intro n u w y _ h
    simp only [auxFrozen,h]) along
  have hm := hχ.comp hψ
  have tail := hm.tendsto_atTop.eventually law
  have total := combine_raw (f := fun n => T.auxRaw green s (φ (χ (ψ n))) (x (χ (ψ n))) d b)
    (tail.mono fun _ h => h.2.2.1) raw (gain.subseq hψ) hD (by
      filter_upwards [tail,(mono.comp hm).tendsto_atTop.eventually mass] with n hn hm
      exact hm (g := green) hn.1 hn.2.1 b)
  exact total.input hL (step.comp hm)
    (r := v) ⟨fun z hz => (lim.point z hz).comp hm.tendsto_atTop,lim.cont⟩
    (tail.mono fun _ h => h.2.2.2)

end ThermalCrystals.Ground.CFinalGDRetained
